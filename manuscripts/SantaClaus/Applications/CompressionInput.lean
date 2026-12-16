import SantaClaus.Hardness.ListMeter
import SantaClaus.Applications.CompressionInteger
import SantaClaus.Applications.CompressionXor

/-! Read unbounded list inputs before choosing a compression or exhaustive
search. The exact witness predicate always refers to the original words. -/
noncomputable section
namespace SantaClaus.Compression
open ListRows ListReader ListMeter

structure Raw where
  tag : ℕ
  payload : Word
  target : Word

def read (x : Word) : Raw := ⟨cappedNat (fieldAt x 0) 5,fieldAt x 1,fieldAt x 2⟩

def signed (w : Word) : ℤ :=
  let m : ℤ := Nat.fromBitsLE (w.drop 1)
  if w[0]?.getD false then -m else m

namespace Raw

variable (r : Raw)

def k := packedCount r.payload
def V := if r.tag = 4 then 1 else readWidth r.payload (r.payload.length+1)
def q := r.V.size+1
def budget := r.k*r.q
def d := r.payload.length+r.target.length+1
def degree := if r.tag = 2 then 4 else 6
def enabled := r.tag = 4 ∨ ready r.payload

def word (i j : ℕ) :=
  if r.tag = 4 then readItem r.payload i j else readEntry r.payload i j

def integers (i j : ℕ) := signed (r.word i j)
def naturals (i j : ℕ) := Nat.fromBitsLE (r.word i j)

def accepts {k q : ℕ} (a : Pick k q) : Prop :=
  if r.tag = 2 then parity r.naturals a = Nat.fromBitsLE r.target
  else value r.integers a = signed r.target

def valid := r.enabled ∧ ∃ a : Pick r.k r.q, r.accepts a

end Raw

-- uses:
theorem read_pack {tag : ℕ} (h : tag ≤ 5) (b c : Word) :
    read (pack [natBits tag,b,c]) = ⟨tag,b,c⟩ := by
  unfold read
  simp (disch := simp) only [fieldAt_pack,List.getElem_cons_zero,List.getElem_cons_succ,
    cappedNat_bits h]

-- uses:
theorem signed_word (x : ℤ) : signed (Source.intWord x) = x := by
  simp only [Source.intWord,signed,List.drop_succ_cons,List.drop_zero,
    List.getElem?_cons_zero,Option.getD_some,decide_eq_true_eq,natBits,Nat.fromBitsLE_bits]
  split <;> omega

-- uses:
theorem signed_width (w : Word) : (signed w).natAbs.size ≤ w.length := by
  have hv := Nat.size_le.mpr (Nat.fromBitsLE_lt_pow_length (w.drop 1))
  rw [List.length_drop] at hv
  unfold signed
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> omega

-- uses: ListMeter.field_width
theorem word_width (r : Raw) (i j : ℕ) : (r.word i j).length ≤ r.d := by
  have hp : r.payload.length ≤ r.d := by unfold Raw.d; omega
  rw [Raw.word]
  split
  · rw [readItem]
    split
    · have ht : (Source.intWord 0).length = 1 := by simp [Source.intWord,natBits]
      unfold Raw.d
      omega
    · exact (field_width _ _).trans hp
  · exact (field_width _ _).trans ((field_width _ _).trans hp)

-- uses: read_pack ListMeter.read_width ListReader.table_size
theorem read_spec {s : Source} (h : s.lists) :
    (read s.bits).k = s.k ∧ (read s.bits).V = s.V ∧ (read s.bits).degree = s.a := by
  cases s with
  | sat _ | clique _ | grid _ _ => contradiction
  | xor rs u =>
    change (read (pack [natBits 2,table natBits rs,natBits u])).k = _ ∧ _
    simp (disch := decide) only [Source.bits,← show table natBits rs = pack (rs.map fun r => pack (r.map natBits)) from rfl,
      read_pack,Raw.k,Raw.V,Raw.degree,table_size,read_width,Source.k,Source.V,Source.a]
    simp [width]
  | sum rs u =>
    simp (disch := decide) only [Source.bits,← show table Source.intWord rs = pack (rs.map fun r => pack (r.map Source.intWord)) from rfl,
      read_pack,Raw.k,Raw.V,Raw.degree,table_size,read_width,Source.k,Source.V,Source.a]
    simp [width]
  | subset xs u =>
    simp (disch := decide) only [Source.bits,read_pack,Raw.k,Raw.V,Raw.degree,
      packedCount_pack,List.length_map,Source.k,Source.V,Source.a]
    simp

-- uses: read_spec read_pack signed_word sums subsets xors ListReader.ready_iff ListReader.entry_eq ListReader.item_eq ListRows.available_of_mem
theorem valid_iff {s : Source} (h : s.lists) : (read s.bits).valid ↔ s.yes := by
  obtain ⟨hk,hV,_⟩ := read_spec h
  rw [Raw.valid,Raw.q,hk,hV]
  cases s with
  | sat _ | clique _ | grid _ _ => contradiction
  | xor rs u =>
    have he : read (Source.xor rs u).bits = ⟨2,table natBits rs,natBits u⟩ :=
      read_pack (by decide) _ _
    rw [he]
    have hv : (Raw.mk 2 (table natBits rs) (natBits u)).enabled ↔ available rs := by
      simp [Raw.enabled,ready_iff]
    rw [hv]
    by_cases hr : available rs
    · rw [and_iff_right hr,← xors rs u hr]
      simp only [Source.k,Source.V]
      apply exists_congr
      intro a
      simp only [Raw.accepts,↓reduceIte,parity,Raw.naturals,Raw.word,
        show (2:ℕ) ≠ 4 by decide,entry_eq natBits rs hr,natBits,Nat.fromBitsLE_bits]
      rfl
    · exact ⟨fun h' => (hr h'.1).elim,fun ⟨_,hf,_⟩ => (hr (available_of_mem hf)).elim⟩
  | sum rs u =>
    have he : read (Source.sum rs u).bits = ⟨3,table Source.intWord rs,Source.intWord u⟩ :=
      read_pack (by decide) _ _
    rw [he]
    have hv : (Raw.mk 3 (table Source.intWord rs) (Source.intWord u)).enabled ↔ available rs := by
      simp [Raw.enabled,ready_iff]
    rw [hv]
    by_cases hr : available rs
    · rw [and_iff_right hr,← sums rs u hr]
      simp only [Source.k,Source.V]
      apply exists_congr
      intro a
      simp only [Raw.accepts,show (3:ℕ) ≠ 2 by decide,↓reduceIte,value,Raw.integers,Raw.word,
        show (3:ℕ) ≠ 4 by decide,entry_eq Source.intWord rs hr,signed_word]
      rfl
    · exact ⟨fun h' => (hr h'.1).elim,fun ⟨_,hf,_⟩ => (hr (available_of_mem hf)).elim⟩
  | subset xs u =>
    have he : read (Source.subset xs u).bits = ⟨4,pack (xs.map Source.intWord),Source.intWord u⟩ :=
      read_pack (by decide) _ _
    rw [he,← subsets xs u]
    have hv : (Raw.mk 4 (pack (xs.map Source.intWord)) (Source.intWord u)).enabled := .inl rfl
    rw [and_iff_right hv]
    simp only [Source.k,Source.V,Nat.size_one]
    apply exists_congr
    intro a
    simp only [Raw.accepts,show (4:ℕ) ≠ 2 by decide,↓reduceIte,value,Raw.integers,Raw.word,
      item_eq,signed_word]

end SantaClaus.Compression

