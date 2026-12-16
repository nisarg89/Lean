import SantaClaus.Hardness.ListReader

/-! Choices in the original instance and binary restrictions used for recovery.
Each q-bit choice indexes a row cyclically. A branch overwrites one more
index bit while keeping every compressed table the same size. -/
noncomputable section
namespace SantaClaus.Compression
open ListRows Enumeration

abbrev Bits (q : ℕ) := Fin q → Bool
abbrev Pick (k q : ℕ) := Fin k → Bits q

variable {k q : ℕ}

def column (v : Bits q) := code (Equiv.refl _) v

def pick (k q : ℕ) (a : ℕ → ℕ) : Pick k q := fun i => decode (Equiv.refl _) (a i.val)

def index (v : Pick k q) (i : ℕ) : ℕ :=
  if h : i < k then column (v ⟨i,h⟩) else 0

def fixBit (w : Word) (i : ℕ) (v : Bits q) : Bits q :=
  fun j => w[q*i+j.val]?.getD (v j)

def force (w : Word) (v : Pick k q) : Pick k q := fun i => fixBit w i.val (v i)

def possible (P : Pick k q → Prop) (w : Word) := ∃ a, P (force w a)

def recover (k q : ℕ) (w : Word) : Pick k q := force w 0

-- uses:
theorem pick_card (k q : ℕ) : Fintype.card (Pick k q) = 2^(k*q) := by
  simp only [Pick,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul,mul_comm q]

-- uses: Enumeration.code_decode
theorem column_pick {a : ℕ → ℕ} (h : ∀ i < k, a i < 2^q) (i : Fin k) :
    column (pick k q a i) = a i.val := by
  exact code_decode _ (h i.val i.isLt)

-- uses:
theorem root (P : Pick k q → Prop) : possible P [] ↔ ∃ a, P a := by
  have he (a : Pick k q) : force [] a = a := by
    funext i j
    simp [force, fixBit]
  simp only [possible,he]

-- uses:
theorem split (P : Pick k q → Prop) (w : Word) (h : w.length < k*q)
    (hp : possible P w) : ∃ b, possible P (w ++ [b]) := by
  obtain ⟨a,ha⟩ := hp
  have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  let i : Fin k := ⟨w.length / q,(Nat.div_lt_iff_lt_mul hq).mpr h⟩
  let j : Fin q := ⟨w.length % q,Nat.mod_lt _ hq⟩
  refine ⟨a i j,a,?_⟩
  suffices he : force (w ++ [a i j]) a = force w a by rwa [he]
  funext x y
  simp only [force,fixBit,List.getElem?_append]
  split
  · rfl
  rename_i hle
  rw [List.getElem?_eq_none (by omega : w.length ≤ q*x.val + y.val)]
  rw [List.getElem?_cons]
  split
  · rename_i hz
    have he : w.length = q*x.val + y.val := by omega
    have hi : i = x := Fin.ext (by
      change w.length / q = _
      rw [he,Nat.mul_add_div hq,Nat.div_eq_of_lt y.isLt,add_zero])
    have hj : j = y := Fin.ext (by
      change w.length % q = _
      rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt])
    rw [hi,hj]
    rfl
  · simp

-- uses:
theorem finish (P : Pick k q → Prop) (w : Word) (h : k*q ≤ w.length)
    (hp : possible P w) : P (recover k q w) := by
  obtain ⟨a,ha⟩ := hp
  suffices he : recover k q w = force w a by rwa [he]
  funext i j
  have hl : q*i.val+j.val < w.length := calc
    _ < q*(i.val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ q*k := Nat.mul_le_mul_left q i.isLt
    _ ≤ _ := by rwa [mul_comm]
  simp only [recover,force,fixBit,List.getElem?_eq_getElem hl,Option.getD_some]

-- uses: column_pick Enumeration.code_lt
theorem choices (p : ListPlan) (f : ListCells.Values) (u : ℤ) :
    (∃ a : Pick p.k p.q, (∑ i, f i.val (column (a i))) = u) ↔
    ListCells.choices p f u := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨index a,?_,?_⟩
    · intro i hi
      simp only [index,hi,↓reduceDIte]
      exact code_lt _ _
    · rw [← Fin.sum_univ_eq_sum_range]
      simpa only [index,Fin.isLt,↓reduceDIte,Fin.eta] using ha
  · rintro ⟨a,ha,he⟩
    refine ⟨pick _ _ a,?_⟩
    rw [← Fin.sum_univ_eq_sum_range] at he
    simpa only [column_pick ha] using he

-- uses: ListRows.sum_iff choices
theorem sums (rs : List (List ℤ)) (u : ℤ) (h : available rs) :
    (∃ a : Pick rs.length ((width rs).size+1),
      (∑ i, entry rs i.val (column (a i))) = u) ↔ (Source.sum rs u).yes := by
  let p : ListPlan := ⟨0,rs.length,width rs,0,0⟩
  exact (choices p (entry rs) u).trans (sum_iff h rfl rfl)

-- uses: ListRows.subset_iff choices
theorem subsets (xs : List ℤ) (u : ℤ) :
    (∃ a : Pick xs.length 2, (∑ i, item xs i.val (column (a i))) = u) ↔
      (Source.subset xs u).yes := by
  let p : ListPlan := ⟨0,xs.length,1,0,0⟩
  simpa [p,ListPlan.q] using (choices p (item xs) u).trans (subset_iff rfl)

-- uses: ListRows.indices ListRows.entry_mem column_pick
theorem xors (rs : List (List ℕ)) (u : ℕ) (h : available rs) :
    (∃ a : Pick rs.length ((width rs).size+1),
      (List.ofFn fun i => entry rs i.val (column (a i))).foldl Nat.xor 0 = u) ↔
      (Source.xor rs u).yes := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,fun i => entry_mem h i _,ha⟩
  · rintro ⟨f,hf,he⟩
    let p : ListPlan := ⟨0,rs.length,width rs,0,0⟩
    obtain ⟨a,ha,hv⟩ := indices (p := p) hf rfl
    refine ⟨pick rs.length p.q a,?_⟩
    have h' (i : Fin rs.length) : entry rs i.val (column (pick rs.length p.q a i)) = f i := by
      rw [column_pick (fun i _ => ha i)]
      exact hv i
    exact (congrArg (fun g : Fin rs.length → ℕ => (List.ofFn g).foldl Nat.xor 0)
      (funext h')).trans he

def rows {α : Type} (k q : ℕ) (f : ℕ → Bits q → α) := List.ofFn fun i : Fin k =>
  List.ofFn fun j : Fin (2^q) => f i.val (decode (Equiv.refl _) j.val)

-- uses: Enumeration.decode_code Enumeration.code_lt
theorem rows_iff {α : Type} (f : ℕ → Bits q → α) (P : List α → Prop) :
    (∃ v : Fin (rows k q f).length → α, (∀ i, v i ∈ (rows k q f).get i) ∧
        P (List.ofFn v)) ↔ ∃ a : Pick k q, P (List.ofFn fun i => f i.val (a i)) := by
  have general {β : Type} (R : Fin k → List β) (Q : List β → Prop) :
      (∃ v : Fin (List.ofFn R).length → β, (∀ i, v i ∈ (List.ofFn R).get i) ∧
          Q (List.ofFn v)) ↔ ∃ v : Fin k → β, (∀ i, v i ∈ R i) ∧ Q (List.ofFn v) := by
    have aux (l : List (List β)) (h : l = List.ofFn R) :
        (∃ v : Fin l.length → β, (∀ i, v i ∈ l.get i) ∧ Q (List.ofFn v)) ↔
        ∃ v : Fin k → β, (∀ i, v i ∈ R i) ∧ Q (List.ofFn v) := by
      have hl : l.length = k := by rw [h,List.length_ofFn]
      subst k
      have e : l.get = R := List.ofFn_inj.mp ((List.ofFn_get _).trans h)
      rw [e]
    exact aux _ rfl
  rw [rows,general]
  constructor
  · rintro ⟨v,hv,hp⟩
    choose a ha using fun i => List.mem_ofFn.mp (hv i)
    exact ⟨fun i => decode (Equiv.refl _) (a i).val,by rwa [funext ha]⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,fun i => List.mem_ofFn.mpr ⟨⟨_,code_lt (Equiv.refl _) (a i)⟩,
      congrArg (f i.val) (decode_code _ _)⟩,ha⟩

end SantaClaus.Compression

