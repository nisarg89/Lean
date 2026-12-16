import SantaClaus.Hardness.SparseEncoding
import SantaClaus.Hardness.SparseIteration
import SantaClaus.Hardness.SparseThreshold
import SantaClaus.Hardness.SparseBranch

/-! Bounded traversal of a pendingList list and a completed list, retaining all declared variables. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace.DisjointReuse

def code (p l : List Formula) : Word := pair ((many formula).put p) ((many formula).put l)

def pendingList (w : Word) := (many formula).read (pairFst w)
def leaves (w : Word) := (many formula).read (pairSnd w)

def turn (m : ℕ) (w : Word) : Word :=
  let p := pendingList w
  let l := leaves w
  let a := p.headD (formula.read [])
  let b := split m a
  if p.length = 0 then w
  else if b.length = 0 then code p.tail (a :: l) else code (b ++ p.tail) l

def close (n w : Word) : Word :=
  if (pendingList w).length = 0 then true :: pack ((leaves w).map (message n)) else []

def start (F : Formula) := code [ExecCNF.normalize opposite F] []

def leafPacket (q : ℕ) (x : Word) (j : ℕ) : Word :=
  let raw := x.drop 1
  let n := frameBody raw
  let F := formula.read (frameBody (frameRest raw))
  let v := cappedNat n (j+1)
  if j < v then [] else
    close n ((clipped (turn (threshold (budget q v))) (space j))^[j] (start F))

-- uses:
theorem pendingList_code (p l : List Formula) : pendingList (code p l) = p := by
  rw [pendingList, code, pairFst_pair, Codec.inv]

-- uses:
theorem leaves_code (p l : List Formula) : leaves (code p l) = l := by
  rw [leaves, code, pairSnd_pair, Codec.inv]

-- uses: pendingList_code leaves_code
theorem turn_cons (m : ℕ) (F : Formula) (p l : List Formula) :
    turn m (code (F :: p) l) =
      if (split m F).length = 0 then code p (F :: l) else code (split m F ++ p) l := by
  simp only [turn, pendingList_code, leaves_code, List.headD_cons, List.length_cons,
    Nat.succ_ne_zero, ite_false, List.tail_cons]

-- uses: pendingList_code
theorem turn_done (m : ℕ) (l : List Formula) :
    turn m (code [] l) = code [] l := by
  simp [turn, pendingList_code]

-- uses: pendingList_code leaves_code
theorem close_code (n : Word) (p l : List Formula) :
    close n (code p l) =
      if p.length = 0 then true :: pack (l.map (message n)) else [] := by
  simp only [close, pendingList_code, leaves_code]

-- uses:
theorem code_fp {p l : Word → List Formula}
    (hp : Wire (many formula) p) (hl : Wire (many formula) l) :
    (fun z => code (p z) (l z)) ∈ FP := by
  exact mem_FP_pair hp hl

-- uses: code_fp Wire.head Wire.tail Wire.cons Wire.length Wire.append read_wire split_fp
theorem turn_fp {m : Word → ℕ} {w : Word → Word}
    (hm : UnaryFn m) (hw : w ∈ FP) :
    (fun z => turn (m z) (w z)) ∈ FP := by
  have hp := read_wire (many formula) (mem_FP_comp hw pairFst_mem_FP)
  have hl := read_wire (many formula) (mem_FP_comp hw pairSnd_mem_FP)
  have hb := split_fp hm hp.head
  exact (FPPred.eq hp.length (UnaryFn.const 0)).ite_mem_FP hw
    ((FPPred.eq hb.length (UnaryFn.const 0)).ite_mem_FP
      (code_fp hp.tail (hp.head.cons hl)) (code_fp (hb.append hp.tail) hl))

-- uses: Wire.map Wire.length message_fp read_wire
theorem close_fp {n w : Word → Word} (hn : n ∈ FP) (hw : w ∈ FP) :
    (fun z => close (n z) (w z)) ∈ FP := by
  have hp := read_wire (many formula) (mem_FP_comp hw pairFst_mem_FP)
  have hl := read_wire (many formula) (mem_FP_comp hw pairSnd_mem_FP)
  have ht := hl.map (fun z a => message (n z) a)
    (message_fp (mem_FP_comp pairFst_mem_FP hn) (read_wire formula pairSnd_mem_FP))
  have he : (fun z => pack ((leaves (w z)).map (message (n z)))) ∈ FP := by
    apply mem_FP_of_eq ht
    intro z
    change encodeList raw _ = _
    simp only [encodeList, raw, List.map_id, leaves, Function.comp_def]
  exact (FPPred.eq hp.length (UnaryFn.const 0)).ite_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) he) (constFn_mem_FP [])

-- uses: threshold_fp budget_fp clipped_fp space_fp turn_fp close_fp code_fp Wire.singleton const_wire normalize_fp read_wire frameBody_fp frameRest_fp cappedNat_fp
theorem leafPacket_fp (q : ℕ) {x : Word → Word} {j : Word → ℕ}
    (hx : x ∈ FP) (hj : UnaryFn j) : (fun z => leafPacket q (x z) (j z)) ∈ FP := by
  have hr := drop_mem_FP hx (UnaryFn.const 1)
  have hn := mem_FP_comp hr frameBody_fp
  have hf := read_wire formula (mem_FP_comp (mem_FP_comp hr frameRest_fp) frameBody_fp)
  have hv := cappedNat_fp hn (hj.add (UnaryFn.const 1))
  have hm := threshold_fp (budget_fp q hv) (fun _ => Nat.pow_pos (by decide))
  have hi := code_fp (normalize_fp hf).singleton (const_wire (many formula) [])
  have hloop := clipped_fp
    (F := fun z => turn (threshold (budget q (cappedNat (frameBody ((x z).drop 1)) (j z + 1)))))
    (turn_fp hm.lift pairSnd_mem_FP) hj (space_fp hj) hi
  exact (FPPred.lt hj hv).ite_mem_FP (constFn_mem_FP []) (close_fp hn hloop)

-- uses: present_bits normalize_words frameBody_pack frameRest_pack cappedNat_bits
theorem leafPacket_eq (q : ℕ) {v : ℕ} (F : RawCNF v) (j : ℕ) :
    leafPacket q (satBits (present F)) j =
      if j < v then [] else
        close (natBits v) ((clipped (turn (threshold (budget q v))) (space j))^[j]
          (code [asWords (ExecCNF.normalize SAT.Literal.negate F)] [])) := by
  simp only [leafPacket, present_bits, message, List.drop_one, List.tail_cons,
    frameBody_pack, frameRest_pack, Codec.inv, start, normalize_words]
  have he : cappedNat (natBits v) (j+1) = min v (j+1) := by
    simp only [cappedNat, natBits, Nat.fromBitsLE_bits]
  rw [he]
  by_cases h : j < v
  · rw [if_pos (by omega), if_pos h]
  · rw [min_eq_left (by omega)]

end SantaClaus.Sparse
