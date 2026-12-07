import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedComparisonWordRAM
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedHeaderRAM

/-! Compile a public signed rational input into a contiguous controller packet. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedFramedInput
open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM BivaluedComparisonWordRAM

def dimensionWord (n : ℕ) : List Bool := List.replicate n true ++ List.replicate n true ++ [false]
def packet (n m : ℕ) (xs : List ℚ) := dimensionWord n ++ dimensionWord m ++ flagWord n m xs
def block : Block := .seq BivaluedDenseInputRAM.boot (.seq BivaluedHeaderRAM.header BivaluedDenseTraversalRAM.denseBlock)
def scalar (b : Bool) : ℚ := if b then 1 else 0

theorem public_input (n m : ℕ) (xs : List ℚ) (length : xs.length=n*m) :
    ∃ out k, k ≤ 110000*(n+m+3)^10 ∧
      Block.Eval (safe (bits n m xs)) block (start [n,m] xs).memory k out ∧
      out.index 9=n ∧ out.index 10=m ∧ out.index 8=base n m ∧
      out.index 4=base n m+(packet n m xs).length ∧
      ∀ i (hi : i < (packet n m xs).length), out.data (base n m+i) = scalar (packet n m xs)[i] := by
  let s := (start [n,m] xs).memory
  let H := 4*(n+m+totalBits xs+4)
  let r := n+m+2
  let v (i : ℕ) := xs[i]?.getD 0
  have natH (a : ℕ) : Height a (a:ℚ) := by
    constructor
    · simpa using (Nat.lt_two_pow_self.le : a ≤ 2^a)
    · simpa using (Nat.one_le_pow a 2 (by decide : 0 < (2:ℕ)))
  have safeStart : safe (3+16*(H+1)) s :=
    start_scalarBound [n,m] xs (by omega) (fun q hq => (ratBits_le_totalBits hq).trans (by dsimp [H];omega))
  have init (i : ℕ) (hi : n*m ≤ i) : s.data i = 0 := by
    change xs[i]?.getD 0 = 0
    rw [List.getElem?_eq_none (by omega)]
    rfl
  have scale (j : ℕ) (hj : j ≤ r) : Height H (-(j:ℚ)) :=
    (natH j).neg.mono (by dsimp [H,r] at *;omega)
  have shifts (j : ℕ) (hj : j ≤ 2*r+1) : Height H ((j:ℚ)-r) :=
    ((natH j).sub (natH r)).mono (by dsimp [H,r] at *;omega)
  obtain ⟨p,k,ck,boot,p7,p8,p4,p6,p9,p10,pOne,pLow,pr⟩ :=
    BivaluedDenseInputRAM.execution (n:=n) (m:=m) s safeStart ⟨rfl,rfl⟩ init scale
  have inputs (i : ℕ) (hi : i < n*m) : p.data (p.index 7+i)=v i ∧ Height H (v i) := by
    refine ⟨pr i hi,?_⟩
    have lt : i < xs.length := by omega
    have mem : v i ∈ xs := by simp [v,List.getElem?_eq_getElem lt,List.getElem_mem]
    exact (height_of_ratBits (ratBits_le_totalBits mem)).mono (by dsimp [H];omega)
  have oldBase : p.index 4=base n m := by dsimp [base];omega
  have seven : 16 ≤ p.index 7 := by omega
  have room : 16 ≤ p.index 4 := by omega
  have zero : ratBits (0:ℚ) ≤ 3+16*(H+1) := by
    have h : ratBits (0:ℚ) = 3 := by decide
    rw [h]
    omega
  obtain ⟨q,headerRun,header⟩ := BivaluedHeaderRAM.execution p boot.safe_end zero room pOne p9 p10
  have next (i : ℕ) (h : 5 < i) : q.index i = p.index i := header.indices i (.inr h)
  have before (i : ℕ) (h : 12 ≤ i) (l : i < p.index 4) := header.data i h (Or.inl l)
  have inputsQ (i : ℕ) (hi : i < n*m) : q.data (q.index 7+i) = v i ∧ Height H (v i) := by
    rw [next 7 (by decide),before _ (by omega) (by omega)]
    exact inputs i hi
  obtain ⟨out,l,cl,dense,flags⟩ := BivaluedDenseTraversalRAM.execution (r:=r) v q headerRun.safe_end
    ((next 7 (by decide)).symm ▸ seven)
    (by rw [next 8 (by decide),next 7 (by decide),p8])
    (by rw [next 8 (by decide),header.cursor];omega) inputsQ
    ((before 12 (by decide) (by omega)).trans pOne) ((before 13 (by decide) (by omega)).trans pLow)
    ((next 6 (by decide)).trans p6) shifts
  rw [BivaluedDenseTraversalRAM.public_word] at flags
  have joined := header.trans (by omega) flags
  have eq : BivaluedHeaderRAM.word n ++ BivaluedHeaderRAM.word m ++
      (BivaluedDenseTable.encode r (fun i : Fin (n*m) => v i.val)).map (fun b : Bool => if b then (1:ℚ) else 0) =
      (packet n m xs).map scalar := by simp [packet,dimensionWord,BivaluedHeaderRAM.word,flagWord,scalar,r,v]
  rw [eq] at joined
  have keep (i : ℕ) (h : 5 < i) : out.index i = p.index i := joined.indices i (.inr h)
  refine ⟨out,k+((10*(n+m)+18)+l),?_,boot.seq (headerRun.seq dense),
    (keep 9 (by decide)).trans p9,(keep 10 (by decide)).trans p10,(keep 8 (by decide)).trans (by omega),?_,?_⟩
  · dsimp [BivaluedDenseTraversalRAM.budget,r] at cl
    ring_nf at ck cl ⊢
    omega
  · simpa only [oldBase,List.length_map] using joined.cursor
  · intro i hi
    have written := joined.written i (by simpa using hi)
    rw [List.getElem_map] at written
    simpa only [oldBase] using written


end FairDivision.FE.MixedManna.Interval.BivaluedFramedInput
