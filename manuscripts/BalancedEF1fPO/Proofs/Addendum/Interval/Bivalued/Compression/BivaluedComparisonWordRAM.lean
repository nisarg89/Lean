import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseInputRAM

/-! Charged comparison preprocessing from the actual public signed input array. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedComparisonWordRAM
open EF1FPO.V5RamSize OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM

def preprocessor : Block := .seq BivaluedDenseInputRAM.boot BivaluedDenseTraversalRAM.denseBlock

def flagWord (n m : ℕ) (xs : List ℚ) : List Bool :=
  BivaluedDenseTable.encode (n+m+2) (fun i : Fin (n*m) => xs[i.val]?.getD 0)

def base (n m : ℕ) := 3*(n*m)+17

def bits (n m : ℕ) (xs : List ℚ) := 3+16*(4*(n+m+totalBits xs+4)+1)

theorem public_preprocess (n m : ℕ) (xs : List ℚ) (length : xs.length = n*m) :
    ∃ out k, k ≤ 100000*(n+m+3)^10 ∧
      Block.Eval (safe (bits n m xs)) preprocessor (start [n,m] xs).memory k out ∧
      out.index 9=n ∧ out.index 10=m ∧ out.index 8=base n m ∧
      out.index 4=base n m+(flagWord n m xs).length ∧
      ∀ i (hi : i < (flagWord n m xs).length),
        out.data (base n m+i) = if (flagWord n m xs)[i] then 1 else 0 := by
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
  obtain ⟨out,l,cl,run,packet⟩ := BivaluedDenseTraversalRAM.execution (r:=r) v p boot.safe_end
    (by omega) p8 (by omega) inputs pOne pLow p6 shifts
  rw [BivaluedDenseTraversalRAM.public_word] at packet
  have b : p.index 4=base n m := by dsimp [base];omega
  have eight : p.index 8=base n m := by omega
  have res (i : ℕ) (h : 5 < i) : out.index i = p.index i := packet.indices i (.inr h)
  refine ⟨out,k+l,?_,boot.seq run,(res 9 (by decide)).trans p9,(res 10 (by decide)).trans p10,
    (res 8 (by decide)).trans eight,?_,?_⟩
  · dsimp [BivaluedDenseTraversalRAM.budget,r] at cl
    ring_nf at ck cl ⊢
    omega
  · simpa only [flagWord,b,List.length_map,r,v] using packet.cursor
  · intro i hi
    have eq : out.data (p.index 4+i) =
        ((flagWord n m xs).map (fun b : Bool => if b then (1:ℚ) else 0))[i]'(by simpa using hi) :=
      packet.written i (by simpa [r,v,flagWord] using hi)
    rw [b,List.getElem_map] at eq
    exact eq

end FairDivision.FE.MixedManna.Interval.BivaluedComparisonWordRAM
