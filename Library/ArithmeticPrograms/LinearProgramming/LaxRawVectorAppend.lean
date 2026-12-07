import Lax109476Proofs.WordDecoding
import Mathlib.Data.List.OfFn

/-!
# Concatenation law for the total rational-vector decoder

The decoder consumes exactly three words per rational, even when the triple
is valid but unreduced.  This law supports the FE row-major bridge from
`readRows` to the flat vector reader used by the costed RAM array parser.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476Proofs.WordDecoding

/-- Transport the decoder result together with its dependent vector index.
This changes only a proved equality of dimensions, not the parsed words. -/
private theorem readVector_cast {n m : ℕ} (h : n=m)
    {xs rest : List ℕ} {x : Fin n→ℚ}
    (hx : readVector n xs=some (x,rest)) :
    readVector m xs=some ((fun i=>x (Fin.cast h.symm i)),rest) := by
  cases h
  exact hx

theorem readVector_append {n m : ℕ}
    {xs middle rest : List ℕ}
    {x : Fin n → ℚ} {y : Fin m → ℚ}
    (hx : readVector n xs = some (x, middle))
    (hy : readVector m middle = some (y, rest)) :
    readVector (n + m) xs = some (Fin.append x y, rest) := by
  induction n generalizing xs middle with
  | zero =>
      simp only [readVector, Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨hx, hmid⟩
      subst x
      subst middle
      have hEmpty : (0 : Fin 0→ℚ)=Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      simpa only [hEmpty,Fin.elim0_append,Function.comp_def] using
        readVector_cast (Nat.zero_add m).symm hy
  | succ n ih =>
      obtain ⟨⟨q, afterHead⟩, hq, htail⟩ :=
        Option.bind_eq_some_iff.mp hx
      obtain ⟨⟨xtail, afterX⟩, hxtail, he⟩ :=
        Option.bind_eq_some_iff.mp htail
      simp only [Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hrest := ih hxtail hy
      have htuple :
          Fin.append (Fin.cons q xtail) y =
            Fin.cons q (Fin.append xtail y) ∘
              Fin.cast (Nat.add_right_comm n 1 m) :=
        Fin.append_cons q xtail y
      have hParsed : readVector ((n+m)+1) xs=
          some (Fin.cons q (Fin.append xtail y),rest) := by
        rw [readVector,hq]
        change (readVector (n+m) afterHead).bind
          (fun xr : (Fin (n+m)→ℚ)×List ℕ=>
            some ((Fin.cons q xr.1 : Fin ((n+m)+1)→ℚ),xr.2))=
              some ((Fin.cons q (Fin.append xtail y) : Fin ((n+m)+1)→ℚ),rest)
        rw [hrest]
        rfl
      rw [htuple]
      simpa only [Function.comp_def] using
        readVector_cast (Nat.add_right_comm n 1 m).symm hParsed

end FairDivision.Optimization
