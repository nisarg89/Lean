import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramBuilderResources

/-!
# Identity laws for the actual finite postorder builder

The empty prefix contributes no instruction and no address offset. These
literal identities align two-element collection with the binary constructor.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalCircuitProgram.Fragment

variable {inputs : ℕ}

private theorem op_mapRefs_id {cells : ℕ} (op : Op inputs cells) :
    op.mapRefs id = op := by
  cases op <;> simp [Op.mapRefs, Function.comp_def]

private theorem program_cast_heq {a b : ℕ} (h : a = b)
    (code : Fin a → Op inputs a) (output : Fin 1 → Fin a) :
    HEq
      ({ code := fun i => (code (Fin.cast h.symm i)).mapRefs (Fin.cast h)
         output := fun i => Fin.cast h (output i) } : Program inputs 1 b)
      ({ code := code, output := output } : Program inputs 1 a) := by
  cases h
  simp only [Fin.cast_refl, id_eq, op_mapRefs_id]
  rfl

@[simp] theorem collect_one (p : Fragment inputs 1) : collect 1 (fun _ => p) = p := by
  cases p with
  | mk cells program hScoped =>
      cases program with
      | mk code output =>
          simp [collect, empty, parallel, outputs, Fin.addCases, Function.comp_def]
          exact program_cast_heq (Nat.zero_add cells).symm code output

@[simp] theorem collect_two (p q : Fragment inputs 1) :
    collect 2 (Fin.cases p (fun _ => q)) = p.parallel q := by
  change
    ((collect 1 (fun j : Fin 1 => Fin.cases p (fun _ => q) j.castSucc)).parallel q).outputs
      (Fin.cast (by omega)) = p.parallel q
  have hTail : collect 1 (fun j : Fin 1 => Fin.cases p (fun _ => q) j.castSucc) = p := by
    have hFamily :
        (fun j : Fin 1 => Fin.cases p (fun _ => q) j.castSucc) =
          (fun _ : Fin 1 => p) := by
      funext j
      fin_cases j
      rfl
    rw [hFamily]
    exact collect_one p
  rw [hTail]
  simp [outputs, Function.comp_def]
  rfl

end FairDivision.Optimization.RationalCircuitProgram.Fragment
