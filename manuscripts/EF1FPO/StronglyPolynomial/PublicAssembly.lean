import EF1FPO.Core.Model
import EF1FPO.StronglyPolynomial.OwnerOutputRAM

/-! Conditional public assembly from a verified fixed-access native owner producer. -/

set_option autoImplicit false

namespace EF1FPO.V5PublicAssembly

open OAI.Optimization.LinearProgramming RAM RAM.Callable

abbrev Table := V5RamBridge.Table
abbrev Layout := V5OwnerOutputRAM.Layout

def instanceOf {n m : ℕ} (hn : 0 < n) (a b : Table n m) : Instance :=
  ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
    fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

def scalarWidth {n m : ℕ} (Q : Polynomial ℕ) (a b : Table n m) : ℕ :=
  Q.eval (n + m + RAM.totalBits (V5RamBridge.input a b) + 1)

/-- One fixed producer, layout, stride and pair of bounds work for every public input.
    The owner vector describes the original instance, not a prepared subinstance. -/
def ProducerSound (producer : Fragment) (C E : ℕ) (Q : Polynomial ℕ)
    (L : Layout) (stride : ℕ) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g),
    let I := instanceOf hn a b
    ∃ (s : Memory ℚ) (A : I.Allocation),
      producer.Run (fun q => RAM.ratBits q ≤ scalarWidth Q a b)
        (V5RamBridge.initial n m (V5RamBridge.input a b)) (RAM.polyBound C E (n + m)) s ∧
      s.index L.dim = m ∧ m ≤ s.index L.base ∧ V5OwnerOutputRAM.buffered L stride s A ∧
      I.IsEF1 A ∧ I.IsFPO A

def assembledFragment (producer : Fragment) (L : Layout) (stride : ℕ) : Fragment :=
  producer.seq (V5OwnerOutputRAM.fragment L stride)

def assembledProgram (producer : Fragment) (C E : ℕ) (L : Layout) (stride : ℕ) : RAM.Program :=
  V5RamBridge.program (assembledFragment producer L stride) (C + (stride + 6)) (max E 1)

noncomputable def assembledTime (producer : Fragment) (C E : ℕ) (L : Layout)
    (stride : ℕ) : Polynomial ℕ :=
  V5RamBridge.time (assembledFragment producer L stride) (C + (stride + 6)) (max E 1)


/-- Convert the `List.ofFn` convention used by recovery into the physical owner-window contract. -/
theorem buffered_of_list {n m : ℕ} (L : Layout) (stride : ℕ) (s : Memory ℚ)
    (A : Fin m → Fin n) (xs : List ℕ) (hxs : xs = List.ofFn (fun g => (A g).val))
    (hvalues : ∀ (g : Fin m), s.data (s.index L.base + stride * g.val) = (xs[g.val]?.getD 0 : ℚ)) :
    V5OwnerOutputRAM.buffered L stride s A := by
  intro g
  rw [hvalues g, hxs, List.getElem?_eq_getElem (by simpa using g.isLt), List.getElem_ofFn] <;> rfl

instance (producer : Fragment) [producer.FixedAccess] (L : Layout) (stride : ℕ) :
    (assembledFragment producer L stride).FixedAccess := by
  unfold assembledFragment
  infer_instance

/-- The concrete program appends the compactor before the bridge's public halt. -/
theorem deploy_one {n m : ℕ} (a b : Table n m) (producer : Fragment) [producer.FixedAccess]
    (C E : ℕ) (Q : Polynomial ℕ) (L : Layout) (stride : ℕ) (s : Memory ℚ)
    (A : Fin m → Fin n)
    (run : producer.Run (fun q => RAM.ratBits q ≤ scalarWidth Q a b)
      (V5RamBridge.initial n m (V5RamBridge.input a b)) (RAM.polyBound C E (n + m)) s)
    (length : s.index L.dim = m) (separated : m ≤ s.index L.base)
    (buffer : V5OwnerOutputRAM.buffered L stride s A) :
    ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ),
      RAM.Trace (assembledProgram producer C E L stride) (RAM.start [n, m] (V5RamBridge.input a b))
        k states ∧
      k ≤ (assembledTime producer C E L stride).eval (n + m) ∧
      (∀ t, RAM.scalarBound (scalarWidth Q a b) (states t)) ∧
      (states (Fin.last k)).output.isSome = true ∧
      ∀ g, (states (Fin.last k)).data g.val = ((A g).val : ℚ) := by
  obtain ⟨k, hk, states, htrace, hsafe, hhalt, howner⟩ :=
    V5OwnerOutputRAM.deploy a b producer C E Q L stride s A run length separated buffer
  exact ⟨k, states, htrace, hk, hsafe, hhalt, howner⟩

/-- A uniform staged producer with a verified raw-instance allocation supplies the
    full public endpoint shape; no assumption about its internal algorithm is used. -/
theorem assemble_of_producer (producer : Fragment) [producer.FixedAccess] (C E : ℕ)
    (Q : Polynomial ℕ) (L : Layout) (stride : ℕ) (sound : ProducerSound producer C E Q L stride) :
    ∃ (program : RAM.Program) (P Q : Polynomial ℕ),
      ∀ (n m : ℕ) (hn : 0 < n) (a b : Fin n → Fin m → ℕ)
        (hb : ∀ i g, 0 < b i g),
        let input : List ℚ := (List.ofFn fun i : Fin n =>
          (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten
        let I : Instance := ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
          fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
        ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ) (A : I.Allocation),
          RAM.Trace program (RAM.start [n, m] input) k states ∧
          k ≤ P.eval (n + m) ∧
          (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits input + 1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g : Fin m, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          I.IsEF1 A ∧ I.IsFPO A := by
  refine ⟨assembledProgram producer C E L stride, assembledTime producer C E L stride, Q, ?_⟩
  intro n m hn a b hb
  obtain ⟨s, A, hrun, hlength, hseparate, hbuffer, hEF1, hFPO⟩ := sound n m hn a b hb
  obtain ⟨k, states, htrace, hk, hsafe, hhalt, howners⟩ :=
    deploy_one a b producer C E Q L stride s A hrun hlength hseparate hbuffer
  exact ⟨k, states, A, htrace, hk, hsafe, hhalt, howners, hEF1, hFPO⟩

end EF1FPO.V5PublicAssembly
