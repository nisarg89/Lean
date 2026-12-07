import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateEndpointFrame
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleBounds

/-!
# Costed execution of a finite gadget-edge schedule

This generic trace theorem runs the fixed edge writer once for each
schedule entry. Its preconditions say that the endpoint expressions
realize a fixed numeric list in a persistent register context; its
conclusion gives the exact filled array and summed RAM cost. The
gate-specific instantiation is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateScheduleRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Materialize a numeric suffix into consecutive cells of an existing
array, beginning at `i`. -/
def fillIndexSuffix (arr : List ℕ) (i : ℕ) :
    List ℕ → List ℕ
  | [] => arr
  | p :: rest =>
      fillIndexSuffix (arr.set i p) (i + 1) rest

/-- Filling cells does not change the allocated array length. -/
theorem fillIndexSuffix_length
    (arr : List ℕ) (i : ℕ) (values : List ℕ) :
    (fillIndexSuffix arr i values).length = arr.length := by
  induction values generalizing arr i with
  | nil => rfl
  | cons p rest ih =>
      simp only [fillIndexSuffix, ih, List.length_set]

/-- The fixed schedule writer has an exact bounded run on any list of
endpoint expressions satisfying the persistent-context contract. -/
theorem writeSchedule_run
    (B N : ℕ) (schedule : List (Expr × Expr))
    (values : List ℕ) (P : Env → Prop)
    (σ : Env) (i : ℕ)
    (hB : 1 < B) (hN : N < B)
    (hP : P σ)
    (hsize : ∀ ρ, P ρ → ρ.vars "graph.size" = N)
    (hmap : ∀ ρ, P ρ →
      schedule.map (evalIndex N ρ) = values.map some)
    (hready : ∀ ρ, P ρ → ∀ e ∈ schedule,
      EdgePairReady B N ρ e)
    (htarget : ∀ e ∈ schedule,
      IsGateEndpoint e.2)
    (hframe : ∀ (ρ υ : Env) (e : Expr × Expr) (K : ℕ),
      e ∈ schedule → P ρ →
      Run B (CircuitEdgeSetWriteRAM.setAndWriteEdge
        e.1 e.2) ρ υ K → P υ)
    (hcursor : σ.vars "edge.write" = i)
    (hcapacity :
      i + values.length ≤ (σ.arrs "edge.indices").length)
    (hword : i + values.length < B) :
    ∃ τ, Run B (writeSchedule schedule) σ τ
        (scheduleCost schedule) ∧
      τ.arrs "edge.indices" =
        fillIndexSuffix (σ.arrs "edge.indices") i values ∧
      τ.vars "edge.write" = i + values.length ∧
      P τ ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  induction schedule generalizing σ i values with
  | nil =>
      have hmapσ := hmap σ hP
      cases values with
      | nil =>
          refine ⟨σ, ?_, rfl, ?_, hP, rfl, rfl⟩
          · simpa [writeSchedule, scheduleCost] using
              (Run.skip (B := B) (σ := σ))
          · simpa using hcursor
      | cons p rest =>
          simp at hmapσ
  | cons e rest ih =>
      cases values with
      | nil =>
          have hmapσ := hmap σ hP
          simp at hmapσ
      | cons p ps =>
          have hmapσ := hmap σ hP
          have hmapParts :
              evalIndex N σ e = some p ∧
              rest.map (evalIndex N σ) = ps.map some := by
            simpa only [List.map_cons, List.cons.injEq]
              using hmapσ
          have hhead := hmapParts.1
          have hpair := hready σ hP e (by simp)
          have htargetE := htarget e (by simp)
          have hvalue :=
            evalIndex_of_pairReady B N σ e hpair htargetE
          have hp : p = hpair.some.target + N * hpair.some.source := by
            rw [hvalue] at hhead
            exact (Option.some.inj hhead).symm
          have hu := hpair.some.sourceLt
          have hv := hpair.some.targetLt
          simp only [List.length_cons] at hcapacity hword
          have hcap :
              i < (σ.arrs "edge.indices").length := by
            omega
          have hiB : i + 1 < B := by omega
          obtain ⟨υ, hrEdge, hstored, hnext,
            hsizeυ, hinυ, houtυ⟩ :=
            CircuitEdgeSetWriteRAM.setAndWriteEdge_run
              B N hpair.some.source hpair.some.target i
              e.1 e.2 σ hB hN
              (by omega) (by omega)
              hpair.some.productLt hpair.some.positionLt
              hiB hcap (hsize σ hP) hcursor
              hpair.some.sourceEval hpair.some.targetEval
          have hPυ : P υ :=
            hframe σ υ e (edgeWriteCost e)
              (by simp) hP (by
                simpa [edgeWriteCost] using hrEdge)
          have hmapRest : ∀ ρ, P ρ →
              rest.map (evalIndex N ρ) = ps.map some := by
            intro ρ hPρ
            have h := hmap ρ hPρ
            have hparts :
                evalIndex N ρ e = some p ∧
                rest.map (evalIndex N ρ) = ps.map some := by
              simpa only [List.map_cons, List.cons.injEq]
                using h
            exact hparts.2
          have hreadyRest : ∀ ρ, P ρ →
              ∀ f ∈ rest, EdgePairReady B N ρ f := by
            intro ρ hPρ f hf
            exact hready ρ hPρ f (by simp [hf])
          have htargetRest : ∀ f ∈ rest,
              IsGateEndpoint f.2 := by
            intro f hf
            exact htarget f (by simp [hf])
          have hframeRest : ∀ (ρ θ : Env)
              (f : Expr × Expr) (K : ℕ),
              f ∈ rest → P ρ →
              Run B
                (CircuitEdgeSetWriteRAM.setAndWriteEdge
                  f.1 f.2) ρ θ K → P θ := by
            intro ρ θ f K hf hPρ hr
            exact hframe ρ θ f K (by simp [hf]) hPρ hr
          have hcapacityυ :
              (i + 1) + ps.length ≤
                (υ.arrs "edge.indices").length := by
            rw [hstored, List.length_set]
            omega
          have hwordυ : (i + 1) + ps.length < B := by
            omega
          obtain ⟨τ, hrRest, harrRest,
            hcursorτ, hPτ, hinτ, houtτ⟩ :=
            ih ps υ (i + 1)
              hPυ hmapRest hreadyRest
              htargetRest hframeRest hnext
              hcapacityυ hwordυ
          refine ⟨τ, ?_, ?_, ?_, hPτ, ?_, ?_⟩
          · simpa [writeSchedule, scheduleCost,
              edgeWriteCost, Nat.add_assoc] using
              hrEdge.seq hrRest
          · rw [harrRest, hstored, hp]
            rfl
          · simp only [List.length_cons] at *
            omega
          · exact hinτ.trans hinυ
          · exact houtτ.trans houtυ

end CircuitGateScheduleRAM
end FairDivision.FE.Hardness
