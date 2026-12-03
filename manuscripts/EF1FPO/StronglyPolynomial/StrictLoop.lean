import EF1FPO.StronglyPolynomial.StrictCall
import EF1FPO.StronglyPolynomial.SearchHistory
import EF1FPO.StronglyPolynomial.StrictVisit

/-! Carry the real strict callback history and its ordinal capture through
   the native ellipsoid recurrence, including the accepted branch. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictLoop

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Callable
open NativePrimitiveNames (strictCount)
open V5EllipsoidNativeSearch (ports Ready Cut Geometry Work horizon signedAsk)
open V5EllipsoidLoopRAM (Active Frame Reply)
open V5NativeShortQuery (source capM StatusSafe Hit Payload)
open V5TightPathsRAM.Reader (roster)
open V5StrictRecorder.Dialogue (probe)
open V5StrictRecorder.Dialogue.Search
open V5RamSize (Height)
open StrictCall (world factors accepts Mem)

noncomputable def src {J : Instance} (f : V5Localize.Factors J) (q : ℚ) :=
  source (StrictPlan.G f q) (roster J.n (strictCount J))

noncomputable def searchState {J : Instance} (d : V5DecisionAlgorithm.Input J)
    (f : V5Localize.Factors J) (q : ℚ) (k : ℕ) :=
  V5SignSearch.searchState (V5ExactSearch.query (factors d) (src f q)) k

structure RecorderAt (m : Mem) (capWord : ℕ) (slot : Option ℕ) (roots : List ℚ) : Prop where
  addr : m.index 690=capWord
  agrees : RecordedRivals.External m slot roots
  value : m.data capWord=(V5StrictRecorder.rootAt roots slot).getD 0

/-- The concrete trial delivers its own newly executed inner visit. Its
observation list determines both the trace and the post-round recorder. -/
structure Receipt {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (slot : Option ℕ)
    (capWord k B H : ℕ) (past : List (ℚ × Bool)) (m : Mem) : Prop where
  actual : ∃ (elapsed : ℕ) (last : ExactController.program.Config) (events : Transcript),
    Visit ExactController.program (world matched i) (probe q) k (searchState d f q k) elapsed last events ∧
    elapsed ≤ B ∧
    (world matched i k (searchState d f q k)).finish last =
      (V5ExactSearch.query (factors d) (src f q) (searchState d f q k).2).map
        (fun y => accepts d i y.paths) id ∧
    let add := observations ExactController.program (world matched i) (probe q) k (searchState d f q k) events
    RecorderAt m capWord slot ((past++add).map Prod.fst) ∧
      ∀ r yes, (r,yes) ∈ add → 0<r ∧ Height H r

theorem run {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (slot : Option ℕ)
    (geo : V5EllipsoidNativeSearch.Layout) (base cap capWord a B H T W : ℕ)
    (tape : V5ReplayRosterRAM.Tape J.n (strictCount J)) (S I SG IG : Set ℕ)
    (resident : Mem → Prop) (trial : Fragment) [trial.FixedAccess] (m : Mem)
    (positive : ∀ e, 0 < factors d e)
    (geometry : Geometry (factors d) (src f q) geo)
    (work : Work (strictCount J) (capM J.n) geo base cap SG IG)
    (smallS : S ⊆ SG) (smallI : I ⊆ IG)
    (watched : capWord∈SG ∧ 686∈IG ∧ 688∈IG ∧ 690∈IG)
    (wide : V5EllipsoidNativeSearch.widthCap (strictCount J) (capM J.n) ≤ W)
    (safe : V5EllipsoidNativeSearch.Safe W m) (entry : V5EllipsoidStepRAM.Addresses (strictCount J) (capM J.n) 0 geo m)
    (quota : m.index ports.quota=horizon (strictCount J) (capM J.n))
    (initial : resident m) (recorded : RecorderAt m capWord slot [])
    (keep : V5EllipsoidNativeSearch.FollowsFrame S I resident)
    (calls : ∀ k < horizon (strictCount J) (capM J.n), ∀ (s : Mem) (past : List (ℚ × Bool)),
      Active ports (horizon (strictCount J) (capM J.n)) k s →
      Ready (factors d) (src f q) geo k s →
      V5ExactSearch.ShortCenter (capM J.n) (V5EllipsoidStepRAM.center (strictCount J) geo s) →
      resident s → RecorderAt s capWord slot (past.map Prod.fst) → V5EllipsoidNativeSearch.Safe W s →
      ∃ t, trial.Run (fun z => ratBits z≤W) s T t ∧
        Active ports (horizon (strictCount J) (capM J.n)) k t ∧ Frame S I s t ∧
        Reply ports (Cut (factors d) (src f q) geo base cap) (Hit tape a) k
          (signedAsk (factors d) (src f q) k) t ∧ Receipt matched i q slot capWord k B H past t) :
    ∃ t, (V5EllipsoidNativeSearch.fragment trial).Run (fun z => ratBits z≤W) m
      (V5EllipsoidNativeSearch.cost (strictCount J) (capM J.n) T) t ∧
      Frame S I m t ∧ resident t ∧
      ∃ hist, RecorderAt t capWord slot (hist.map Prod.fst) ∧
        (∀ r yes, (r,yes)∈hist → 0<r ∧ Height H r) ∧
        V5EllipsoidNativeSearch.Result (factors d) (src f q)
          (fun y u => Hit tape a y u ∧ ∃ calls ≤ horizon (strictCount J) (capM J.n),
            Run ExactController.program (world matched i) (probe q) B (accepts d i y.paths)
              0 (1,0) calls hist) t := by
  let p := ExactController.program
  let center := world matched i
  let test := probe q
  let r := factors d
  let src' := src f q
  let N := horizon (strictCount J) (capM J.n)
  let roots (hist : List (ℚ × Bool)) := ∀ r yes, (r,yes)∈hist → 0<r ∧ Height H r
  let before (k : ℕ) (s : Mem) : Prop :=
    resident s ∧ ∃ hist, RecorderAt s capWord slot (hist.map Prod.fst) ∧ roots hist ∧
      SearchHistory.Before p center test B k (searchState d f q k) hist
  let hit (y : Payload J.n (strictCount J)) (t : Mem) : Prop :=
    Hit tape a y t ∧ ∃ hist, RecorderAt t capWord slot (hist.map Prod.fst) ∧ roots hist ∧
      ∃ calls ≤ N, Run p center test B (accepts d i y.paths) 0 (1,0) calls hist
  have carry {s t : Mem} {xs : List ℚ} (frame : Frame SG IG s t) (in_ : RecorderAt s capWord slot xs) :
      RecorderAt t capWord slot xs := by
    have addr := (frame.index 690 watched.2.2.2).trans in_.addr
    have ctr := frame.index 686 watched.2.1
    have found := frame.index 688 watched.2.2.1
    have data := frame.scalar capWord watched.1
    have val := data.trans in_.value
    refine ⟨addr,⟨ctr.trans in_.agrees.1,?_⟩,val⟩
    rw [found,addr,← in_.addr,show t.data (s.index 690)=s.data (s.index 690) from in_.addr.symm ▸ data]
    exact in_.agrees.2
  have stopAt {t : Mem} {xs : List ℚ} (in_ : RecorderAt t capWord slot xs) :
      RecorderAt (t.putIndex ports.stop (t.index ports.iter)) capWord slot xs := by
    have addr : (t.putIndex ports.stop (t.index ports.iter)).index 690 = t.index 690 := by norm_num [ports]
    have ctr : (t.putIndex ports.stop (t.index ports.iter)).index 686 = t.index 686 := by norm_num [ports]
    have found : (t.putIndex ports.stop (t.index ports.iter)).index 688 = t.index 688 := by norm_num [ports]
    refine ⟨addr.trans in_.addr,⟨ctr.trans in_.agrees.1,?_⟩,in_.value⟩
    rw [found,addr]
    exact in_.agrees.2
  have transfer {m t : Mem} (frame : Frame SG IG m t) : Frame S I m t :=
    ⟨fun j hj => frame.scalar j (smallS hj),fun j hj => frame.index j (smallI hj)⟩
  have keep' : ∀ k s t, before k s → Frame SG IG s t → before k t := by
    intro k s t h fr
    obtain ⟨residentS,hist,record,small,previous⟩ := h
    exact ⟨keep (transfer fr) residentS,hist,carry fr record,small,previous⟩
  have boot : ∀ u, Frame SG IG m u → before 0 u := by
    intro u frame
    exact ⟨keep (transfer frame) initial,[],carry frame recorded,by simp [roots],
      SearchHistory.initial p center test B⟩
  have queries : ∀ k < N, ∀ s, Active ports N k s → Ready r src' geo k s →
      V5ExactSearch.ShortCenter (capM J.n) (V5EllipsoidStepRAM.center (strictCount J) geo s) →
      before k s → V5EllipsoidNativeSearch.Safe W s →
      ∃ t, trial.Run (fun z => ratBits z≤W) s T t ∧ Active ports N k t ∧ Frame S I s t ∧
        Reply ports (fun j a u => Cut r src' geo base cap j a u ∧ before (j+1) u)
          hit k (signedAsk r src' k) t := by
    intro k hk s active ready short h safeS
    obtain ⟨residentS,past,old,oldWide,prior⟩ := h
    obtain ⟨t,exec,activeT,frame,reply,receipt⟩ := calls k hk s past active ready short residentS old safeS
    obtain ⟨elapsed,last,events,visit,clock,finish,recorded,recordWide⟩ := receipt.actual
    let tail := observations p center test k (searchState d f q k) events
    let hist := past++tail
    have newWide : roots hist := by
      intro r yes hm
      rcases List.mem_append.mp hm with hm|hm
      · exact oldWide r yes hm
      · exact recordWide r yes hm
    have atAsk : signedAsk r src' k =
        (V5ExactSearch.query r src' (searchState d f q k).2).map id Neg.neg := rfl
    refine ⟨t,exec,activeT,frame,?_⟩
    rw [atAsk] at reply ⊢
    cases ans : V5ExactSearch.query r src' (searchState d f q k).2 with
    | inl y =>
      rw [ans] at finish reply
      have answer : (center k (searchState d f q k)).finish last = .inl (accepts d i y.paths) := finish
      have history := SearchHistory.hit prior visit clock answer
      change t.index ports.reply=1 ∧ _ at reply ⊢
      exact ⟨reply.1,reply.2,hist,stopAt recorded,newWide,k+1,by omega,history⟩
    | inr a =>
      rw [ans] at finish reply
      have answer : (center k (searchState d f q k)).finish last = .inr a := finish
      have history := SearchHistory.cut prior visit clock answer
      have next : searchState d f q (k+1) =
          V5SignSearch.advance k (searchState d f q k) (.inr a : Sum Bool _) := by
        unfold searchState
        rw [V5SignSearch.searchState]
        change V5SignSearch.advance k (searchState d f q k)
          (V5ExactSearch.query r src' (searchState d f q k).2) = _
        rw [ans]
        rfl
      change t.index ports.reply=0 ∧ -a≠0 ∧ _ at reply ⊢
      exact ⟨reply.1,reply.2.1,reply.2.2,keep frame residentS,hist,recorded,newWide,next ▸ history⟩
  have dim : 2 ≤ strictCount J := by dsimp [strictCount]; omega
  obtain ⟨t,native,frame,answer⟩ := V5EllipsoidNativeSearch.search_indexed r src' geo base cap S I SG IG T W trial
    before (fun k s => before (k+1) s) hit dim (by omega)
    positive geometry work smallS smallI wide m safe entry quota boot keep' (fun _ _ h => h) queries
  obtain ⟨k,hk,y,iteration,hv,correct,prior,certificate⟩ := answer
  obtain ⟨hy,hist,recorded,small,proof⟩ := hv
  exact ⟨t,native,frame,keep frame initial,hist,recorded,small,k,hk,y,iteration,⟨hy,proof⟩,correct,prior,certificate⟩

end EF1FPO.StronglyPolynomial.StrictLoop
