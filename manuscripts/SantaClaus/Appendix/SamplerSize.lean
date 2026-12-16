import SantaClaus.Appendix.SamplerProtocol
import SantaClaus.Appendix.SamplerCost

/-! Bounds on the actual messages and driver costs in the tree sampler. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

theorem packed_length_bound {l : List Word} {b : ℕ} (h : ∀ w ∈ l, w.length ≤ b) :
    (pack l).length ≤ l.length * (2*b+1) := by
  rw [pack,List.length_flatMap]
  have h' : ∀ x ∈ l.map (fun w => (frame w).length), x ≤ 2*b+1 := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    have hb := h w hw
    simp only [frame,List.length_append,List.length_replicate,List.length_cons]
    omega
  simpa using List.sum_le_length_nsmul _ _ h'

-- uses: packed_length_bound
theorem sampledTable_length {n b : ℕ} (f : Fin n → Word) (h : ∀ i, (f i).length ≤ b) :
    (tab f).length ≤ n * (2*b+1) := by
  have hw : ∀ w ∈ List.ofFn f, w.length ≤ b := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h i
  simpa only [tab,List.length_ofFn] using packed_length_bound hw

theorem sampledBits_length (i : ℕ) : (natBits i).length ≤ i := by
  rw [natBits,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem sampledBits_clog {i d : ℕ} (hi : i < d) : (natBits i).length ≤ Nat.clog 2 d := by
  rw [natBits,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (lt_of_lt_of_le hi (Nat.le_pow_clog Nat.one_lt_two d))

variable {I : Inst} {D : RequestLaw I} {L t N : ℕ}

-- uses: sampledBits_length
theorem pendingWord_length (hm : I.m ≤ N) (hn : I.n ≤ N) (e : PendingEdge I) :
    (pendingWord e).length ≤ 9*N := by
  have hN := I.hn.trans_le hn
  have hw : (e.first.elim 0 fun i => i.val + 1) ≤ I.n := by
    cases e.first with
    | none => exact Nat.zero_le _
    | some j => exact j.isLt
  have ha := (sampledBits_length _).trans hw
  have hb := (sampledBits_length e.color.val).trans e.color.isLt.le
  simp only [pendingWord,pack,List.flatMap_cons,List.flatMap_nil,frame,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,bundleBits,List.length_ofFn]
  omega

-- uses: sampledTable_length sampledBits_length
theorem resultWords_length (hm : I.m ≤ N) (hn : I.n ≤ N) (hN : 1 ≤ N)
    (R : Requested I) (a : Alloc I) :
    (rootsWord R).length ≤ 3*N^2 ∧ (out I a).length ≤ 3*N^2 := by
  have hw {n : ℕ} (h : n ≤ N) (f : Fin n → Word) (hf : ∀ i, (f i).length ≤ N) :
      (tab f).length ≤ 3*N^2 := by
    refine (sampledTable_length f hf).trans ?_
    calc
      _ ≤ N * (3*N) := Nat.mul_le_mul h (by omega)
      _ = _ := by ring
  constructor
  · exact hw hn _ fun i => by simpa [bundleBits] using hm
  · refine hw hm _ fun g => (sampledBits_length _).trans ?_
    cases a g with
    | none => exact Nat.zero_le _
    | some i => exact Nat.le_trans i.isLt hn

-- uses: sampledTable_length
theorem countsWord_length (hm : I.m ≤ N) (hn : I.n ≤ N) (hN : 1 ≤ N)
    {T : TicketTable I} (he : ∀ g i, T g i ≤ N) :
    (countsWord T).length ≤ 7*N^3 := by
  have hcell (g : Fin I.m) :
      (tab fun i => List.replicate (T g i) true).length ≤ 3*N^2 := by
    refine (sampledTable_length _ (b := N) (fun i => by simpa using he g i)).trans ?_
    calc
      _ ≤ N * (3*N) := Nat.mul_le_mul hn (by omega)
      _ = _ := by ring
  refine (sampledTable_length _ hcell).trans ?_
  calc
    _ ≤ N * (7*N^2) := Nat.mul_le_mul hm (by nlinarith)
    _ = _ := by ring

-- uses: Explored.progress Explored.entries pendingWord_length packed_length_bound
theorem exploredWords_length (hm : I.m ≤ N) (hn : I.n ≤ N) (hN : 1 ≤ N)
    {ω : Labeling I} {F q R T} (h : Explored ω t F q R T) (ht : t ≤ N) :
    (pack (q.map pendingWord)).length ≤ 38*N^5 := by
  have hh : (∑ g, ∑ i, T g i) ≤ N*N*N := by
    calc
      _ ≤ ∑ _g : Fin I.m, ∑ _i : Fin I.n, N :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => (h.entries g i).trans ht
      _ = I.m * (I.n * N) := by simp
      _ ≤ _ := by rw [mul_assoc N]; exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hn)
  have hq : q.length ≤ 2*N^4 := by
    refine (Nat.le_add_left _ _).trans (h.progress.trans ?_)
    refine (Nat.add_le_add hn (Nat.mul_le_mul hn hh)).trans ?_
    have hz : N^1 ≤ N^4 := Nat.pow_le_pow_right hN (by decide)
    nlinarith
  have hw : ∀ w ∈ q.map pendingWord, w.length ≤ 9*N := by
    intro w hw
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
    exact pendingWord_length hm hn e
  refine (packed_length_bound hw).trans ?_
  rw [List.length_map]
  calc
    _ ≤ 2*N^4 * (19*N) := Nat.mul_le_mul hq (by omega)
    _ = _ := by ring

-- uses: rowWidth sampledBits_clog resultWords_length countsWord_length exploredWords_length packed_length_bound Explored.entries
theorem edgeReply_length (hm : I.m+1 ≤ L) (hn : I.n+1 ≤ L)
    (hl : (requestLawBits I D).length + 1 = L) {ω F e q R T}
    (h : Explored ω t F (e :: q) R T) {j : ℕ} (hj : j < rowDenominator (D.rows e.color)) :
    (driverReply j (edgeTail D (e :: q) R T)).length + 1 ≤ 600 * (L+(t+1))^5 := by
  let N := L+(t+1)
  have hN : 1 ≤ N := by unfold N; omega
  have hm' : I.m ≤ N := by unfold N; omega
  have hn' : I.n ≤ N := by unfold N; omega
  have ht : t ≤ N := by unfold N; omega
  have hr := (resultWords_length hm' hn' hN R (fun _ => none)).1
  have hc := countsWord_length hm' hn' hN (fun g i => (h.entries g i).trans ht)
  have hq := exploredWords_length hm' hn' hN h ht
  have hj' := (sampledBits_clog hj).trans (rowWidth D e.color)
  have hn1 : N ≤ N^5 := by simpa using (Nat.pow_le_pow_right hN (show 1 ≤ 5 by decide))
  have hn2 : N^2 ≤ N^5 := Nat.pow_le_pow_right hN (by decide)
  have hn3 : N^3 ≤ N^5 := Nat.pow_le_pow_right hN (by decide)
  have hL : L ≤ N := by unfold N; omega
  let xs := [natBits j,requestLawBits I D,pack ((e::q).map pendingWord),rootsWord R,countsWord T]
  have hxs : ∀ w ∈ xs, w.length ≤ 40*N^5 := by
    intro w hw
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
  change (pack xs).length + 1 ≤ 600*N^5
  have hh := packed_length_bound hxs
  rw [show xs.length = 5 from rfl] at hh
  omega

-- uses: sampledBits_length ticketOptions_length resultWords_length countsWord_length packed_length_bound
theorem ticketReply_length (hm : I.m+1 ≤ L) (hn : I.n+1 ≤ L)
    (hl : (requestLawBits I D).length + 1 = L) (R : Requested I) {T : TicketTable I}
    (he : ∀ g i, T g i ≤ t) (g : Fin I.m) (a : Alloc I)
    {j : ℕ} (hj : j < (ticketOptions T g).length) :
    (driverReply j (ticketTail D R T g.val a)).length + 1 ≤ 600 * (L+t)^5 := by
  let N := L+t
  have hN : 1 ≤ N := by unfold N; omega
  have hm' : I.m ≤ N := by unfold N; omega
  have hn' : I.n ≤ N := by unfold N; omega
  have ht : t ≤ N := by unfold N; omega
  obtain ⟨hr,ha⟩ := resultWords_length hm' hn' hN R a
  have hc := countsWord_length hm' hn' hN (fun g i => (he g i).trans ht)
  have hs : ∑ i, T g i ≤ N^2 := by
    calc
      _ ≤ ∑ _i : Fin I.n, N := Finset.sum_le_sum fun i _ => (he g i).trans ht
      _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right N hn'
  rw [ticketOptions_length] at hj
  have hj' := sampledBits_length j
  have hg := (sampledBits_length g.val).trans (g.isLt.le.trans hm')
  have hn1 : N ≤ N^5 := by simpa using (Nat.pow_le_pow_right hN (show 1 ≤ 5 by decide))
  have hn2 : N^2 ≤ N^5 := Nat.pow_le_pow_right hN (by decide)
  have hn3 : N^3 ≤ N^5 := Nat.pow_le_pow_right hN (by decide)
  have hL : L ≤ N := by unfold N; omega
  let xs := [natBits j,requestLawBits I D,[],rootsWord R,countsWord T,natBits g.val,out I a]
  have hxs : ∀ w ∈ xs, w.length ≤ 40*N^5 := by
    intro w hw
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Nat.zero_le _ | omega
  change (pack xs).length + 1 ≤ 600*N^5
  have hh := packed_length_bound hxs
  rw [show xs.length = 7 from rfl] at hh
  omega

-- uses: drawWidth sampledBits_clog execute_length
theorem messageCost_bound {M : Machine} {x : Word} {m : SamplerMessage} {n j : ℕ}
    (h : wordComplete M x m.bits n) (hj : j < m.options) :
    m.cost x n j ≤ x.length + 20*n + 20 := by
  have hw : m.bits.length ≤ n := by
    have he := execute_length M x (List.replicate n ())
    rw [List.length_replicate] at he
    rw [← h.2,List.length_reverse]
    exact he
  cases m with
  | finish y =>
    simp only [SamplerMessage.cost,finishCost,SamplerMessage.bits,driverFinish,
      List.length_append,List.length_reverse,List.length_cons,List.length_nil] at hw ⊢
    omega
  | ask d tail =>
    change j < d at hj
    have he := drawWidth (Nat.zero_lt_of_lt hj)
    rw [drawInput,List.length_reverse] at he
    have hj' := sampledBits_clog hj
    simp only [SamplerMessage.cost,requestCost,replyCost,drawClock,SamplerMessage.bits,driverAsk,
      frame,List.length_append,List.length_reverse,List.length_cons,List.length_replicate,
      List.length_nil] at hw ⊢
    omega

def controllerFactor (A b : ℕ) := 620 + 20*A*600^b
def controllerDegree (b : ℕ) := 5*b + 5

-- uses: messageCost_bound
theorem delivered_of_run {M : Machine} {x : Word} {m : SamplerMessage} {A b : ℕ}
    (hx : x.length + 1 ≤ 600 * (L+t)^5)
    (h : Runs M x m.bits (A * (x.length + 1 : ℝ)^b)) :
    Delivered M x (callPrice (controllerFactor A b) (controllerDegree b) L t) m := by
  obtain ⟨n,hn,hw⟩ := h
  have hN : 1 ≤ L+t := by by_contra! h; rw [show L+t = 0 by omega] at hx; simp at hx
  have hn' : n ≤ A * (x.length + 1)^b := by exact_mod_cast hn
  have hp : (L+t)^5 ≤ (L+t)^(controllerDegree b) :=
    Nat.pow_le_pow_right hN (by unfold controllerDegree; omega)
  have hq : (L+t)^(5*b) ≤ (L+t)^(controllerDegree b) :=
    Nat.pow_le_pow_right hN (by unfold controllerDegree; omega)
  have hi : 1 ≤ (L+t)^(controllerDegree b) := Nat.one_le_pow _ _ hN
  have hb : n ≤ A*600^b*(L+t)^(controllerDegree b) := by
    refine hn'.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx b)).trans ?_)
    rw [mul_pow,←pow_mul,←mul_assoc]
    exact Nat.mul_le_mul_left _ hq
  refine ⟨n,hw,fun j hj => ?_⟩
  have hm := messageCost_bound (m := m) hw hj
  rw [callPrice]
  norm_cast
  unfold controllerFactor
  rw [add_mul]
  nlinarith

end
end SantaClaus
