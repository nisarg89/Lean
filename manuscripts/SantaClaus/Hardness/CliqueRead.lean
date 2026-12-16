import SantaClaus.Hardness.TrialDriver

/-! Read the graph, handling trivial inputs before choosing nonempty groups. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity EqualityMachine
open scoped Classical

def tiny (b : Bool) : CliqueInput := ⟨2,2,fun _ _ => b⟩

def normal (G : CliqueInput) :=
  if 1 ≤ G.k ∧ G.k ≤ G.V then G else tiny (decide (G.k = 0))

def graph (G : CliqueInput) := Source.clique (normal G)

theorem tiny_yes (b : Bool) : IsCliqueYes (tiny b) ↔ b = true := by
  change (∃ S : Finset (Fin 2), S.card = 2 ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → b = true) ↔ _
  constructor
  · rintro ⟨S,h,he⟩
    have hs : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h)
    subst S
    exact he 0 (by simp) 1 (by simp) (by decide)
  · exact fun h => ⟨Finset.univ,by simp,fun _ _ _ _ _ => h⟩

theorem graph_yes (G : CliqueInput) : (graph G).yes ↔ IsCliqueYes G := by
  change IsCliqueYes (normal G) ↔ _
  unfold normal
  split
  · rfl
  · rename_i h
    rw [tiny_yes,decide_eq_true_eq]
    constructor
    · exact fun he => ⟨∅,by simp [he],by simp⟩
    · rintro ⟨S,hS,_⟩
      have hle := Finset.card_le_univ S
      rw [Fintype.card_fin,hS] at hle
      omega

theorem graph_range (G : CliqueInput) :
    1 ≤ (normal G).k ∧ (normal G).k ≤ (normal G).V ∧
      (normal G).k ≤ G.k + 2 ∧ (normal G).V ≤ G.V + 2 := by
  unfold normal
  split
  · omega
  · simp [tiny]

theorem graph_length (G : CliqueInput) : G.V ≤ (cliqueBits G).length ∧
    (G.k ≤ G.V → (cliqueBits G).length ≤ 16*(G.V+1)^2) := by
  change G.V ≤ (pack [natBits G.V,natBits G.k,CliqueProgram.matrix G.edge]).length ∧
    (G.k ≤ G.V → (pack [natBits G.V,natBits G.k,CliqueProgram.matrix G.edge]).length ≤ _)
  simp only [pack_length,matrix_length,show (pack []).length = 0 by rfl]
  constructor
  · nlinarith
  · intro hk
    nlinarith [nat_length G.V,nat_length G.k]

def vRead (w : Word) := cappedNat (fieldAt w 0) (w.length + 1)
def kRead (w : Word) := cappedNat (fieldAt w 1) (w.length + 1)
def legal (w : Word) := 1 ≤ kRead w ∧ kRead w ≤ vRead w
def fixedInput (w : Word) :=
  if legal w then w else if kRead w = 0 then cliqueBits (tiny true) else cliqueBits (tiny false)

theorem fixed_exact (G : CliqueInput) : fixedInput (cliqueBits G) = cliqueBits (normal G) := by
  have hv := (graph_length G).1
  have hV : vRead (cliqueBits G) = G.V := by
    rw [vRead,show fieldAt (cliqueBits G) 0 = natBits G.V from fieldAt_pack _ 0 (by simp)]
    exact cappedNat_bits (by omega)
  have hK : kRead (cliqueBits G) = min G.k ((cliqueBits G).length+1) := by
    rw [kRead,show fieldAt (cliqueBits G) 1 = natBits G.k from fieldAt_pack _ 1 (by simp)]
    simp only [cappedNat,natBits,Nat.fromBitsLE_bits]
  have hgood : legal (cliqueBits G) ↔ 1 ≤ G.k ∧ G.k ≤ G.V := by
    rw [legal,hV,hK]
    omega
  rw [fixedInput,normal,if_congr hgood rfl rfl]
  split
  · rfl
  · by_cases h : G.k = 0
    · simp [hK,h]
    · simp [hK,h,show min G.k ((cliqueBits G).length+1) ≠ 0 by omega]

theorem fixed_fp : fixedInput ∈ FP ∧ UnaryFn kRead ∧ UnaryFn vRead := by
  have hb := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  have hK : UnaryFn kRead := cappedNat_fp (fieldAt_fp id_mem_FP (UnaryFn.const 1)) hb
  have hV : UnaryFn vRead := cappedNat_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0)) hb
  have h : FPPred legal := (FPPred.le (UnaryFn.const 1) hK).and (FPPred.le hK hV)
  exact ⟨h.ite_mem_FP id_mem_FP ((FPPred.eq hK (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP _) (constFn_mem_FP _)),hK,hV⟩

theorem graph_read : Nonempty (Read cliqueBits graph (fun G => (graph G).k) 6) := by
  obtain ⟨hf,hk,hv⟩ := fixed_fp
  have hK (G : CliqueInput) : kRead (fixedInput (cliqueBits G)) = (graph G).k := by
    rw [fixed_exact,kRead,show fieldAt (cliqueBits (normal G)) 1 = natBits (normal G).k
      from fieldAt_pack _ 1 (by simp)]
    apply cappedNat_bits
    exact (graph_range G).2.1.trans ((graph_length (normal G)).1.trans (Nat.le_succ _))
  refine ⟨⟨fun w => pack [natBits 1,fixedInput w],kRead ∘ fixedInput,
    vRead ∘ fixedInput,kRead ∘ fixedInput,?_,hk.comp hf,hv.comp hf,hk.comp hf,
    ?_,hK,?_,hK,fun _ => rfl,?_,?_,fun G => (graph_range G).1,fun _ => le_rfl⟩⟩
  · exact Cobham.appendFn_mem_FP (constFn_mem_FP (frame (natBits 1)))
      (Cobham.appendFn_mem_FP (frame_fp hf) (constFn_mem_FP []))
  · intro G
    rw [fixed_exact]
    rfl
  · intro G
    rw [Function.comp_apply,fixed_exact,vRead,
      show fieldAt (cliqueBits (normal G)) 0 = natBits (normal G).V from
        fieldAt_pack _ 0 (by simp)]
    change _ = max 1 (normal G).V
    rw [max_eq_right ((graph_range G).1.trans (graph_range G).2.1)]
    exact cappedNat_bits ((graph_length _).1.trans (Nat.le_succ _))
  · exact fun G => .inr (.inl ⟨normal G,rfl,(graph_range G).2.1⟩)
  · exact fun _ => le_max_left _ _

end SantaClaus.Trial
