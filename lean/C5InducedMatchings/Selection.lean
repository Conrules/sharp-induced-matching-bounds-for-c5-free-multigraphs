import C5InducedMatchings.Counting

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

/-- A maximum induced matching with minimum total conflict count. -/
structure OptimalMatching (M : Finset (Sym2 V)) : Prop where
  induced : G.IsInducedMatching M
  maximum : M.card = G.inducedMatchingNumber
  minimal : ∀ N : Finset (Sym2 V), G.IsInducedMatching N → N.card = M.card →
    (∑ e ∈ M, G.conflictCount e) ≤ ∑ e ∈ N, G.conflictCount e

/-- The three local-search stopping conditions suffice for the edge bound. -/
structure LocalMatching (M : Finset (Sym2 V)) : Prop where
  induced : G.IsInducedMatching M
  dominates : ∀ f ∈ G.support, ∃ e ∈ M, G.Conflict e f
  privatePair : ∀ e ∈ M, ∀ f ∈ G.privateSet M e, ∀ g ∈ G.privateSet M e, G.Conflict f g
  privateMinimal : ∀ e ∈ M, ∀ f ∈ G.privateSet M e, G.conflictCount e ≤ G.conflictCount f

theorem exists_optimal_matching : ∃ M, G.OptimalMatching M := by
  classical
  have hempty : G.IsInducedMatching ∅ := by
    constructor <;> simp
  have hnon : G.inducedMatchings.Nonempty := ⟨∅, G.mem_inducedMatchings.mpr hempty⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image G.inducedMatchings Finset.card hnon
  have hEq : M.card = G.inducedMatchingNumber := by
    apply le_antisymm
    · exact G.card_le_inducedMatchingNumber (G.mem_inducedMatchings.mp hM)
    · exact Finset.sup_le (fun P hP => hmax P hP)
  let family := G.inducedMatchings.filter (fun N => N.card = G.inducedMatchingNumber)
  have hfamNonempty : family.Nonempty := ⟨M, mem_filter.mpr ⟨hM, hEq⟩⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image family (fun N => ∑ e ∈ N, G.conflictCount e) hfamNonempty
  obtain ⟨hP₁, hP₂⟩ := mem_filter.mp hP
  exact ⟨P, G.mem_inducedMatchings.mp hP₁, hP₂, fun N hN hc =>
    hmin N (mem_filter.mpr ⟨G.mem_inducedMatchings.mpr hN, hc.trans hP₂⟩)⟩

theorem induced_union
    {M N : Finset (Sym2 V)} (hM : G.IsInducedMatching M) (hN : G.IsInducedMatching N)
    (hCross : ∀ e ∈ M, ∀ f ∈ N, ¬ G.Conflict e f) : G.IsInducedMatching (M ∪ N) := by
  constructor
  · exact union_subset hM.1 hN.1
  · intro e he f hf hne
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact hM.2 he hf hne
    · exact hCross e he f hf
    · exact fun h => hCross f hf e he (G.conflict_symm h)
    · exact hN.2 he hf hne

theorem induced_subset {M N : Finset (Sym2 V)} (hM : G.IsInducedMatching M) (h : N ⊆ M) :
    G.IsInducedMatching N :=
  ⟨h.trans hM.1, fun _ he _ hf hne => hM.2 (h he) (h hf) hne⟩

theorem induced_singleton {f : Sym2 V} (h : f ∈ G.support) :
    G.IsInducedMatching {f} := by
  constructor
  · exact singleton_subset_iff.mpr h
  · intro e he g hg hne
    exact (hne ((mem_singleton.mp he).trans (mem_singleton.mp hg).symm)).elim

theorem induced_pair {e f : Sym2 V} (he : e ∈ G.support) (hf : f ∈ G.support)
    (h : ¬ G.Conflict e f) : G.IsInducedMatching {e,f} := by
  have hh := G.induced_union (G.induced_singleton he) (G.induced_singleton hf) (by simpa)
  simpa [Finset.singleton_union] using hh

theorem replace_with_private
    {M T : Finset (Sym2 V)} {e : Sym2 V}
    (hM : G.IsInducedMatching M) (hT : G.IsInducedMatching T) (ht : T ⊆ G.privateSet M e) :
    G.IsInducedMatching (M.erase e ∪ T) ∧ Disjoint (M.erase e) T := by
  have hh (t : Sym2 V) (hm : t ∈ M.erase e) (f : Sym2 V) (hf : f ∈ T) : ¬ G.Conflict t f :=
    (G.mem_privateSet.mp (ht hf)).2.2 t (mem_of_mem_erase hm) (ne_of_mem_erase hm)
  refine ⟨G.induced_union (G.induced_subset hM (erase_subset ..)) hT hh, ?_⟩
  rw [Finset.disjoint_left]
  intro f h₁ h₂
  exact hh f h₁ f h₂ (G.conflict_self f)

theorem OptimalMatching.toLocal {M : Finset (Sym2 V)} (h : G.OptimalMatching M) :
    G.LocalMatching M := by
  classical
  refine ⟨h.induced, ?_, ?_, ?_⟩
  · intro f hf
    by_contra! no
    have hn : f ∉ M := fun hM => no f hM (G.conflict_self f)
    have hnew := G.induced_union h.induced (G.induced_singleton hf)
      (fun e he t ht => (mem_singleton.mp ht).symm ▸ no e he)
    have hl := G.card_le_inducedMatchingNumber hnew
    have hcard : (M ∪ {f}).card = M.card + 1 := by
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hn]
    rw [hcard, ← h.maximum] at hl
    omega
  · intro e he f hf g hg
    by_contra nc
    have hne : f ≠ g := fun heq => nc (heq ▸ G.conflict_self f)
    have hT := G.induced_pair (G.mem_privateSet.mp hf).1 (G.mem_privateSet.mp hg).1 nc
    have hh : ({f,g} : Finset (Sym2 V)) ⊆ G.privateSet M e := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hf
      · simpa only [mem_singleton.mp hx] using hg
    obtain ⟨hnew, hd⟩ := G.replace_with_private h.induced hT hh
    have hl := G.card_le_inducedMatchingNumber hnew
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem he, Finset.card_pair hne, ← h.maximum] at hl
    have hp : 0 < M.card := Finset.card_pos.mpr ⟨e,he⟩
    omega
  · intro e he f hf
    obtain ⟨hnew, hd⟩ := G.replace_with_private h.induced
      (G.induced_singleton (G.mem_privateSet.mp hf).1) (singleton_subset_iff.mpr hf)
    have hmcard : (M.erase e ∪ {f}).card = M.card := by
      rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem he, Finset.card_singleton]
      have hp : 0 < M.card := Finset.card_pos.mpr ⟨e,he⟩
      omega
    have hle := h.minimal _ hnew hmcard
    rw [Finset.sum_union hd, Finset.sum_singleton, ← Finset.sum_erase_add M _ he] at hle
    omega

noncomputable def privateVertices (M : Finset (Sym2 V)) (e : Sym2 V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ f ∈ G.privateSet M e, v ∈ f

@[simp] theorem mem_privateVertices {M : Finset (Sym2 V)} {e : Sym2 V} {v : V} :
    v ∈ G.privateVertices M e ↔ ∃ f ∈ G.privateSet M e, v ∈ f := by
  classical
  simp [privateVertices]

theorem mem_privateSet_self {M : Finset (Sym2 V)} {e : Sym2 V}
    (hM : G.IsInducedMatching M) (he : e ∈ M) : e ∈ G.privateSet M e := by
  refine G.mem_privateSet.mpr ⟨hM.1 he, G.conflict_self e, ?_⟩
  intro t ht hte
  exact hM.2 ht he hte

theorem privateVertices_nonempty {M : Finset (Sym2 V)} {e : Sym2 V}
    (hM : G.IsInducedMatching M) (he : e ∈ M) : (G.privateVertices M e).Nonempty := by
  have hp := G.mem_privateSet_self hM he
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨x, G.mem_privateVertices.mpr ⟨s(x,y),hp,by simp⟩⟩

theorem privateVertices_neighbor {M : Finset (Sym2 V)} {e : Sym2 V}
    {x : V} (hx : x ∈ G.privateVertices M e) :
    ∃ y ∈ G.privateVertices M e, G.Adj x y := by
  obtain ⟨f, hf, hxf⟩ := G.mem_privateVertices.mp hx
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxf
  exact ⟨y, G.mem_privateVertices.mpr ⟨s(x,y),hf,by simp⟩,
    G.mk_mem_support.mp (G.mem_privateSet.mp hf).1⟩

theorem privateVertices_avoid {M : Finset (Sym2 V)} {e t : Sym2 V}
    {x y : V} (hx : x ∈ G.privateVertices M e) (ht : t ∈ M) (hne : t ≠ e) (hy : y ∈ t) :
    ¬ (y = x ∨ G.Adj y x) := by
  obtain ⟨f,hf,hxf⟩ := G.mem_privateVertices.mp hx
  exact fun h => (G.mem_privateSet.mp hf).2.2 t ht hne ⟨y,hy,x,hxf,h⟩

theorem privateVertices_induce {M : Finset (Sym2 V)} {e : Sym2 V}
    (hM : G.LocalMatching M) {x y : V} (hx : x ∈ G.privateVertices M e)
    (hy : y ∈ G.privateVertices M e) (hxy : G.Adj x y) :
    s(x,y) ∈ G.privateSet M e := by
  have hs := G.mk_mem_support.mpr hxy
  have hn (t : Sym2 V) (ht : t ∈ M) (hne : t ≠ e) : ¬ G.Conflict t s(x,y) := by
    rintro ⟨u,hu,v,hv,h⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact G.privateVertices_avoid hx ht hne hu h
    · exact G.privateVertices_avoid hy ht hne hu h
  obtain ⟨t,ht,hc⟩ := hM.dominates _ hs
  have ht' : t = e := by
    by_contra hne
    exact hn t ht hne hc
  exact G.mem_privateSet.mpr ⟨hs, ht' ▸ hc, hn⟩

/-- The paper's weighted double count with the local-search stopping conditions. -/
theorem two_mul_edgeCount_le_conflict_private_sum
    {M : Finset (Sym2 V)} (hM : G.LocalMatching M) :
    2 * G.edgeCount ≤ ∑ e ∈ M, (G.conflictCount e + G.mass (G.privateSet M e)) := by
  classical
  have hPer (a : Sym2 V) (ha : a ∈ G.support) :
      2 * G.weight a ≤ ∑ e ∈ M,
        ((if G.Conflict e a then G.weight a else 0) +
          (if G.IsPrivate M e a then G.weight a else 0)) := by
    let C := M.filter (fun e => G.Conflict e a)
    have hmass : (∑ e ∈ M, if G.Conflict e a then G.weight a else 0) =
        C.card * G.weight a := by
      rw [← sum_filter]
      simp [C]
    obtain ⟨e,he,hc⟩ := hM.dominates a ha
    have heC : e ∈ C := mem_filter.mpr ⟨he,hc⟩
    have hp : 0 < C.card := card_pos.mpr ⟨e,heC⟩
    rw [sum_add_distrib, hmass]
    by_cases h₂ : 2 ≤ C.card
    · exact (Nat.mul_le_mul_right _ h₂).trans (Nat.le_add_right ..)
    · have h₁ : C.card = 1 := by omega
      have hPriv : G.IsPrivate M e a := by
        refine ⟨hc, fun f hf hne hfC => ?_⟩
        have hh : ({f,e} : Finset (Sym2 V)) ⊆ C :=
          insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hf,hfC⟩, singleton_subset_iff.mpr heC⟩
        have hCard := card_le_card hh
        rw [card_pair hne, h₁] at hCard
        omega
      have hle : G.weight a ≤ (∑ f ∈ M, if G.IsPrivate M f a then G.weight a else 0) := by
        have h :=
          Finset.single_le_sum (s := M) (f := fun f => if G.IsPrivate M f a then G.weight a else 0)
            (fun i _ => Nat.zero_le _) he
        simpa only [if_pos hPriv] using h
      rw [h₁, one_mul, two_mul]
      exact Nat.add_le_add_left hle _
  rw [G.edgeCount_eq_sum_support, Finset.mul_sum]
  calc
    _ ≤ ∑ a ∈ G.support, ∑ e ∈ M,
      ((if G.Conflict e a then G.weight a else 0) +
        (if G.IsPrivate M e a then G.weight a else 0)) := Finset.sum_le_sum hPer
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp [conflictCount, conflictSet, privateSet, mass, Finset.sum_filter, Finset.sum_add_distrib]

end C5InducedMatchings.MultiGraph
