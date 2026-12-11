import C5InducedMatchings.BlockBoundary

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

theorem fixed_halo_disjoint {M F : Finset (Sym2 V)}
    (hF : G.FixedBlocks M F) {e f : Sym2 V} (he : e ∈ F) (hf : f ∈ F) (hne : e ≠ f) :
    Disjoint (G.halo e) (G.halo f) := by
  obtain ⟨B,rfl,hB⟩ := hF.2 e he
  obtain ⟨C,rfl,hC⟩ := hF.2 f hf
  rw [G.halo_eq_block B, G.halo_eq_block C]
  exact B.disjoint_of_privateTo hB hC hne

theorem fixed_unfixed_halos_disjoint {M F : Finset (Sym2 V)}
    (hF : G.FixedBlocks M F) :
    Disjoint (F.biUnion G.halo) ((M \ F).biUnion G.halo) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp hx
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx'
  obtain ⟨B,rfl,hB⟩ := hF.2 f hf
  rw [G.halo_eq_block B] at hxf
  obtain ⟨z,hz,hadj⟩ := G.mem_halo.mp hxe
  have hne : e ≠ B.edge := fun h => (mem_sdiff.mp he).2 (h ▸ hf)
  exact (hB.2 x hxf e (mem_sdiff.mp he).1 hne z hz).2 (G.adj_symm hadj)

theorem mem_matching_halos_iff {M F : Finset (Sym2 V)}
    (hF : G.FixedBlocks M F) {x : V} :
    x ∈ M.biUnion G.halo ↔ x ∈ F.biUnion G.halo ∨ x ∈ (M \ F).biUnion G.halo := by
  classical
  simp only [mem_biUnion, mem_sdiff]
  constructor
  · rintro ⟨e,he,hx⟩
    by_cases hf : e ∈ F
    · exact Or.inl ⟨e,hf,hx⟩
    · exact Or.inr ⟨e,⟨he,hf⟩,hx⟩
  · rintro (⟨e,he,hx⟩ | ⟨e,⟨he,_⟩,hx⟩)
    · exact ⟨e,hF.1 he,hx⟩
    · exact ⟨e,he,hx⟩

theorem matching_halos_cover_edges {M : Finset (Sym2 V)}
    (hM : G.LocalMatching M) {x y : V} (hxy : G.Adj x y) :
    x ∈ M.biUnion G.halo ∨ y ∈ M.biUnion G.halo := by
  classical
  obtain ⟨e,he,hc⟩ := hM.dominates _ (G.mk_mem_support.mpr hxy)
  obtain ⟨z,hz,hzh⟩ := (G.conflict_iff_meets_halo (hM.induced.1 he)).mp hc
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact Or.inl (mem_biUnion.mpr ⟨e,he,hzh⟩)
  · exact Or.inr (mem_biUnion.mpr ⟨e,he,hzh⟩)

theorem neighbor_of_fixed_in_matching_halos (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.OptimalMatching M) {B : ZeroBlock G G.maxDegree G.maxSupportDegree}
    (hB : B.PrivateTo M) {x y : V} (hx : x ∈ B.vertices) (hxy : G.Adj x y) :
    y ∈ M.biUnion G.halo := by
  classical
  by_contra hn
  have he := hM.induced.1 hB.1
  have hy : y ∉ B.vertices := by
    intro hy
    exact hn (mem_biUnion.mpr ⟨B.edge,hB.1,(G.halo_eq_block B).symm ▸ hy⟩)
  have hPrivate : s(x,y) ∈ G.privateSet M B.edge := by
    refine G.mem_privateSet.mpr ⟨G.mk_mem_support.mpr hxy, ?_, ?_⟩
    · exact (G.conflict_iff_meets_halo he).mpr
        ⟨x, by simp, (G.halo_eq_block B).symm ▸ hx⟩
    · intro f hf hne hConf
      obtain ⟨z,hz,hh⟩ := (G.conflict_iff_meets_halo (hM.induced.1 hf)).mp hConf
      rcases Sym2.mem_iff.mp hz with hzx | hzy
      · subst z
        obtain ⟨w,hw,hwx⟩ := G.mem_halo.mp hh
        exact (hB.2 x hx f hf hne w hw).2 (G.adj_symm hwx)
      · exact hn (mem_biUnion.mpr ⟨f,hf,hzy ▸ hh⟩)
  rw [G.block_private_eq_internal hC5 hM hB] at hPrivate
  exact hy ((G.mem_internalEdges.mp hPrivate).2 y (by simp))

theorem nonisolated_outside_fixed_halos (hC5 : G.NoC5) {M F : Finset (Sym2 V)}
    (hM : G.OptimalMatching M) (hF : G.FixedBlocks M F) {x y : V}
    (hx : x ∉ F.biUnion G.halo) (hxy : G.Adj x y) :
    x ∈ (M \ F).biUnion G.halo ∨
      (x ∉ (M \ F).biUnion G.halo ∧ y ∈ (M \ F).biUnion G.halo) := by
  classical
  by_cases hk : x ∈ (M \ F).biUnion G.halo
  · exact Or.inl hk
  · refine Or.inr ⟨hk,?_⟩
    have hxm : x ∉ M.biUnion G.halo := by
      rw [G.mem_matching_halos_iff hF]
      exact not_or.mpr ⟨hx,hk⟩
    have hym : y ∈ M.biUnion G.halo :=
      (G.matching_halos_cover_edges (hM.toLocal G) hxy).resolve_left hxm
    rcases (G.mem_matching_halos_iff hF).mp hym with h | h
    · obtain ⟨f,hf,hy⟩ := mem_biUnion.mp h
      obtain ⟨B,rfl,hB⟩ := hF.2 f hf
      rw [G.halo_eq_block B] at hy
      exact (hxm (G.neighbor_of_fixed_in_matching_halos hC5 hM hB hy (G.adj_symm hxy))).elim
    · exact h

end C5InducedMatchings.MultiGraph
