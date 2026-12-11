import C5InducedMatchings.FixedRegions
import C5InducedMatchings.EqualityComponents
import C5InducedMatchings.StabilityCounts

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

theorem matching_endpoint_in_block {D s : ℕ} {B : ZeroBlock G D s}
    {M : Finset (Sym2 V)} (hB : B.PrivateTo M)
    {e : Sym2 V} (he : e ∈ M) {x : V} (hx : x ∈ e) (hW : x ∈ B.vertices) :
    e = B.edge := by
  by_contra hne
  exact (hB.2 x hW e he hne x hx).1 rfl

/-- An untouched block belongs to an isolated chain component or to a paired
eight-cycle component. The matching has at most two members in that component. -/
theorem exists_untouched_component (hC5 : G.NoC5) {M F : Finset (Sym2 V)}
    (hM : G.OptimalMatching M) (hF : G.FixedBlocks M F)
    {B : ZeroBlock G G.maxDegree G.maxSupportDegree}
    (hBF : B.edge ∈ F) (hB : B.PrivateTo M)
    (hUntouched : ∀ x ∈ B.vertices, ∀ y ∈ G.haloUnion (M \ F), ¬ G.Adj x y) :
    ∃ (W : Finset V) (L : Finset (Sym2 V)),
      B.vertices ⊆ W ∧ G.EqualityComponent G.maxDegree G.maxSupportDegree W ∧
      (∀ x ∈ W, ∃ e ∈ F, x ∈ G.halo e ∧ G.halo e ⊆ W) ∧
      L.card ≤ 2 ∧ ∀ e ∈ M, ∀ x ∈ e, x ∈ W → e ∈ L := by
  classical
  by_cases hOutside : ∃ x ∈ B.vertices, ∃ y ∉ B.vertices, G.Adj x y
  · obtain ⟨x,hx,y,hy,hxy⟩ := hOutside
    have hMatch := G.neighbor_of_fixed_in_matching_halos hC5 hM hB hx hxy
    have hFixed : y ∈ F.biUnion G.halo := by
      rcases (G.mem_matching_halos_iff hF).mp hMatch with h | h
      · exact h
      · exact (hUntouched x hx y h hxy).elim
    obtain ⟨f,hf,hfy⟩ := mem_biUnion.mp hFixed
    obtain ⟨C,rfl,hC⟩ := hF.2 f hf
    have hyC : y ∈ C.vertices := G.halo_eq_block C ▸ hfy
    have hne : B.edge ≠ C.edge := by
      intro h
      rw [← h, G.halo_eq_block B] at hfy
      exact hy hfy
    have hBC := B.disjoint_of_privateTo hB hC hne
    obtain ⟨i,hxi⟩ := B.exists_side hx
    obtain ⟨j,hyj⟩ := C.exists_side hyC
    have hPair := ZeroBlock.pairing hC5 hM le_rfl hB hC hBC hxi hyj hxy
    refine ⟨B.vertices ∪ C.vertices, {B.edge,C.edge}, subset_union_left,
      hPair.toEqualityComponent hBC hx hyC hxy, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_union.mp hz with h | h
      · exact ⟨B.edge,hBF,(G.halo_eq_block B).symm ▸ h,
          (G.halo_eq_block B).symm ▸ subset_union_left⟩
      · exact ⟨C.edge,hf,(G.halo_eq_block C).symm ▸ h,
          (G.halo_eq_block C).symm ▸ subset_union_right⟩
    · rw [card_pair hne]
    · intro e he z hz hW
      rcases mem_union.mp hW with h | h
      · exact mem_insert.mpr (Or.inl (G.matching_endpoint_in_block hB he hz h))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (G.matching_endpoint_in_block hC he hz h)))
  · have hClosed : ∀ x ∈ B.vertices, ∀ y, G.Adj x y → y ∈ B.vertices := by
      intro x hx y hxy
      by_contra hy
      exact hOutside ⟨x,hx,y,hy,hxy⟩
    refine ⟨B.vertices, {B.edge}, Subset.rfl, B.equalityComponent_if_no_outside hClosed, ?_, by simp, ?_⟩
    · intro x hx
      exact ⟨B.edge,hBF,(G.halo_eq_block B).symm ▸ hx,(G.halo_eq_block B).symm ▸ Subset.rfl⟩
    · intro e he x hx hW
      exact mem_singleton.mpr (G.matching_endpoint_in_block hB he hx hW)

end C5InducedMatchings.MultiGraph
