import C5InducedMatchings.Tightness
import C5InducedMatchings.EqualityBlocks
import C5InducedMatchings.Main

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

/-- A tight, triangle-free private witness determines the two saturated chain sides. -/
theorem zeroBlock_of_tight_cover {W : Finset V} {u v : V}
    (hu : u ∈ W) (hv : v ∈ W) (huv : G.Adj u v)
    (hDom : ∀ x ∈ W, G.Adj u x ∨ G.Adj v x)
    (hTri : G.TriangleFreeOn W) (hPair : G.NoInducedPairOn W)
    (hCover : G.CoversPrivate W u v) {P : Finset (Sym2 V)}
    (hP : P ⊆ G.support) (hEnds : ∀ e ∈ P, ∀ x ∈ e, x ∈ W)
    (hEq : G.conflictCount s(u,v) + G.mass P =
      2 * (G.maxDegree * G.maxSupportDegree)) :
    ∃ B : ZeroBlock G G.maxDegree G.maxSupportDegree,
      B.vertices = W ∧ B.edge = s(u,v) := by
  have hle := G.conflictCount_add_mass_le_of_covers huv hCover hP hEnds
  have hBu := G.neighborDegreeSum_le u
  have hBv := G.neighborDegreeSum_le v
  have hua : G.neighborDegreeSum u = G.maxDegree * G.maxSupportDegree := by omega
  have hva : G.neighborDegreeSum v = G.maxDegree * G.maxSupportDegree := by omega
  have heq' : G.conflictCount s(u,v) + G.mass P =
      G.neighborDegreeSum u + G.neighborDegreeSum v := by omega
  obtain ⟨hsubu,hsubv⟩ := G.tight_cover_neighbors_subset huv hCover hP hEnds heq'
  have hcomm := G.tight_cover_no_common_neighbor huv hCover hP hEnds heq'
  have hD := G.maxDegree_pos_of_adj huv
  obtain ⟨hcU, hregU⟩ := G.saturated_neighbor_set hD hua
  obtain ⟨hcV, hregV⟩ := G.saturated_neighbor_set hD hva
  have hdis : Disjoint (G.neighbors v) (G.neighbors u) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hcomm x (G.mem_neighbors.mp hy) (G.mem_neighbors.mp hx)
  have hiV {x y : V} (hx : x ∈ G.neighbors v) (hy : y ∈ G.neighbors v) :
      ¬ G.Adj x y := by
    intro h
    exact hTri hv (hsubv hx) (hsubv hy) (G.mem_neighbors.mp hx) h
      (G.adj_symm (G.mem_neighbors.mp hy))
  have hiU {x y : V} (hx : x ∈ G.neighbors u) (hy : y ∈ G.neighbors u) :
      ¬ G.Adj x y := by
    intro h
    exact hTri hu (hsubu hx) (hsubu hy) (G.mem_neighbors.mp hx) h
      (G.adj_symm (G.mem_neighbors.mp hy))
  let B : ZeroBlock G G.maxDegree G.maxSupportDegree := {
    side := fun b => if b then G.neighbors u else G.neighbors v
    root := fun b => if b then v else u
    root_mem := by
      intro b
      cases b <;> simp [huv, G.adj_symm huv]
    side_card := by
      intro b
      cases b
      · exact hcV
      · exact hcU
    disjoint := hdis
    side_indep := by
      intro b x y
      cases b
      · exact hiV
      · exact hiU
    root_nb := by intro b w; cases b <;> simp
    nested := by
      intro b x y
      cases b
      · exact fun hx hy => G.nested_of_noInducedPairOn hPair hsubv hsubu hdis (@hiV) (@hiU) hx hy
      · exact fun hx hy => G.nested_of_noInducedPairOn hPair hsubu hsubv hdis.symm (@hiU) (@hiV) hx hy
    regular := by intro b x; cases b; exact hregV x; exact hregU x
  }
  refine ⟨B, ?_, rfl⟩
  change G.neighbors v ∪ G.neighbors u = W
  apply subset_antisymm (union_subset hsubv hsubu)
  intro x hx
  rcases hDom x hx with h | h
  · exact mem_union_right _ (G.mem_neighbors.mpr h)
  · exact mem_union_left _ (G.mem_neighbors.mpr h)

namespace ZeroBlock

variable {G} {D s : ℕ} (B : ZeroBlock G D s)

theorem endpoint_mem_vertices {x : V} (hx : x ∈ B.edge) : x ∈ B.vertices := by
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact B.mem_vertices (B.root_mem false)
  · exact B.mem_vertices (B.root_mem true)

theorem adj_root_of_mem_vertices {x : V} (hx : x ∈ B.vertices) :
    ∃ z ∈ B.edge, G.Adj z x := by
  obtain ⟨i, hi⟩ := B.exists_side hx
  refine ⟨B.root (!i), ?_, ?_⟩
  · cases i <;> simp [edge]
  · exact (B.root_nb (!i) x).mpr (by simpa using hi)

theorem outside_of_avoid {x : V} (h : ∀ z ∈ B.edge, ¬ G.Adj z x) : x ∉ B.vertices := by
  intro hx
  obtain ⟨z,hz,hzx⟩ := B.adj_root_of_mem_vertices hx
  exact h z hz hzx

theorem no_adj_endpoint_outside {x z : V} (hx : x ∉ B.vertices) (hz : z ∈ B.edge) :
    ¬ G.Adj x z := by
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
    exact fun h => B.root_no_out hx _ (G.adj_symm h)

theorem disjoint_of_privateTo {C : ZeroBlock G D s} {M : Finset (Sym2 V)}
    (hB : B.PrivateTo M) (hC : C.PrivateTo M) (hBC : B.edge ≠ C.edge) :
    Disjoint B.vertices C.vertices := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨z,hz,hzx⟩ := C.adj_root_of_mem_vertices hx'
  exact (hB.2 x hx C.edge hC.1 (Ne.symm hBC) z hz).2 (G.adj_symm hzx)

end ZeroBlock

/-- Replace a zero-deficit member by the distinguished edge of its private chain block. -/
theorem zeroBlock_replace (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.OptimalMatching M) {e : Sym2 V} (he : e ∈ M)
    (hZero : G.localDeficit M e = 0) :
    ∃ B : ZeroBlock G G.maxDegree G.maxSupportDegree,
      B.vertices = G.privateVertices M e ∧
      G.OptimalMatching (M.erase e ∪ {B.edge}) ∧
      B.PrivateTo (M.erase e ∪ {B.edge}) ∧
      (∀ C : ZeroBlock G G.maxDegree G.maxSupportDegree,
        C.PrivateTo M → C.edge ≠ e → C.PrivateTo (M.erase e ∪ {B.edge})) := by
  classical
  let W := G.privateVertices M e
  let P := G.privateSet M e
  have hLocal := hM.toLocal G
  obtain ⟨u,hu,v,hv,hf,huv,hCover,hBranch⟩ := G.exists_private_cover hC5 hLocal he
  have hP : P ⊆ G.support := fun _ hp => (G.mem_privateSet.mp hp).1
  have hEnds : ∀ a ∈ P, ∀ x ∈ a, x ∈ W :=
    fun a ha x hx => G.mem_privateVertices.mpr ⟨a,ha,hx⟩
  have hLower := hLocal.privateMinimal e he _ hf
  have hUpper := G.conflictCount_add_mass_le_of_covers huv hCover hP hEnds
  have hBu := G.neighborDegreeSum_le u
  have hBv := G.neighborDegreeSum_le v
  have hEq : G.conflictCount e + G.mass P = 2 * (G.maxDegree * G.maxSupportDegree) :=
    (G.localDeficit_eq_zero_iff hC5 hLocal he).mp hZero
  have hfEq : G.conflictCount s(u,v) + G.mass P = 2 * (G.maxDegree * G.maxSupportDegree) := by omega
  have hScoreEq : G.conflictCount s(u,v) + G.mass P =
      G.neighborDegreeSum u + G.neighborDegreeSum v := by omega
  have hCost : G.conflictCount s(u,v) = G.conflictCount e := by omega
  obtain ⟨hTri,hDom⟩ : G.TriangleFreeOn W ∧ (∀ x ∈ W, G.Adj u x ∨ G.Adj v x) := by
    rcases hBranch with ht | ⟨t,_,hut,hvt⟩
    · exact ht
    · exact (G.tight_cover_no_common_neighbor huv hCover hP hEnds hScoreEq t hut hvt).elim
  have hPair : G.NoInducedPairOn W := by
    intro a b c d ha hb hc hd hab hcd
    exact hLocal.privatePair e he _ (G.privateVertices_induce hLocal ha hb hab)
      _ (G.privateVertices_induce hLocal hc hd hcd)
  obtain ⟨B,hW,hEdge⟩ := G.zeroBlock_of_tight_cover hu hv huv hDom hTri hPair hCover hP hEnds hfEq
  have hBf : B.edge ∈ P := hEdge ▸ hf
  obtain ⟨hN,hDis⟩ := G.replace_with_private hM.induced
    (G.induced_singleton (hP hBf)) (singleton_subset_iff.mpr hBf)
  have hNcard : (M.erase e ∪ {B.edge}).card = M.card := by
    rw [card_union_of_disjoint hDis, card_erase_of_mem he, card_singleton]
    have hp := card_pos.mpr ⟨e,he⟩
    omega
  have hNcost : (∑ f ∈ M.erase e ∪ {B.edge}, G.conflictCount f) =
      ∑ f ∈ M, G.conflictCount f := by
    rw [sum_union hDis, sum_singleton, hEdge, hCost, sum_erase_add M _ he]
  refine ⟨B,hW,⟨hN,hNcard.trans hM.maximum,?_⟩,?_,?_⟩
  · intro N hI hCard
    rw [hNcost]
    exact hM.minimal N hI (hCard.trans hNcard)
  · refine ⟨mem_union_right _ (mem_singleton_self _), ?_⟩
    intro x hx f hfm hne z hz
    have hfe : f ∈ M.erase e := by
      rcases mem_union.mp hfm with h | h
      · exact h
      · exact (hne (mem_singleton.mp h)).elim
    have h := G.privateVertices_avoid (hW ▸ hx) (mem_of_mem_erase hfe)
      (ne_of_mem_erase hfe) hz
    exact ⟨fun hh => h (Or.inl hh.symm), fun hh => h (Or.inr (G.adj_symm hh))⟩
  · intro C hC hCe
    refine ⟨mem_union_left _ (mem_erase.mpr ⟨hCe,hC.1⟩), ?_⟩
    have hOutside (x : V) (hx : x ∈ C.vertices) : x ∉ B.vertices := by
      intro hx'
      obtain ⟨z,hz,hzx⟩ := C.adj_root_of_mem_vertices hx
      exact G.privateVertices_avoid (hW ▸ hx') hC.1 hCe hz (Or.inr hzx)
    intro x hx f hfm hne z hz
    rcases mem_union.mp hfm with old | new
    · exact hC.2 x hx f (mem_of_mem_erase old) hne z hz
    · obtain rfl := mem_singleton.mp new
      exact ⟨fun h => hOutside x hx (h.symm ▸ B.endpoint_mem_vertices hz),
        B.no_adj_endpoint_outside (hOutside x hx) hz⟩

end C5InducedMatchings.MultiGraph
