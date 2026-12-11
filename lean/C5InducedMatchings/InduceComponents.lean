import C5InducedMatchings.EqualityComponents

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : MultiGraph V} {D S : ℕ}

set_option linter.unusedSectionVars false

theorem isComponentOn_eq_univ {W : Finset V} (hW : G.IsComponentOn W)
    (conn : G.simpleSupport.Connected) : W = univ := by
  obtain ⟨r, _, h⟩ := hW
  ext x
  exact ⟨fun _ => mem_univ _, fun _ => (h x).mpr (conn.preconnected r x)⟩

theorem isComponentOn_eq_of_inter {W Z : Finset V} (hW : G.IsComponentOn W)
    (hZ : G.IsComponentOn Z) {x : V} (hxW : x ∈ W) (hxZ : x ∈ Z) : W = Z := by
  obtain ⟨r, _, readW⟩ := hW
  obtain ⟨t, _, readZ⟩ := hZ
  have path := ((readW x).mp hxW).trans ((readZ x).mp hxZ).symm
  ext y
  constructor
  · exact fun hy => (readZ y).mpr (path.symm.trans ((readW y).mp hy))
  · exact fun hy => (readW y).mpr (path.trans ((readZ y).mp hy))

theorem induce_adj_of_mem {K : Finset V} {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) : (G.induce K).Adj x y ↔ G.Adj x y := by
  simp [G.induce_adj, hx, hy]

private theorem induce_reachable_of_walk {K W : Finset V} (hW : G.IsComponentOn W)
    (hsub : W ⊆ K) {x y : V} (w : G.simpleSupport.Walk x y) (hx : x ∈ W) :
    (G.induce K).simpleSupport.Reachable x y := by
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z adj _ ih =>
    have hy := isComponentOn_closed hW hx adj
    have kept : (G.induce K).simpleSupport.Adj x y :=
      G.induce_adj.mpr ⟨hsub hx, hsub hy, adj⟩
    exact kept.reachable.trans (ih hy)

/-- Keeping all vertices of a component preserves that exact component. -/
theorem isComponentOn_induce_of_subset {K W : Finset V} (hW : G.IsComponentOn W)
    (hsub : W ⊆ K) : (G.induce K).IsComponentOn W := by
  obtain ⟨r, hr, read⟩ := hW
  have closed : ∀ a ∈ W, ∀ b, (G.induce K).Adj a b → b ∈ W :=
    fun a ha b adj => isComponentOn_closed ⟨r, hr, read⟩ ha (G.induce_adj.mp adj).2.2
  refine ⟨r, hr, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨w⟩ := (read x).mp hx
    exact induce_reachable_of_walk ⟨r, hr, read⟩ hsub w hr
  · rintro ⟨w⟩
    exact walk_target_mem_of_adj_closed closed w hr

theorem degree_induce_of_closed {K W : Finset V}
    (closed : ∀ a ∈ W, ∀ b, G.Adj a b → b ∈ W)
    (hsub : W ⊆ K) {x : V} (hx : x ∈ W) : (G.induce K).degree x = G.degree x := by
  unfold degree
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ K
  · exact G.induce_weight (hsub hx) hy
  · have old : G.weight s(x,y) = 0 := Nat.eq_zero_of_not_pos fun adj =>
      hy (hsub (closed x hx y adj))
    have new : (G.induce K).weight s(x,y) = 0 := Nat.eq_zero_of_not_pos fun adj =>
      hy (G.induce_adj.mp adj).2.1
    exact new.trans old.symm

theorem supportDegree_induce_of_closed {K W : Finset V}
    (closed : ∀ a ∈ W, ∀ b, G.Adj a b → b ∈ W)
    (hsub : W ⊆ K) {x : V} (hx : x ∈ W) : (G.induce K).supportDegree x = G.supportDegree x := by
  unfold supportDegree
  congr 1
  ext y
  simp only [mem_neighbors, induce_adj]
  exact ⟨fun h => h.2.2, fun adj => ⟨hsub hx, hsub (closed x hx y adj), adj⟩⟩

/-- Deleting vertices outside an equality component preserves its full
classification with the original values of the weighted and support bounds. -/
theorem equalityComponent_induce_of_subset {K W : Finset V}
    (hW : G.EqualityComponent D S W) (hsub : W ⊆ K) :
    (G.induce K).EqualityComponent D S W := by
  obtain ⟨part, reg, shape⟩ := hW
  have closed : ∀ a ∈ W, ∀ b, G.Adj a b → b ∈ W :=
    fun _ ha _ adj => isComponentOn_closed part ha adj
  have sameAdj {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
      (G.induce K).Adj x y ↔ G.Adj x y := induce_adj_of_mem (hsub hx) (hsub hy)
  refine ⟨isComponentOn_induce_of_subset part hsub,
    fun x hx => (degree_induce_of_closed closed hsub hx).trans (reg x hx), ?_⟩
  rcases shape with chain | blowup
  · left
    obtain ⟨A, B, disjoint, union, cardA, cardB, indA, indB, nestA, nestB⟩ := chain
    have inA : A ⊆ W := fun a ha => union ▸ mem_union_left B ha
    have inB : B ⊆ W := fun b hb => union ▸ mem_union_right A hb
    refine ⟨A, B, disjoint, union, cardA, cardB, ?_, ?_, ?_, ?_⟩
    · exact fun x hx y hy adj => indA x hx y hy ((sameAdj (inA hx) (inA hy)).mp adj)
    · exact fun x hx y hy adj => indB x hx y hy ((sameAdj (inB hx) (inB hy)).mp adj)
    · intro x hx y hy
      rcases nestA x hx y hy with h | h
      · exact Or.inl fun z hz adj =>
          (sameAdj (inA hy) (inB hz)).mpr (h z hz ((sameAdj (inA hx) (inB hz)).mp adj))
      · exact Or.inr fun z hz adj =>
          (sameAdj (inA hx) (inB hz)).mpr (h z hz ((sameAdj (inA hy) (inB hz)).mp adj))
    · intro x hx y hy
      rcases nestB x hx y hy with h | h
      · exact Or.inl fun z hz adj =>
          (sameAdj (inB hy) (inA hz)).mpr (h z hz ((sameAdj (inB hx) (inA hz)).mp adj))
      · exact Or.inr fun z hz adj =>
          (sameAdj (inB hx) (inA hz)).mpr (h z hz ((sameAdj (inB hy) (inA hz)).mp adj))
  · right
    obtain ⟨parts, ne, disjoint, read, adj, deg⟩ := blowup
    refine ⟨parts, ne, disjoint, read, ?_, fun x hx =>
      (supportDegree_induce_of_closed closed hsub hx).trans (deg x hx)⟩
    intro i j x hx y hy
    exact (sameAdj ((read x).mpr ⟨i, hx⟩) ((read y).mpr ⟨j, hy⟩)).trans (adj i j x hx y hy)

end C5InducedMatchings.MultiGraph
