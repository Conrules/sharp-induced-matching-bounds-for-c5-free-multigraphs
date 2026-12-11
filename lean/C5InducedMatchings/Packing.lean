import C5InducedMatchings.TightBlocks

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

/-- Each fixed matching edge has its regular chain block with private vertices. -/
def FixedBlocks (M F : Finset (Sym2 V)) : Prop :=
  F ⊆ M ∧ ∀ e ∈ F, ∃ B : ZeroBlock G G.maxDegree G.maxSupportDegree, B.edge = e ∧ B.PrivateTo M

theorem exists_fixedBlocks (hC5 : G.NoC5) :
    ∃ M F : Finset (Sym2 V), G.OptimalMatching M ∧ G.FixedBlocks M F ∧
      (M \ F).card ≤ 2 * G.deficit := by
  classical
  have finish (fuel : ℕ) :
      ∀ M F, G.OptimalMatching M → G.FixedBlocks M F → fuel = M.card - F.card →
        ∃ N T, G.OptimalMatching N ∧ G.FixedBlocks N T ∧ (N \ T).card ≤ 2 * G.deficit := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
        intro M F hM hF hfuel
        by_cases hNext : ∃ e ∈ M \ F, G.localDeficit M e = 0
        · obtain ⟨e, he, hZero⟩ := hNext
          obtain ⟨hem, hef⟩ := mem_sdiff.mp he
          obtain ⟨B,hVerts,hN,hB,hKeep⟩ := G.zeroBlock_replace hC5 hM hem hZero
          let N := M.erase e ∪ {B.edge}
          let T := insert B.edge F
          have hNotMem : B.edge ∉ F := by
            intro hf
            have hne : B.edge ≠ e := fun h => hef (h ▸ hf)
            have hRoot : B.root false ∈ B.edge := by simp [ZeroBlock.edge]
            have hRootW : B.root false ∈ G.privateVertices M e :=
              hVerts ▸ B.mem_vertices (B.root_mem false)
            exact G.privateVertices_avoid hRootW (hF.1 hf) hne hRoot (Or.inl rfl)
          have hOld : F ⊆ N := by
            intro f hf
            exact mem_union_left _ (mem_erase.mpr ⟨fun heq => hef (heq ▸ hf), hF.1 hf⟩)
          have hNew : G.FixedBlocks N T := by
            refine ⟨insert_subset_iff.mpr ⟨hB.1,hOld⟩, ?_⟩
            intro f hf
            rcases mem_insert.mp hf with rfl | hf
            · exact ⟨B,rfl,hB⟩
            · obtain ⟨C,hC,hCM⟩ := hF.2 f hf
              exact ⟨C,hC,hKeep C hCM (fun h => hef ((hC.symm.trans h) ▸ hf))⟩
          have hTcard : T.card = F.card + 1 := card_insert_of_notMem hNotMem
          have hNcard : N.card = M.card := hN.maximum.trans hM.maximum.symm
          have hs := card_le_card hNew.1
          exact ih (N.card - T.card) (by omega) N T hN hNew rfl
        · refine ⟨M,F,hM,hF,?_⟩
          have hDef : ∀ e ∈ M \ F, 1 ≤ G.localDeficit M e := by
            intro e he
            by_contra! h
            exact hNext ⟨e,he,by omega⟩
          calc
            (M \ F).card = ∑ _e ∈ M \ F, (1 : ℕ) := by simp
            _ ≤ ∑ e ∈ M \ F, G.localDeficit M e := Finset.sum_le_sum hDef
            _ ≤ ∑ e ∈ M, G.localDeficit M e :=
              Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
            _ ≤ 2 * G.deficit := G.sum_localDeficit_le hC5 hM
  obtain ⟨M,hM⟩ := G.exists_optimal_matching
  have hz : G.FixedBlocks M ∅ := by simp [FixedBlocks]
  exact finish _ M ∅ hM hz rfl

/-- The support neighbors of the two endpoints of an edge. -/
noncomputable def halo (e : Sym2 V) : Finset V := by
  classical
  exact univ.filter fun x => ∃ z ∈ e, G.Adj z x

@[simp] theorem mem_halo {e : Sym2 V} {x : V} :
    x ∈ G.halo e ↔ ∃ z ∈ e, G.Adj z x := by
  classical
  simp [halo]

@[simp] theorem halo_mk (u v : V) : G.halo s(u,v) = G.neighbors u ∪ G.neighbors v := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,hzx⟩ := G.mem_halo.mp hx
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact mem_union_left _ (G.mem_neighbors.mpr hzx)
    · exact mem_union_right _ (G.mem_neighbors.mpr hzx)
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · exact G.mem_halo.mpr ⟨u, by simp, G.mem_neighbors.mp hx⟩
    · exact G.mem_halo.mpr ⟨v, by simp, G.mem_neighbors.mp hx⟩

theorem endpoint_mem_halo {e : Sym2 V} (he : e ∈ G.support) {x : V} (hx : x ∈ e) :
    x ∈ G.halo e := by
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact G.mem_halo.mpr ⟨y, by simp, G.adj_symm (G.mk_mem_support.mp he)⟩

theorem conflict_iff_meets_halo {e f : Sym2 V} (he : e ∈ G.support) :
    G.Conflict e f ↔ ∃ x ∈ f, x ∈ G.halo e := by
  constructor
  · rintro ⟨z,hz,x,hx,rfl | hzx⟩
    · exact ⟨z,hx,G.endpoint_mem_halo he hz⟩
    · exact ⟨x,hx,G.mem_halo.mpr ⟨z,hz,hzx⟩⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,hz,hzx⟩ := G.mem_halo.mp h
    exact ⟨z,hz,x,hx,Or.inr hzx⟩

theorem halo_eq_block {D s : ℕ} (B : ZeroBlock G D s) : G.halo B.edge = B.vertices := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,hzx⟩ := G.mem_halo.mp hx
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact B.mem_vertices ((B.root_nb false x).mp hzx)
    · exact B.mem_vertices ((B.root_nb true x).mp hzx)
  · intro hx
    exact G.mem_halo.mpr (B.adj_root_of_mem_vertices hx)

end C5InducedMatchings.MultiGraph
