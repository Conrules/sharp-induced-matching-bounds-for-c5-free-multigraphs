import C5InducedMatchings.FixedRegions
import C5InducedMatchings.StabilityCounts

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

/-- Fixed blocks with a neighbor in the halo union of the unresolved edges. -/
noncomputable def touchedBlocks (M F : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact F.filter fun e => ∃ x ∈ G.halo e, ∃ y ∈ G.haloUnion (M \ F), G.Adj x y

@[simp] theorem mem_touchedBlocks {M F : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ G.touchedBlocks M F ↔
      e ∈ F ∧ ∃ x ∈ G.halo e, ∃ y ∈ G.haloUnion (M \ F), G.Adj x y := by
  classical
  exact mem_filter

theorem touchedBlocks_subset {M F : Finset (Sym2 V)} : G.touchedBlocks M F ⊆ F :=
  fun _ he => (G.mem_touchedBlocks.mp he).1

theorem touchedBlocks_card_le_boundary {M F : Finset (Sym2 V)}
    (hF : G.FixedBlocks M F) :
    (G.touchedBlocks M F).card ≤ (G.haloBoundary (M \ F)).card := by
  classical
  have pick (e : G.touchedBlocks M F) : ∃ x ∈ G.halo (e : Sym2 V), x ∈ G.haloBoundary (M \ F) := by
    obtain ⟨hf, x, hx, y, hy, adj⟩ := G.mem_touchedBlocks.mp e.property
    have hxF := G.mem_haloUnion.mpr ⟨(e : Sym2 V), hf, hx⟩
    have hxK : x ∉ G.haloUnion (M \ F) :=
      fun h => Finset.disjoint_left.mp (G.fixed_unfixed_halos_disjoint hF) hxF h
    exact ⟨x, hx, G.mem_haloBoundary_of_adj hy hxK (G.adj_symm adj)⟩
  choose point inHalo inBoundary using pick
  let f (e : G.touchedBlocks M F) : G.haloBoundary (M \ F) := ⟨point e, inBoundary e⟩
  have inj : Function.Injective f := by
    intro e e' eq
    apply Subtype.ext
    by_contra ne
    have he := G.touchedBlocks_subset e.property
    have he' := G.touchedBlocks_subset e'.property
    have hsame : point e = point e' := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp (G.fixed_halo_disjoint hF he he' ne)
      (inHalo e) (hsame.symm ▸ inHalo e')
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem touchedBlocks_card_le {M F : Finset (Sym2 V)} (hInd : G.IsInducedMatching M)
    (hF : G.FixedBlocks M F) :
    (G.touchedBlocks M F).card ≤ 2 * (G.maxSupportDegree - 1)^2 * (M \ F).card :=
  (G.touchedBlocks_card_le_boundary hF).trans
    (G.haloBoundary_card_le (fun _ he => hInd.1 (mem_sdiff.mp he).1))

theorem touched_haloUnion_card_le {M F : Finset (Sym2 V)} (hInd : G.IsInducedMatching M)
    (hF : G.FixedBlocks M F) :
    (G.haloUnion (G.touchedBlocks M F)).card ≤
      (2 * G.maxSupportDegree) * (2 * (G.maxSupportDegree - 1)^2 * (M \ F).card) :=
  (G.haloUnion_card_le _).trans
    (Nat.mul_le_mul_left _ (G.touchedBlocks_card_le hInd hF))

theorem exists_adj_of_mem_touched_haloUnion {M F : Finset (Sym2 V)} {x : V}
    (hx : x ∈ G.haloUnion (G.touchedBlocks M F)) :
    ∃ y, G.Adj x y := by
  obtain ⟨y, _, adj⟩ := G.exists_end_neighbor_of_mem_haloUnion hx
  exact ⟨y, adj⟩

end C5InducedMatchings.MultiGraph
