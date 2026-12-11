import C5InducedMatchings.FixedComponents
import C5InducedMatchings.TouchedBlocks
import C5InducedMatchings.InduceComponents
import C5InducedMatchings.EqualityConverse
import Mathlib.Tactic.Ring

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

theorem stability : G.StabilityStatement := by
  classical
  intro hC5
  obtain ⟨M,F,hM,hF,hR⟩ := G.exists_fixedBlocks hC5
  let R := M \ F
  let K := G.haloUnion R
  let H := G.haloUnion F
  let T := G.touchedBlocks M F
  let s := G.maxSupportDegree
  let d := (s - 1)^2
  let O := (univ : Finset V).filter fun x => x ∉ H ∧ ∃ y, G.Adj x y
  let deleted := O ∪ G.haloUnion T
  have hRs : R ⊆ G.support := fun _ h => hM.induced.1 (mem_sdiff.mp h).1
  have hOutside : O ⊆ K ∪ G.haloBoundary R := by
    intro x hx
    obtain ⟨hn, y, adj⟩ := (mem_filter.mp hx).2
    rcases G.nonisolated_outside_fixed_halos hC5 hM hF hn adj with h | ⟨hnK,hy⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (G.mem_haloBoundary_of_adj hy hnK (G.adj_symm adj))
  have hOutCard : O.card ≤ 2 * s * R.card + 2 * d * R.card :=
    (card_le_card hOutside).trans ((card_union_le _ _).trans
      (Nat.add_le_add (G.haloUnion_card_le R) (G.haloBoundary_card_le hRs)))
  have hTouchCard : (G.haloUnion T).card ≤ (2 * s) * (2 * d * R.card) :=
    G.touched_haloUnion_card_le hM.induced hF
  refine ⟨deleted, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp hx).2.2
    · exact G.exists_adj_of_mem_touched_haloUnion hx
  · have hBd : deleted.card ≤ (2*s + 2*d + 4*s*d) * R.card := by
      calc
        _ ≤ O.card + (G.haloUnion T).card := card_union_le _ _
        _ ≤ (2*s*R.card + 2*d*R.card) + (2*s)*(2*d*R.card) :=
          Nat.add_le_add hOutCard hTouchCard
        _ = _ := by ring
    calc
      _ ≤ _ := hBd
      _ ≤ (2*s + 2*d + 4*s*d) * (2 * G.deficit) :=
        Nat.mul_le_mul_left _ hR
      _ = _ := by change _ = (4*s + 4*(2*s+1)*d)*G.deficit; ring
  · intro x hnon
    obtain ⟨y,hxy⟩ := hnon
    obtain ⟨hxKeep,_,hadj⟩ := G.induce_adj.mp hxy
    have hxND := (mem_sdiff.mp hxKeep).2
    have hxH : x ∈ H := by
      by_contra h
      exact hxND (mem_union_left _ (mem_filter.mpr ⟨mem_univ x,h,y,hadj⟩))
    obtain ⟨e,he,hxe⟩ := G.mem_haloUnion.mp hxH
    obtain ⟨B,rfl,hB⟩ := hF.2 e he
    have hxB : x ∈ B.vertices := G.halo_eq_block B ▸ hxe
    have hUntouched : ∀ a ∈ B.vertices, ∀ b ∈ K, ¬ G.Adj a b := by
      intro a ha b hb adj
      have heT : B.edge ∈ T := G.mem_touchedBlocks.mpr
        ⟨he,a,(G.halo_eq_block B).symm ▸ ha,b,hb,adj⟩
      exact hxND (mem_union_right _ (G.mem_haloUnion.mpr ⟨B.edge,heT,hxe⟩))
    obtain ⟨W,L,hBW,hW,hCover,_,_⟩ := G.exists_untouched_component hC5 hM hF he hB hUntouched
    have hWH : W ⊆ H := by
      intro z hz
      obtain ⟨f,hf,hzf,_⟩ := hCover z hz
      exact G.mem_haloUnion.mpr ⟨f,hf,hzf⟩
    have hWKeep : W ⊆ univ \ deleted := by
      intro z hz
      refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
      intro hdel
      rcases mem_union.mp hdel with hO | hT
      · exact (mem_filter.mp hO).2.1 (hWH hz)
      · obtain ⟨f,hf,hzf⟩ := G.mem_haloUnion.mp hT
        obtain ⟨g,hg,hzg,hgW⟩ := hCover z hz
        have hfg : f = g := by
          by_contra hfne
          exact Finset.disjoint_left.mp
            (G.fixed_halo_disjoint hF (G.touchedBlocks_subset hf) hg hfne) hzf hzg
        subst f
        obtain ⟨_,a,ha,b,hb,adj⟩ := G.mem_touchedBlocks.mp hf
        have hbW := G.isComponentOn_closed hW.1 (hgW ha) adj
        exact Finset.disjoint_left.mp (G.fixed_unfixed_halos_disjoint hF) (hWH hbW) hb
    exact ⟨W, hBW hxB, G.equalityComponent_induce_of_subset hW hWKeep⟩

theorem induce_univ : G.induce univ = G := by
  classical
  cases G
  simp [MultiGraph.induce]

theorem equality : G.EqualityStatement := by
  classical
  intro hC5
  constructor
  · intro hEq
    have hzero : G.deficit = 0 := by simp [deficit,hEq]
    obtain ⟨D,_,hD,hShape⟩ := G.stability hC5
    rw [hzero, Nat.mul_zero] at hD
    have hEmpty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    rw [hEmpty, sdiff_empty, G.induce_univ] at hShape
    exact hShape
  · exact G.equality_of_components

theorem connected_gap : G.ConnectedGapStatement := by
  classical
  intro hC5 hConn hk
  obtain ⟨M,F,hM,hF,hR⟩ := G.exists_fixedBlocks hC5
  let s := G.maxSupportDegree
  let d := (s - 1)^2
  have hAll : F ⊆ G.touchedBlocks M F := by
    intro e he
    by_contra hn
    obtain ⟨B,rfl,hB⟩ := hF.2 e he
    have hu : ∀ x ∈ B.vertices, ∀ y ∈ G.haloUnion (M \ F), ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact hn (G.mem_touchedBlocks.mpr ⟨he,x,(G.halo_eq_block B).symm ▸ hx,y,hy,hxy⟩)
    obtain ⟨W,L,_,hW,_,hL,hOnly⟩ := G.exists_untouched_component hC5 hM hF he hB hu
    have hAllW := G.isComponentOn_eq_univ hW.1 hConn
    have hSub : M ⊆ L := by
      intro f hf
      induction f using Sym2.inductionOn with
      | _ a b => exact hOnly _ hf a (by simp) (hAllW.symm ▸ mem_univ _)
    have h := (card_le_card hSub).trans hL
    rw [hM.maximum] at h
    omega
  have hTouch := G.touchedBlocks_card_le hM.induced hF
  have hFbound : F.card ≤ 2*d*(M \ F).card := (card_le_card hAll).trans hTouch
  have hcard : M.card = F.card + (M \ F).card := by
    rw [card_sdiff_of_subset hF.1]
    have hle := card_le_card hF.1
    omega
  calc
    G.inducedMatchingNumber = M.card := hM.maximum.symm
    _ = F.card + (M \ F).card := hcard
    _ ≤ (2*d)*(M \ F).card + (M \ F).card := Nat.add_le_add_right hFbound _
    _ = (2*d+1)*(M \ F).card := by ring
    _ ≤ (2*d+1)*(2*G.deficit) := Nat.mul_le_mul_left _ hR
    _ = _ := by change _ = (2+4*d)*G.deficit; ring

end C5InducedMatchings.MultiGraph
