import C5InducedMatchings.Packing

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

noncomputable def internalEdges (W : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.support.filter fun e => ∀ x ∈ e, x ∈ W

@[simp] theorem mem_internalEdges {W : Finset V} {e : Sym2 V} :
    e ∈ G.internalEdges W ↔ e ∈ G.support ∧ ∀ x ∈ e, x ∈ W := by
  classical
  exact mem_filter

theorem sum_degreeOn_eq_score (W : Finset V) :
    (∑ x ∈ W, G.degree x) = ∑ e : Sym2 V, G.weight e * endpointScore W e := by
  classical
  simp_rw [G.degree_eq_incidence_sum, endpointScore, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ e <;> simp [hx]

theorem block_incidence_count (B : ZeroBlock G G.maxDegree G.maxSupportDegree) :
    G.conflictCount B.edge + G.mass (G.internalEdges B.vertices) =
      2 * (G.maxDegree * G.maxSupportDegree) := by
  classical
  have hEdge : B.edge ∈ G.support := G.mk_mem_support.mpr (B.root_adj false)
  have hCount : (∑ x ∈ B.vertices, G.degree x) =
      2 * (G.maxDegree * G.maxSupportDegree) := by
    calc
      _ = ∑ _x ∈ B.vertices, G.maxDegree := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨b,hb⟩ := B.exists_side hx
        exact B.regular b x hb
      _ = _ := by
        simp [ZeroBlock.vertices, card_union_of_disjoint B.disjoint, B.side_card, Nat.add_mul,
          two_mul, Nat.mul_comm G.maxDegree G.maxSupportDegree]
  rw [← hCount, G.sum_degreeOn_eq_score, ← G.sum_localCharge]
  apply sum_congr rfl
  intro e _
  by_cases hs : e ∈ G.support
  · induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := G.mk_mem_support.mp hs
      have hc : s(x,y) ∈ G.conflictSet B.edge ↔ x ∈ B.vertices ∨ y ∈ B.vertices := by
        rw [G.mem_conflictSet, G.conflict_iff_meets_halo hEdge, G.halo_eq_block B]
        simp only [hs, true_and, Sym2.mem_iff]
        constructor
        · rintro ⟨z,rfl | rfl,hz⟩
          · exact Or.inl hz
          · exact Or.inr hz
        · rintro (hx | hy)
          · exact ⟨x, Or.inl rfl, hx⟩
          · exact ⟨y, Or.inr rfl, hy⟩
      have hi : s(x,y) ∈ G.internalEdges B.vertices ↔ x ∈ B.vertices ∧ y ∈ B.vertices := by
        simp [Sym2.mem_iff, hs]
      simp only [localCharge, hc, hi, endpointScore_mk _ (hxy.ne G)]
      by_cases hx : x ∈ B.vertices <;> by_cases hy : y ∈ B.vertices <;>
        simp [hx, hy, Nat.mul_two]
  · have hz : G.weight e = 0 := by
      have h := G.mem_support.not.mp hs
      omega
    simp [localCharge,hz]

theorem block_internal_subset_private {B : ZeroBlock G G.maxDegree G.maxSupportDegree}
    {M : Finset (Sym2 V)} (hM : G.IsInducedMatching M) (hB : B.PrivateTo M) :
    G.internalEdges B.vertices ⊆ G.privateSet M B.edge := by
  intro f hf
  obtain ⟨hs,hx⟩ := G.mem_internalEdges.mp hf
  refine G.mem_privateSet.mpr ⟨hs,?_,?_⟩
  · have hm := G.conflict_iff_meets_halo (f := f) (hM.1 hB.1)
    rw [G.halo_eq_block B] at hm
    have hx' : ∃ u, u ∈ f := by
      induction f using Sym2.inductionOn with
      | _ u v => exact ⟨u,by simp⟩
    obtain ⟨u,hu⟩ := hx'
    exact hm.mpr ⟨u,hu,hx u hu⟩
  · intro e he hne
    rintro ⟨u,hu,x,hxf,h⟩
    obtain ⟨hne',hna⟩ := hB.2 x (hx x hxf) e he hne u hu
    exact h.elim (fun h => hne' h.symm) (fun h => hna (G.adj_symm h))

theorem block_private_eq_internal (hC5 : G.NoC5)
    {B : ZeroBlock G G.maxDegree G.maxSupportDegree}
    {M : Finset (Sym2 V)} (hM : G.OptimalMatching M) (hB : B.PrivateTo M) :
    G.privateSet M B.edge = G.internalEdges B.vertices := by
  classical
  have hSub := G.block_internal_subset_private hM.induced hB
  have hBound := G.conflict_private_le_two_max hC5 (hM.toLocal G) hB.1
  have hEq := G.block_incidence_count B
  have hle : G.mass (G.privateSet M B.edge) ≤ G.mass (G.internalEdges B.vertices) := by omega
  apply subset_antisymm ?_ hSub
  intro e he
  by_contra hn
  have hPos : 0 < G.weight e := G.mem_support.mp (G.mem_privateSet.mp he).1
  have hBig : insert e (G.internalEdges B.vertices) ⊆ G.privateSet M B.edge :=
    insert_subset_iff.mpr ⟨he,hSub⟩
  have hMass := Finset.sum_le_sum_of_subset_of_nonneg hBig (f := G.weight)
      (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hn] at hMass
  unfold mass at hle
  omega

end C5InducedMatchings.MultiGraph
