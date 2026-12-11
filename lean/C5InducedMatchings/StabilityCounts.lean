import C5InducedMatchings.Packing

/-! Counting vertices in and immediately outside the halos of unresolved edges. -/

open Finset
open scoped BigOperators

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

noncomputable def haloUnion (T : Finset (Sym2 V)) : Finset V :=
  T.biUnion G.halo

def endsUnion (_G : MultiGraph V) (T : Finset (Sym2 V)) : Finset V :=
  T.biUnion Sym2.toFinset

/-- The exterior vertices adjacent to the union of the halos. -/
noncomputable def haloBoundary (T : Finset (Sym2 V)) : Finset V :=
  (G.haloUnion T \ G.endsUnion T).biUnion (fun x => G.neighbors x \ G.haloUnion T)

variable {T : Finset (Sym2 V)}

@[simp] theorem mem_haloUnion {x : V} :
    x ∈ G.haloUnion T ↔ ∃ e ∈ T, x ∈ G.halo e := by
  simp only [haloUnion, mem_biUnion]

omit [Fintype V] in
@[simp] theorem mem_endsUnion {x : V} :
    x ∈ G.endsUnion T ↔ ∃ e ∈ T, x ∈ e := by
  simp only [endsUnion, mem_biUnion, Sym2.mem_toFinset]

@[simp] theorem mem_haloBoundary {y : V} :
    y ∈ G.haloBoundary T ↔
      ∃ x ∈ G.haloUnion T \ G.endsUnion T, G.Adj x y ∧ y ∉ G.haloUnion T := by
  simp only [haloBoundary, mem_biUnion, mem_sdiff, mem_neighbors]

theorem endsUnion_subset_haloUnion (hT : T ⊆ G.support) :
    G.endsUnion T ⊆ G.haloUnion T := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := G.mem_endsUnion.mp hx
  exact G.mem_haloUnion.mpr ⟨e, he, G.endpoint_mem_halo (hT he) hxe⟩

theorem exists_end_neighbor_of_mem_haloUnion {x : V} (hx : x ∈ G.haloUnion T) :
    ∃ z ∈ G.endsUnion T, G.Adj x z := by
  obtain ⟨e, he, hxe⟩ := G.mem_haloUnion.mp hx
  obtain ⟨z, hz, hzx⟩ := G.mem_halo.mp hxe
  exact ⟨z, G.mem_endsUnion.mpr ⟨e, he, hz⟩, G.adj_symm hzx⟩

theorem mem_haloUnion_of_end_neighbor {x y : V} (hx : x ∈ G.endsUnion T) (hxy : G.Adj x y) :
    y ∈ G.haloUnion T := by
  obtain ⟨e, he, hxe⟩ := G.mem_endsUnion.mp hx
  exact G.mem_haloUnion.mpr ⟨e, he, G.mem_halo.mpr ⟨x, hxe, hxy⟩⟩

theorem mem_haloBoundary_of_adj {x y : V} (hx : x ∈ G.haloUnion T)
    (hy : y ∉ G.haloUnion T) (hxy : G.Adj x y) : y ∈ G.haloBoundary T := by
  have hxu : x ∉ G.endsUnion T := fun h => hy (G.mem_haloUnion_of_end_neighbor h hxy)
  exact G.mem_haloBoundary.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxu⟩, hxy, hy⟩

theorem halo_card_le (e : Sym2 V) : (G.halo e).card ≤ 2 * G.maxSupportDegree := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [G.halo_mk]
    have h := card_union_le (s := G.neighbors u) (t := G.neighbors v)
    have hu := G.supportDegree_le_maxSupportDegree u
    have hv := G.supportDegree_le_maxSupportDegree v
    change (G.neighbors u).card ≤ _ at hu
    change (G.neighbors v).card ≤ _ at hv
    omega

theorem haloUnion_card_le (T : Finset (Sym2 V)) :
    (G.haloUnion T).card ≤ 2 * G.maxSupportDegree * T.card := by
  calc
    _ ≤ ∑ e ∈ T, (G.halo e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ T, 2 * G.maxSupportDegree := sum_le_sum (fun e _ => G.halo_card_le e)
    _ = _ := by simp [Nat.mul_comm]

private theorem card_toFinset_of_mem_support {e : Sym2 V} (he : e ∈ G.support) :
    e.toFinset.card = 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.toFinset_mk_eq]
    exact card_pair (Adj.ne G (G.mk_mem_support.mp he))

theorem halo_sdiff_ends_card_le {e : Sym2 V} (he : e ∈ G.support) :
    (G.halo e \ e.toFinset).card ≤ 2 * (G.maxSupportDegree - 1) := by
  have hsub : e.toFinset ⊆ G.halo e := by
    intro x hx
    exact G.endpoint_mem_halo he (Sym2.mem_toFinset.mp hx)
  rw [card_sdiff_of_subset hsub, card_toFinset_of_mem_support G he]
  have h := G.halo_card_le e
  omega

theorem haloUnion_sdiff_endsUnion_card_le (hT : T ⊆ G.support) :
    (G.haloUnion T \ G.endsUnion T).card ≤ 2 * (G.maxSupportDegree - 1) * T.card := by
  have hsub : G.haloUnion T \ G.endsUnion T ⊆ T.biUnion (fun e => G.halo e \ e.toFinset) := by
    intro x hx
    obtain ⟨hx, hxu⟩ := mem_sdiff.mp hx
    obtain ⟨e, he, hxe⟩ := G.mem_haloUnion.mp hx
    have hxend : x ∉ e.toFinset :=
      fun hz => hxu (G.mem_endsUnion.mpr ⟨e, he, Sym2.mem_toFinset.mp hz⟩)
    exact mem_biUnion.mpr ⟨e, he, mem_sdiff.mpr ⟨hxe, hxend⟩⟩
  calc
    _ ≤ (T.biUnion (fun e => G.halo e \ e.toFinset)).card := card_le_card hsub
    _ ≤ ∑ e ∈ T, (G.halo e \ e.toFinset).card := card_biUnion_le
    _ ≤ ∑ _e ∈ T, 2 * (G.maxSupportDegree - 1) :=
      sum_le_sum (fun e he => G.halo_sdiff_ends_card_le (hT he))
    _ = _ := by simp [Nat.mul_comm]

theorem neighbors_sdiff_haloUnion_card_le (hT : T ⊆ G.support) {x : V}
    (hx : x ∈ G.haloUnion T) : (G.neighbors x \ G.haloUnion T).card ≤ G.maxSupportDegree - 1 := by
  obtain ⟨z, hzu, hxz⟩ := G.exists_end_neighbor_of_mem_haloUnion hx
  have hz := G.endsUnion_subset_haloUnion hT hzu
  have hzn : z ∈ G.neighbors x := G.mem_neighbors.mpr hxz
  have hsub : G.neighbors x \ G.haloUnion T ⊆ (G.neighbors x).erase z := by
    intro y hy
    obtain ⟨hyn, hyk⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun heq => hyk (heq ▸ hz), hyn⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hzn] at hle
  have hd := G.supportDegree_le_maxSupportDegree x
  change (G.neighbors x).card ≤ _ at hd
  omega

theorem haloBoundary_card_le (hT : T ⊆ G.support) :
    (G.haloBoundary T).card ≤ 2 * (G.maxSupportDegree - 1)^2 * T.card := by
  calc
    _ ≤ ∑ x ∈ G.haloUnion T \ G.endsUnion T, (G.neighbors x \ G.haloUnion T).card :=
      card_biUnion_le
    _ ≤ ∑ _x ∈ G.haloUnion T \ G.endsUnion T, (G.maxSupportDegree - 1) :=
      sum_le_sum (fun _ hx => G.neighbors_sdiff_haloUnion_card_le hT (mem_sdiff.mp hx).1)
    _ = (G.haloUnion T \ G.endsUnion T).card * (G.maxSupportDegree - 1) := by simp
    _ ≤ (2 * (G.maxSupportDegree - 1) * T.card) * (G.maxSupportDegree - 1) :=
      Nat.mul_le_mul_right _ (G.haloUnion_sdiff_endsUnion_card_le hT)
    _ = _ := by simp only [pow_two]; ac_rfl

end C5InducedMatchings.MultiGraph
