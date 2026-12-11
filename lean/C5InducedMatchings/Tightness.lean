import C5InducedMatchings.Structural
import C5InducedMatchings.Selection

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

theorem tight_cover_no_common_neighbor
    {W : Finset V} {u v : V} (huv : G.Adj u v) (hCover : G.CoversPrivate W u v)
    {P : Finset (Sym2 V)} (hP : P ⊆ G.support)
    (hEnds : ∀ e ∈ P, ∀ x ∈ e, x ∈ W)
    (hEq : G.conflictCount s(u,v) + G.mass P = G.neighborDegreeSum u + G.neighborDegreeSum v) :
    ∀ t, G.Adj u t → ¬ G.Adj v t := by
  intro t hut hvt
  have hlt := G.conflictCount_add_mass_lt_of_charge_lt huv hCover hP hEnds
    (G.localCharge_lt_of_common huv hut hvt P)
  omega

theorem tight_cover_neighbors_subset
    {W : Finset V} {u v : V} (huv : G.Adj u v) (hCover : G.CoversPrivate W u v)
    {P : Finset (Sym2 V)} (hP : P ⊆ G.support)
    (hEnds : ∀ e ∈ P, ∀ x ∈ e, x ∈ W)
    (hEq : G.conflictCount s(u,v) + G.mass P = G.neighborDegreeSum u + G.neighborDegreeSum v) :
    G.neighbors u ⊆ W ∧ G.neighbors v ⊆ W := by
  have one {a b : V} (hab : G.Adj a b) (hcover : G.CoversPrivate W a b)
      (heq : G.conflictCount s(a,b) + G.mass P =
        G.neighborDegreeSum a + G.neighborDegreeSum b) :
      G.neighbors a ⊆ W := by
    intro t ht
    by_contra hn
    have hm : s(a,t) ∉ P := fun h => hn (hEnds s(a,t) h t (by simp))
    have hlt := G.conflictCount_add_mass_lt_of_charge_lt hab hcover hP hEnds
      (G.localCharge_lt_of_external hab (G.mem_neighbors.mp ht) hm)
    omega
  have hswap : G.CoversPrivate W v u := by
    intro x y hx hy hxy hvx hux
    exact (hCover hx hy hxy hux hvx).symm
  refine ⟨one huv hCover hEq, one (G.adj_symm huv) hswap ?_⟩
  rw [Sym2.eq_swap, Nat.add_comm (G.neighborDegreeSum v)]
  exact hEq

theorem maxDegree_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < G.maxDegree := by
  have hw : 0 < G.weight s(u,v) := h
  have hd : G.weight s(u,v) ≤ G.degree u := by
    exact Finset.single_le_sum (s := (univ : Finset V)) (f := fun z => G.weight s(u,z))
      (fun z _ => Nat.zero_le _) (mem_univ v)
  exact hw.trans_le (hd.trans (G.degree_le_maxDegree u))

theorem saturated_neighbor_set {v : V} (hD : 0 < G.maxDegree)
    (h : G.neighborDegreeSum v = G.maxDegree * G.maxSupportDegree) :
    (G.neighbors v).card = G.maxSupportDegree ∧
      ∀ x ∈ G.neighbors v, G.degree x = G.maxDegree := by
  have hsum : G.neighborDegreeSum v ≤ (G.neighbors v).card * G.maxDegree := by
    calc
      _ ≤ ∑ _ ∈ G.neighbors v, G.maxDegree :=
        sum_le_sum (fun x _ => G.degree_le_maxDegree x)
      _ = _ := by simp
  have hcard : (G.neighbors v).card ≤ G.maxSupportDegree :=
    G.supportDegree_le_maxSupportDegree v
  have hcardEq : (G.neighbors v).card = G.maxSupportDegree := by
    by_contra ne
    have hlt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hcard ne) hD
    rw [h, Nat.mul_comm G.maxDegree G.maxSupportDegree] at hsum
    omega
  refine ⟨hcardEq, fun x hx => le_antisymm (G.degree_le_maxDegree x) ?_⟩
  by_contra! hd
  have hlt := Finset.sum_lt_sum (s := G.neighbors v) (g := fun _ => G.maxDegree)
    (fun z _ => G.degree_le_maxDegree z) ⟨x,hx,hd⟩
  change G.neighborDegreeSum v < ∑ _ ∈ G.neighbors v, G.maxDegree at hlt
  rw [h, sum_const, nsmul_eq_mul, hcardEq, Nat.mul_comm G.maxDegree G.maxSupportDegree] at hlt
  exact (lt_irrefl _ hlt)

theorem nested_of_noInducedPairOn {W A B : Finset V}
    (hPair : G.NoInducedPairOn W) (hA : A ⊆ W) (hB : B ⊆ W)
    (hAB : Disjoint A B)
    (hiA : ∀ ⦃x y⦄, x ∈ A → y ∈ A → ¬ G.Adj x y)
    (hiB : ∀ ⦃x y⦄, x ∈ B → y ∈ B → ¬ G.Adj x y)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (∀ z ∈ B, G.Adj x z → G.Adj y z) ∨
    (∀ z ∈ B, G.Adj y z → G.Adj x z) := by
  by_contra! hn
  obtain ⟨⟨a,ha,hxa,hya⟩,⟨b,hb,hyb,hxb⟩⟩ := hn
  have hdis := Finset.disjoint_left.mp hAB
  have hxy : x ≠ y := fun h => hya (h ▸ hxa)
  have hba : b ≠ a := fun h => hya (h ▸ hyb)
  have hxb' : x ≠ b := fun h => hdis (h ▸ hx) hb
  have hay' : a ≠ y := fun h => hdis (h ▸ hy) ha
  have hc := G.conflict_mk_mk_iff.mp (hPair (hA hx) (hB ha) (hA hy) (hB hb) hxa hyb)
  have hax := hiA hx hy
  have hab := hiB ha hb
  have hab' := Ne.symm hba
  have hay : ¬ G.Adj a y := fun h => hya (G.adj_symm h)
  tauto

end C5InducedMatchings.MultiGraph
