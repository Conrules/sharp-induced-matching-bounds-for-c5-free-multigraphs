import C5InducedMatchings.Main
import C5InducedMatchings.DegreeSum
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

namespace Converse

theorem component_closed {W : Finset V} (hW : G.IsComponentOn W)
    {x y : V} (hx : x ∈ W) (hxy : G.Adj x y) : y ∈ W := by
  obtain ⟨r,_,h⟩ := hW
  exact (h y).mpr (((h x).mp hx).trans (SimpleGraph.Adj.reachable hxy))

theorem components_disjoint_of_ne {W U : Finset V} (hW : G.IsComponentOn W)
    (hU : G.IsComponentOn U) (hne : W ≠ U) : Disjoint W U := by
  apply Finset.disjoint_left.mpr
  intro x hxW hxU
  apply hne
  obtain ⟨r,_,hr⟩ := hW
  obtain ⟨t,_,ht⟩ := hU
  have hrt := ((hr x).mp hxW).trans ((ht x).mp hxU).symm
  ext z
  exact ⟨fun hz => (ht z).mpr (hrt.symm.trans ((hr z).mp hz)),
    fun hz => (hr z).mpr (hrt.trans ((ht z).mp hz))⟩

theorem induce_support_iff {W : Finset V} {e : Sym2 V} :
    e ∈ (G.induce W).support ↔ e ∈ G.support ∧ ∀ x ∈ e, x ∈ W := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mk_mem_support, induce_adj, Sym2.mem_iff]
    constructor
    · intro h
      exact ⟨h.2.2, fun u hu => hu.elim (fun hxe => hxe.symm ▸ h.1) (fun hye => hye.symm ▸ h.2.1)⟩
    · intro h
      exact ⟨h.2 x (Or.inl rfl), h.2 y (Or.inr rfl), h.1⟩

theorem induce_weight_eq_of_mem_support {W : Finset V} {e : Sym2 V}
    (he : e ∈ (G.induce W).support) : (G.induce W).weight e = G.weight e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := (G.induce_adj.mp ((G.induce W).mk_mem_support.mp he))
    exact G.induce_weight h.1 h.2.1

theorem induce_conflict_iff {W : Finset V} {e f : Sym2 V}
    (he : ∀ x ∈ e, x ∈ W) (hf : ∀ y ∈ f, y ∈ W) :
    (G.induce W).Conflict e f ↔ G.Conflict e f := by
  constructor
  · rintro ⟨x,hx,y,hy,h | h⟩
    · exact ⟨x,hx,y,hy,Or.inl h⟩
    · exact ⟨x,hx,y,hy,Or.inr (G.induce_adj.mp h).2.2⟩
  · rintro ⟨x,hx,y,hy,h | h⟩
    · exact ⟨x,hx,y,hy,Or.inl h⟩
    · exact ⟨x,hx,y,hy,Or.inr (G.induce_adj.mpr ⟨he x hx,hf y hy,h⟩)⟩

theorem edge_has_vertex (e : Sym2 V) : ∃ x : V, x ∈ e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨x,by simp⟩

theorem exists_adj_of_degree_pos {x : V} (h : 0 < G.degree x) : ∃ y, G.Adj x y := by
  by_contra! hNo
  have hzero : G.degree x = 0 := by
    unfold degree
    apply Finset.sum_eq_zero
    intro y _
    exact Nat.eq_zero_of_not_pos (hNo y)
  omega

theorem induce_degree_eq {W : Finset V} (hW : G.IsComponentOn W) {x : V} (hx : x ∈ W) :
    (G.induce W).degree x = G.degree x := by
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : y ∈ W
  · exact G.induce_weight hx hy
  · have h₁ : ¬ (G.induce W).Adj x y := fun h => hy ((G.induce_adj.mp h).2.1)
    have h₂ : ¬ G.Adj x y := fun h => hy (component_closed G hW hx h)
    exact (Nat.eq_zero_of_not_pos h₁).trans (Nat.eq_zero_of_not_pos h₂).symm

theorem induce_degree_eq_zero {W : Finset V} {x : V} (hx : x ∉ W) :
    (G.induce W).degree x = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  apply Nat.eq_zero_of_not_pos
  intro h
  exact hx (G.induce_adj.mp h).1

theorem two_mul_induced_edgeCount {W : Finset V} (hW : G.IsComponentOn W)
    {D : ℕ} (hReg : ∀ x ∈ W, G.degree x = D) :
    2 * (G.induce W).edgeCount = W.card * D := by
  classical
  rw [← (G.induce W).sum_degree_eq_two_mul_edgeCount]
  trans ∑ x : V, if x ∈ W then G.degree x else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ W
    · rw [if_pos hx]
      exact induce_degree_eq G hW hx
    · rw [if_neg hx]
      exact induce_degree_eq_zero G hx
  · rw [← sum_filter]
    have hEq : (univ : Finset V).filter (· ∈ W) = W := by ext; simp
    rw [hEq]
    trans ∑ _x ∈ W, D
    · exact sum_congr rfl hReg
    · simp

private theorem chain_orient_edge {W A B : Finset V} (hUnion : A ∪ B = W)
    (hAi : G.IsIndependentOn A) (hBi : G.IsIndependentOn B)
    {e : Sym2 V} (he : e ∈ (G.induce W).support) :
    ∃ a ∈ A, ∃ b ∈ B, e = s(a,b) ∧ G.Adj a b := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := G.induce_adj.mp ((G.induce W).mk_mem_support.mp he)
    have hx := mem_union.mp (hUnion.symm ▸ h.1)
    have hy := mem_union.mp (hUnion.symm ▸ h.2.1)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hAi x hx y hy h.2.2).elim
    · exact ⟨x,hx,y,hy,rfl,h.2.2⟩
    · exact ⟨y,hy,x,hx,Sym2.eq_swap,G.adj_symm h.2.2⟩
    · exact (hBi x hx y hy h.2.2).elim

theorem chain_card_and_matching {W : Finset V} (hW : G.IsComponentOn W)
    {D s : ℕ} (hD : 0 < D) (hReg : ∀ x ∈ W, G.degree x = D) (hShape : G.BalancedChainOn s W) :
    W.card = 2 * s ∧ (G.induce W).inducedMatchingNumber = 1 := by
  classical
  obtain ⟨A,B,hDis,hUnion,hAc,hBc,hAi,hBi,hAN,_⟩ := hShape
  have hWcard : W.card = 2 * s := by
    rw [← hUnion, card_union_of_disjoint hDis, hAc, hBc, two_mul]
  refine ⟨hWcard,le_antisymm ?_ ?_⟩
  · obtain ⟨M,hM⟩ := (G.induce W).exists_optimal_matching
    rw [← hM.maximum]
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra hne
    have hes := hM.induced.1 he
    have hfs := hM.induced.1 hf
    have noConf := hM.induced.2 he hf hne
    apply noConf
    obtain ⟨a,ha,b,hb,rfl,hab⟩ := chain_orient_edge G hUnion hAi hBi hes
    obtain ⟨a',ha',b',hb',rfl,hab'⟩ := chain_orient_edge G hUnion hAi hBi hfs
    have memA {x : V} (hx : x ∈ A) : x ∈ W := hUnion ▸ mem_union_left B hx
    have memB {x : V} (hx : x ∈ B) : x ∈ W := hUnion ▸ mem_union_right A hx
    rcases hAN a ha a' ha' with h | h
    · exact ⟨b,by simp,a',by simp,Or.inr (G.induce_adj.mpr
        ⟨memB hb,memA ha',G.adj_symm (h b hb hab)⟩)⟩
    · exact ⟨a,by simp,b',by simp,Or.inr (G.induce_adj.mpr
        ⟨memA ha,memB hb',h b' hb' hab'⟩)⟩
  · have hCopy := hW
    obtain ⟨r,hr,_⟩ := hCopy
    obtain ⟨y,hry⟩ := exists_adj_of_degree_pos G ((hReg r hr).symm ▸ hD)
    have hy := component_closed G hW hr hry
    have hsupport := (G.induce W).mk_mem_support.mpr (G.induce_adj.mpr ⟨hr,hy,hry⟩)
    simpa using (G.induce W).card_le_inducedMatchingNumber ((G.induce W).induced_singleton hsupport)

private def CycleAdjacent (i j : Fin 8) : Prop := i + 1 = j ∨ j + 1 = i

private instance (i j : Fin 8) : Decidable (CycleAdjacent i j) :=
  inferInstanceAs (Decidable (i + 1 = j ∨ j + 1 = i))

private def PositionConflict (i j : Fin 8) : Prop :=
  CycleAdjacent i j ∨ CycleAdjacent i (j+1) ∨ CycleAdjacent (i+1) j ∨ CycleAdjacent (i+1) (j+1)

private instance (i j : Fin 8) : Decidable (PositionConflict i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem three_positions (i j k : Fin 8) :
    PositionConflict i j ∨ PositionConflict i k ∨ PositionConflict j k := by
  exact (by decide : ∀ i j k : Fin 8,
    PositionConflict i j ∨ PositionConflict i k ∨ PositionConflict j k) i j k

theorem c8_card_and_matching {W : Finset V} (hW : G.IsComponentOn W)
    {s : ℕ} (hS : G.C8BlowupOn s W) :
    W.card = 4 * s ∧ (G.induce W).inducedMatchingNumber = 2 := by
  classical
  obtain ⟨P,hNon,hDis,hCov,hAdj,hReg⟩ := hS
  have hPart {i : Fin 8} {x : V} (hx : x ∈ P i) : x ∈ W := (hCov x).mpr ⟨i,hx⟩
  have hplus : ∀ i : Fin 8, i+1+1 = i+2 := by decide
  have hcancel : ∀ i j : Fin 8, i+1 = j+1 → i = j := by decide
  have hCards (i : Fin 8) : (P i).card + (P (i+2)).card = s := by
    obtain ⟨x,hx⟩ := hNon (i+1)
    have hEq : G.neighbors x = P i ∪ P (i+2) := by
      ext y
      rw [G.mem_neighbors,mem_union]
      constructor
      · intro h
        obtain ⟨j,hj⟩ := (hCov y).mp (component_closed G hW (hPart hx) h)
        rcases (hAdj (i+1) j x hx y hj).mp h with h | h
        · have he : i+2 = j := (hplus i).symm.trans h
          exact Or.inr (he.symm ▸ hj)
        · exact Or.inl ((hcancel j i h) ▸ hj)
      · rintro (hy | hy)
        · exact (hAdj (i+1) i x hx y hy).mpr (Or.inr rfl)
        · exact (hAdj (i+1) (i+2) x hx y hy).mpr (Or.inl (hplus i))
    have hne : i ≠ i+2 := by
      have hh : ∀ i : Fin 8, i ≠ i+2 := by decide
      exact hh i
    have h := hReg x (hPart hx)
    rwa [supportDegree,hEq,card_union_of_disjoint (hDis i (i+2) hne)] at h
  have hWcard : W.card = 4 * s := by
    have he : W = (univ : Finset (Fin 8)).biUnion P := by
      ext x
      simp [hCov]
    have hdis : ((univ : Finset (Fin 8)) : Set (Fin 8)).PairwiseDisjoint P :=
      fun i _ j _ hne => hDis i j hne
    rw [he, card_biUnion hdis]
    have h0 : (P 0).card + (P 2).card = s := hCards 0
    have h1 : (P 1).card + (P 3).card = s := hCards 1
    have h4 : (P 4).card + (P 6).card = s := hCards 4
    have h5 : (P 5).card + (P 7).card = s := hCards 5
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (P 0).card + ((P 1).card + ((P 2).card + ((P 3).card +
      ((P 4).card + ((P 5).card + ((P 6).card + (P 7).card)))))) = 4*s
    omega
  have hOrient {e : Sym2 V} (he : e ∈ (G.induce W).support) :
      ∃ (i : Fin 8) (x : V), x ∈ P i ∧ ∃ y, y ∈ P (i+1) ∧ e = s(x,y) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h := G.induce_adj.mp ((G.induce W).mk_mem_support.mp he)
      obtain ⟨i,hi⟩ := (hCov x).mp h.1
      obtain ⟨j,hj⟩ := (hCov y).mp h.2.1
      rcases (hAdj i j x hi y hj).mp h.2.2 with hij | hji
      · exact ⟨i,x,hi,y,hij.symm ▸ hj,rfl⟩
      · exact ⟨j,y,hj,x,hji.symm ▸ hi,Sym2.eq_swap⟩
  have hImpl {i j : Fin 8} {x y z t : V} (hx : x ∈ P i) (hy : y ∈ P (i+1))
      (hz : z ∈ P j) (ht : t ∈ P (j+1)) (h : PositionConflict i j) :
      (G.induce W).Conflict s(x,y) s(z,t) := by
    have hA {i j : Fin 8} {a b : V} (ha : a ∈ P i) (hb : b ∈ P j) (hc : CycleAdjacent i j) :
        (G.induce W).Adj a b := G.induce_adj.mpr ⟨hPart ha,hPart hb,(hAdj i j a ha b hb).mpr hc⟩
    rcases h with h | h | h | h
    · exact ⟨x,by simp,z,by simp,Or.inr (hA hx hz h)⟩
    · exact ⟨x,by simp,t,by simp,Or.inr (hA hx ht h)⟩
    · exact ⟨y,by simp,z,by simp,Or.inr (hA hy hz h)⟩
    · exact ⟨y,by simp,t,by simp,Or.inr (hA hy ht h)⟩
  refine ⟨hWcard,le_antisymm ?_ ?_⟩
  · obtain ⟨M,hM⟩ := (G.induce W).exists_optimal_matching
    rw [← hM.maximum]
    by_contra! hMcard
    obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have hRem : 1 < (M.erase e).card := by
      rw [card_erase_of_mem he]
      omega
    obtain ⟨f,hf,g,hg,hfg⟩ := one_lt_card.mp hRem
    obtain ⟨i,x,hx,y,hy,rfl⟩ := hOrient (hM.induced.1 he)
    obtain ⟨j,z,hz,t,ht,rfl⟩ := hOrient (hM.induced.1 (mem_of_mem_erase hf))
    obtain ⟨k,u,hu,v,hv,rfl⟩ := hOrient (hM.induced.1 (mem_of_mem_erase hg))
    rcases three_positions i j k with h | h | h
    · exact hM.induced.2 he (mem_of_mem_erase hf) (ne_of_mem_erase hf).symm (hImpl hx hy hz ht h)
    · exact hM.induced.2 he (mem_of_mem_erase hg) (ne_of_mem_erase hg).symm (hImpl hx hy hu hv h)
    · exact hM.induced.2 (mem_of_mem_erase hf) (mem_of_mem_erase hg) hfg (hImpl hz ht hu hv h)
  · obtain ⟨x,hx⟩ := hNon 0
    obtain ⟨y,hy⟩ := hNon 1
    obtain ⟨z,hz⟩ := hNon 3
    obtain ⟨t,ht⟩ := hNon 4
    have hEdge {i j : Fin 8} {a b : V} (ha : a ∈ P i) (hb : b ∈ P j) (hc : CycleAdjacent i j) :
        s(a,b) ∈ (G.induce W).support :=
      (G.induce W).mk_mem_support.mpr (G.induce_adj.mpr ⟨hPart ha,hPart hb,(hAdj i j a ha b hb).mpr hc⟩)
    have hApart {i j : Fin 8} {a b : V} (ha : a ∈ P i) (hb : b ∈ P j)
        (hne : i ≠ j) (hc : ¬ CycleAdjacent i j) :
        ¬ (a = b ∨ (G.induce W).Adj a b) := by
      rintro (rfl | hab)
      · exact Finset.disjoint_left.mp (hDis i j hne) ha hb
      · exact hc ((hAdj i j a ha b hb).mp (G.induce_adj.mp hab).2.2)
    have hNo : ¬ (G.induce W).Conflict s(x,y) s(z,t) := by
      rw [(G.induce W).conflict_mk_mk_iff]
      have h₁ := hApart hx hz (by decide) (by decide)
      have h₂ := hApart hx ht (by decide) (by decide)
      have h₃ := hApart hy hz (by decide) (by decide)
      have h₄ := hApart hy ht (by decide) (by decide)
      tauto
    have hPair := (G.induce W).induced_pair (hEdge hx hy (by decide)) (hEdge hz ht (by decide)) hNo
    have hNe : s(x,y) ≠ s(z,t) := fun h => hNo (h ▸ (G.induce W).conflict_self s(x,y))
    simpa only [Finset.card_pair hNe] using (G.induce W).card_le_inducedMatchingNumber hPair

section Additivity

variable {F : Finset (Finset V)}

theorem support_components_pairwise (hComp : ∀ W ∈ F, G.IsComponentOn W) :
    (F : Set (Finset V)).PairwiseDisjoint (fun W => (G.induce W).support) := by
  intro W hW U hU hne
  apply Finset.disjoint_left.mpr
  intro e heW heU
  obtain ⟨x,hx⟩ := edge_has_vertex e
  have hXW := (induce_support_iff G |>.mp heW).2 x hx
  have hXU := (induce_support_iff G |>.mp heU).2 x hx
  exact Finset.disjoint_left.mp (components_disjoint_of_ne G (hComp W hW) (hComp U hU) hne) hXW hXU

theorem support_eq_biUnion (hComp : ∀ W ∈ F, G.IsComponentOn W)
    (hCover : ∀ x, (∃ y, G.Adj x y) → ∃ W ∈ F, x ∈ W) :
    G.support = F.biUnion (fun W => (G.induce W).support) := by
  classical
  ext e
  constructor
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hxy := G.mk_mem_support.mp he
      obtain ⟨W,hW,hx⟩ := hCover x ⟨y,hxy⟩
      have hy := component_closed G (hComp W hW) hx hxy
      exact mem_biUnion.mpr ⟨W,hW,(G.induce W).mk_mem_support.mpr (G.induce_adj.mpr ⟨hx,hy,hxy⟩)⟩
  · intro he
    obtain ⟨W,_,heW⟩ := mem_biUnion.mp he
    exact ((induce_support_iff G).mp heW).1

theorem edgeCount_sum_components (hComp : ∀ W ∈ F, G.IsComponentOn W)
    (hCover : ∀ x, (∃ y, G.Adj x y) → ∃ W ∈ F, x ∈ W) :
    G.edgeCount = ∑ W ∈ F, (G.induce W).edgeCount := by
  classical
  rw [G.edgeCount_eq_sum_support, support_eq_biUnion G hComp hCover,
    Finset.sum_biUnion (support_components_pairwise G hComp)]
  apply sum_congr rfl
  intro W _
  rw [(G.induce W).edgeCount_eq_sum_support]
  exact sum_congr rfl (fun _ h => (induce_weight_eq_of_mem_support G h).symm)

theorem matchingNumber_sum_components (hComp : ∀ W ∈ F, G.IsComponentOn W)
    (hCover : ∀ x, (∃ y, G.Adj x y) → ∃ W ∈ F, x ∈ W) :
    G.inducedMatchingNumber = ∑ W ∈ F, (G.induce W).inducedMatchingNumber := by
  classical
  have hSDis := support_components_pairwise G hComp
  have hPart := support_eq_biUnion G hComp hCover
  apply le_antisymm
  · obtain ⟨M,hM⟩ := G.exists_optimal_matching
    let Ms (W : Finset V) := M ∩ (G.induce W).support
    have hMsSub (W : Finset V) : Ms W ⊆ (G.induce W).support := inter_subset_right
    have hMsDis : (F : Set (Finset V)).PairwiseDisjoint Ms := by
      intro W hW U hU hne
      exact (hSDis hW hU hne).mono (hMsSub W) (hMsSub U)
    have hUnion : M = F.biUnion Ms := by
      ext e
      constructor
      · intro he
        obtain ⟨W,hW,hEW⟩ := mem_biUnion.mp (hPart ▸ hM.induced.1 he)
        exact mem_biUnion.mpr ⟨W,hW,mem_inter.mpr ⟨he,hEW⟩⟩
      · intro he
        obtain ⟨W,_,hEW⟩ := mem_biUnion.mp he
        exact (mem_inter.mp hEW).1
    have hLocal (W : Finset V) : (G.induce W).IsInducedMatching (Ms W) := by
      refine ⟨hMsSub W,?_⟩
      intro e he f hf hne hc
      have he' := mem_inter.mp he
      have hf' := mem_inter.mp hf
      apply hM.induced.2 he'.1 hf'.1 hne
      exact (induce_conflict_iff G ((induce_support_iff G).mp he'.2).2
        ((induce_support_iff G).mp hf'.2).2).mp hc
    rw [← hM.maximum, hUnion, card_biUnion hMsDis]
    exact sum_le_sum (fun W _ => (G.induce W).card_le_inducedMatchingNumber (hLocal W))
  · let Ms (W : Finset V) := Classical.choose ((G.induce W).exists_optimal_matching)
    have hMs (W : Finset V) : (G.induce W).OptimalMatching (Ms W) :=
      Classical.choose_spec ((G.induce W).exists_optimal_matching)
    have hMsDis : (F : Set (Finset V)).PairwiseDisjoint Ms := by
      intro W hW U hU hne
      exact (hSDis hW hU hne).mono (hMs W).induced.1 (hMs U).induced.1
    have hGlobal : G.IsInducedMatching (F.biUnion Ms) := by
      constructor
      · intro e he
        obtain ⟨W,_,he'⟩ := mem_biUnion.mp he
        exact ((induce_support_iff G).mp ((hMs W).induced.1 he')).1
      · intro e he f hf hne hc
        obtain ⟨W,hW,he'⟩ := mem_biUnion.mp he
        obtain ⟨U,hU,hf'⟩ := mem_biUnion.mp hf
        have heW := ((induce_support_iff G).mp ((hMs W).induced.1 he')).2
        have hfU := ((induce_support_iff G).mp ((hMs U).induced.1 hf')).2
        by_cases h : W = U
        · subst U
          exact (hMs W).induced.2 he' hf' hne ((induce_conflict_iff G heW hfU).mpr hc)
        · have hDis := components_disjoint_of_ne G (hComp W hW) (hComp U hU) h
          obtain ⟨x,hx,y,hy,h⟩ := hc
          have hyW : y ∈ W := h.elim (fun h => h ▸ heW x hx)
            (fun h => component_closed G (hComp W hW) (heW x hx) h)
          exact Finset.disjoint_left.mp hDis hyW (hfU y hy)
    have h := G.card_le_inducedMatchingNumber hGlobal
    rw [card_biUnion hMsDis] at h
    simpa only [(hMs _).maximum] using h

end Additivity

theorem component_exact {W : Finset V} {D s : ℕ} (hD : 0 < D)
    (h : G.EqualityComponent D s W) :
    (G.induce W).edgeCount = D * s * (G.induce W).inducedMatchingNumber := by
  obtain ⟨hW,hReg,hShape⟩ := h
  have hEdges := two_mul_induced_edgeCount G hW hReg
  obtain hShape | hShape := hShape
  · obtain ⟨hCard,hk⟩ := chain_card_and_matching G hW hD hReg hShape
    rw [hCard] at hEdges
    rw [hk, mul_one]
    have he : 2 * s * D = 2 * (D * s) := by ac_rfl
    rw [he] at hEdges
    omega
  · obtain ⟨hCard,hk⟩ := c8_card_and_matching G hW hShape
    rw [hCard] at hEdges
    rw [hk]
    have he : 4 * s * D = 2 * (D * s * 2) := by
      calc
        _ = (2 * 2) * s * D := rfl
        _ = _ := by ac_rfl
    rw [he] at hEdges
    omega

end Converse

/-- Equality in the bound follows from the stated component classification. -/
theorem equality_of_components
    (hShapes : G.EqualityComponents G.maxDegree G.maxSupportDegree) :
    G.edgeCount = G.maxDegree * G.maxSupportDegree * G.inducedMatchingNumber := by
  classical
  by_cases hD : 0 < G.maxDegree
  · let F : Finset (Finset V) := univ.filter (G.EqualityComponent G.maxDegree G.maxSupportDegree)
    have hF {W : Finset V} : W ∈ F ↔ G.EqualityComponent G.maxDegree G.maxSupportDegree W := by
      simp [F]
    have hComp (W : Finset V) (hW : W ∈ F) : G.IsComponentOn W := (hF.mp hW).1
    have hCov (x : V) (h : ∃ y, G.Adj x y) : ∃ W ∈ F, x ∈ W := by
      obtain ⟨W,hx,hShape⟩ := hShapes x h
      exact ⟨W,hF.mpr hShape,hx⟩
    rw [Converse.edgeCount_sum_components G hComp hCov,
      Converse.matchingNumber_sum_components G hComp hCov, Finset.mul_sum]
    exact sum_congr rfl (fun W hW => Converse.component_exact G hD (hF.mp hW))
  · have hzero := Nat.eq_zero_of_not_pos hD
    have hdeg (x : V) : G.degree x = 0 :=
      Nat.eq_zero_of_le_zero ((G.degree_le_maxDegree x).trans (Nat.le_of_eq hzero))
    have hs := G.sum_degree_eq_two_mul_edgeCount
    simp only [hdeg, sum_const_zero] at hs
    rw [hzero, zero_mul, zero_mul]
    omega

end C5InducedMatchings.MultiGraph
