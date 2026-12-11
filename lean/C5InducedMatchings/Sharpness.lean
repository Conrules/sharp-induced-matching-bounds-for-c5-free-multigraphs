import C5InducedMatchings.DegreeSum
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace C5InducedMatchings
namespace Sharpness

/-- Component number, side of the bipartition, and index within the side. -/
abbrev Vertex (k s : ℕ) := Fin k × Bool × Fin s

def multiplicity {k s : ℕ} (D : ℕ) (x y : Vertex k s) : ℕ :=
  if x.1 = y.1 ∧ x.2.1 ≠ y.2.1 then 1 + if x.2.2 = y.2.2 then D - s else 0
  else 0

def exampleGraph (D s k : ℕ) : MultiGraph (Vertex k s) where
  weight := Sym2.lift ⟨multiplicity D, fun x y => by
    simp only [multiplicity]
    by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2.1 = y.2.1 <;>
      by_cases h₃ : x.2.2 = y.2.2 <;>
      simp [h₁, h₂, h₃, eq_comm (a := y.1), eq_comm (a := y.2.1), eq_comm (a := y.2.2)]⟩
  loopless x := by simp [multiplicity]

@[simp] theorem weight_mk {D s k : ℕ} (x y : Vertex k s) :
    (exampleGraph D s k).weight s(x,y) = multiplicity D x y := rfl

@[simp] theorem adj_iff {D s k : ℕ} {x y : Vertex k s} :
    (exampleGraph D s k).Adj x y ↔ x.1 = y.1 ∧ x.2.1 ≠ y.2.1 := by
  simp only [MultiGraph.Adj, weight_mk, multiplicity]
  split <;> simp_all

theorem noC5 (D s k : ℕ) : (exampleGraph D s k).NoC5 := by
  intro f _ h
  have impossible (a b c d e : Bool) :
      a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  have hn := fun i => (adj_iff.mp (h i)).2
  have h0 : (f 0).2.1 ≠ (f 1).2.1 := hn 0
  have h1 : (f 1).2.1 ≠ (f 2).2.1 := hn 1
  have h2 : (f 2).2.1 ≠ (f 3).2.1 := hn 2
  have h3 : (f 3).2.1 ≠ (f 4).2.1 := hn 3
  have h4 : (f 4).2.1 ≠ (f 0).2.1 := hn 4
  exact impossible _ _ _ _ _ h0 h1 h2 h3 h4

def sideNeighbors {k s : ℕ} (x : Vertex k s) : Fin s ↪ Vertex k s :=
  ⟨fun j => (x.1, Bool.not x.2.1, j), fun _ _ h => congrArg (fun z : Vertex k s => z.2.2) h⟩

theorem neighbors_eq {D s k : ℕ} (x : Vertex k s) :
    (exampleGraph D s k).neighbors x = univ.map (sideNeighbors x) := by
  ext y
  rw [MultiGraph.mem_neighbors, adj_iff, mem_map]
  constructor
  · rintro ⟨hc, hb⟩
    refine ⟨y.2.2, mem_univ _, ?_⟩
    have hbool (a b : Bool) : a ≠ b → Bool.not a = b := by decide +revert
    have hb' := hbool _ _ hb
    exact Prod.ext hc (Prod.ext hb' rfl)
  · rintro ⟨j, _, rfl⟩
    have hbool (a : Bool) : a ≠ Bool.not a := by decide +revert
    exact ⟨rfl, hbool _⟩

theorem supportDegree_eq {D s k : ℕ} (x : Vertex k s) :
    (exampleGraph D s k).supportDegree x = s := by
  simp [MultiGraph.supportDegree, neighbors_eq]

theorem degree_eq {D s k : ℕ} (hsD : s ≤ D) (x : Vertex k s) :
    (exampleGraph D s k).degree x = D := by
  classical
  let G := exampleGraph D s k
  have hsum : G.degree x = ∑ y ∈ G.neighbors x, G.weight s(x,y) := by
    unfold MultiGraph.degree MultiGraph.neighbors
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    change G.weight s(x,y) = if 0 < G.weight s(x,y) then G.weight s(x,y) else 0
    split <;> omega
  rw [hsum]
  change (∑ y ∈ (exampleGraph D s k).neighbors x, (exampleGraph D s k).weight s(x,y)) = D
  rw [neighbors_eq, sum_map]
  have hw (j : Fin s) : (exampleGraph D s k).weight s(x,(sideNeighbors x) j) =
      1 + if x.2.2 = j then D - s else 0 := by
    have hbool (a : Bool) : a ≠ Bool.not a := by decide +revert
    rw [weight_mk]
    change (if x.1 = x.1 ∧ x.2.1 ≠ Bool.not x.2.1 then
      1 + if x.2.2 = j then D - s else 0 else 0) = _
    simp [hbool]
  simp_rw [hw]
  rw [sum_add_distrib]
  simp [Nat.add_sub_of_le hsD]

theorem maxSupportDegree_eq {D s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (exampleGraph D s k).maxSupportDegree = s := by
  apply le_antisymm
  · exact Finset.sup_le (fun x _ => (supportDegree_eq x).le)
  let x : Vertex k s := (⟨0,hk⟩, false, ⟨0,hs⟩)
  simpa only [supportDegree_eq] using (exampleGraph D s k).supportDegree_le_maxSupportDegree x

theorem maxDegree_eq {D s k : ℕ} (hs : 0 < s) (hk : 0 < k) (hsD : s ≤ D) :
    (exampleGraph D s k).maxDegree = D := by
  apply le_antisymm
  · exact Finset.sup_le (fun x _ => (degree_eq hsD x).le)
  let x : Vertex k s := (⟨0,hk⟩, false, ⟨0,hs⟩)
  simpa only [degree_eq hsD] using (exampleGraph D s k).degree_le_maxDegree x

/-- For any supported edge, either endpoint determines its component. -/
def component {k s : ℕ} : Sym2 (Vertex k s) → Fin k :=
  Sym2.lift ⟨fun x y => min x.1 y.1, fun _ _ => min_comm _ _⟩

theorem component_eq {D s k : ℕ} {e : Sym2 (Vertex k s)}
    (he : e ∈ (exampleGraph D s k).support) {x : Vertex k s} (hx : x ∈ e) :
    component e = x.1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hc := (adj_iff.mp ((exampleGraph D s k).mk_mem_support.mp he)).1
    change min u.1 v.1 = x.1
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [hc]

theorem conflict_iff_component_eq {D s k : ℕ} {e f : Sym2 (Vertex k s)}
    (he : e ∈ (exampleGraph D s k).support) (hf : f ∈ (exampleGraph D s k).support) :
    (exampleGraph D s k).Conflict e f ↔ component e = component f := by
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    rw [component_eq he hx, component_eq hf hy]
    rcases hxy with rfl | hxy
    · rfl
    · exact (adj_iff.mp hxy).1
  · intro hc
    induction e using Sym2.inductionOn with
    | _ x y =>
      induction f using Sym2.inductionOn with
      | _ a b =>
        have hxa : x.1 = a.1 := (component_eq he (by simp)).symm.trans
          (hc.trans (component_eq hf (by simp)))
        have hab := adj_iff.mp ((exampleGraph D s k).mk_mem_support.mp hf)
        by_cases hx : x.2.1 = a.2.1
        · exact ⟨x, by simp, b, by simp, Or.inr
            (adj_iff.mpr ⟨hxa.trans hab.1, fun h => hab.2 (hx.symm.trans h)⟩)⟩
        · exact ⟨x, by simp, a, by simp, Or.inr (adj_iff.mpr ⟨hxa, hx⟩)⟩

theorem inducedMatchingNumber_le {D s k : ℕ} :
    (exampleGraph D s k).inducedMatchingNumber ≤ k := by
  classical
  apply Finset.sup_le
  intro M hm
  have hM := (exampleGraph D s k).mem_inducedMatchings.mp hm
  have hi : Set.InjOn component (M : Set (Sym2 (Vertex k s))) := by
    intro e he f hf hc
    by_contra hne
    exact hM.2 he hf hne ((conflict_iff_component_eq (hM.1 he) (hM.1 hf)).mpr hc)
  calc
    M.card = (M.image component).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ k := by simpa using Finset.card_le_univ (M.image component)

theorem le_inducedMatchingNumber {D s k : ℕ} (hs : 0 < s) :
    k ≤ (exampleGraph D s k).inducedMatchingNumber := by
  classical
  let a : Fin s := ⟨0,hs⟩
  let f : Fin k → Sym2 (Vertex k s) := fun i => s((i, false, a), (i, true, a))
  have hf (i : Fin k) : f i ∈ (exampleGraph D s k).support :=
    (exampleGraph D s k).mk_mem_support.mpr (adj_iff.mpr ⟨rfl, Bool.false_ne_true⟩)
  have hc (i : Fin k) : component (f i) = i :=
    component_eq (hf i) (show (i, false, a) ∈ f i by simp [f])
  have hinj : Function.Injective f := by
    intro i j h
    rw [← hc i, ← hc j, h]
  let M := (univ : Finset (Fin k)).image f
  have hM : (exampleGraph D s k).IsInducedMatching M := by
    constructor
    · intro e he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact hf i
    · intro e he g hg hne h
      obtain ⟨i, _, hi⟩ := mem_image.mp he
      obtain ⟨j, _, hj⟩ := mem_image.mp hg
      subst e
      subst g
      have hij := (conflict_iff_component_eq (hf i) (hf j)).mp h
      rw [hc, hc] at hij
      exact hne (congrArg f hij)
  have hcard : M.card = k := by
    dsimp [M]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  simpa only [hcard] using (exampleGraph D s k).card_le_inducedMatchingNumber hM

theorem inducedMatchingNumber_eq {D s k : ℕ} (hs : 0 < s) :
    (exampleGraph D s k).inducedMatchingNumber = k :=
  le_antisymm inducedMatchingNumber_le (le_inducedMatchingNumber hs)

theorem edgeCount_eq {D s k : ℕ} (hsD : s ≤ D) :
    (exampleGraph D s k).edgeCount = D * s * k := by
  have h := (exampleGraph D s k).sum_degree_eq_two_mul_edgeCount
  rw [show (∑ x : Vertex k s, (exampleGraph D s k).degree x) =
      2 * (D * s * k) by
    simp only [degree_eq hsD, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ac_rfl] at h
  omega

/-- The extremal family has the three prescribed parameters and attains the edge bound. -/
theorem attains_bound {D s k : ℕ} (hs : 0 < s) (hk : 0 < k) (hsD : s ≤ D) :
    let G := exampleGraph D s k
    G.NoC5 ∧ G.maxDegree = D ∧ G.maxSupportDegree = s ∧
      G.inducedMatchingNumber = k ∧ G.edgeCount = D * s * k :=
  ⟨noC5 D s k, maxDegree_eq hs hk hsD, maxSupportDegree_eq hs hk,
    inducedMatchingNumber_eq hs, edgeCount_eq hsD⟩

end Sharpness
end C5InducedMatchings
