import C5InducedMatchings.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

/-- Multiplicity of a finite set of support edges. -/
def mass (E : Finset (Sym2 V)) : ℕ := ∑ e ∈ E, G.weight e

noncomputable def conflictSet (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact G.support.filter (G.Conflict e)

@[simp] theorem mem_conflictSet {e f : Sym2 V} :
    f ∈ G.conflictSet e ↔ f ∈ G.support ∧ G.Conflict e f := by
  classical
  exact mem_filter

noncomputable def conflictCount (e : Sym2 V) : ℕ := G.mass (G.conflictSet e)

def IsPrivate (M : Finset (Sym2 V)) (e f : Sym2 V) : Prop :=
  G.Conflict e f ∧ ∀ e' ∈ M, e' ≠ e → ¬ G.Conflict e' f

noncomputable def privateSet (M : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact G.support.filter (G.IsPrivate M e)

@[simp] theorem mem_privateSet {M : Finset (Sym2 V)} {e f : Sym2 V} :
    f ∈ G.privateSet M e ↔ f ∈ G.support ∧ G.IsPrivate M e f := by
  classical
  exact mem_filter

/-- Every edge of the induced subgraph on W has both endpoints covered by the
chosen neighborhoods, or a single endpoint covered twice. -/
def CoversPrivate (W : Finset V) (u v : V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y →
    ¬ G.Adj u x → ¬ G.Adj v x → G.Adj u y ∧ G.Adj v y

theorem degree_eq_incidence_sum (v : V) :
    G.degree v = ∑ e : Sym2 V, if v ∈ e then G.weight e else 0 := by
  classical
  let f : V → Sym2 V := fun u => s(v,u)
  have hInj : Function.Injective f := by
    intro a b h
    change s(v,a) = s(v,b) at h
    rcases (Sym2.mk_eq_mk_iff (p := (v,a)) (q := (v,b))).mp h with h | h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  have hImage : (univ : Finset V).image f = univ.filter (fun e => v ∈ e) := by
    ext e
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      simp [f]
    · intro h
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp h
      exact ⟨x, rfl⟩
  change (∑ x : V, G.weight (f x)) = _
  rw [← sum_filter, ← hImage, sum_image hInj.injOn]

noncomputable def endpointScore (S : Finset V) (e : Sym2 V) : ℕ := by
  classical
  exact ∑ x ∈ S, if x ∈ e then 1 else 0

theorem endpointScore_mk (S : Finset V) {x y : V} (hxy : x ≠ y) :
    endpointScore S s(x,y) =
      (if x ∈ S then (1 : ℕ) else 0) + (if y ∈ S then (1 : ℕ) else 0) := by
  classical
  have he (z : V) : (if z ∈ s(x,y) then (1 : ℕ) else 0) =
      (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
    by_cases hz : z = x
    · subst z
      simp [hxy]
    · by_cases hzy : z = y
      · simp [Sym2.mem_iff, hxy.symm, hzy]
      · simp [Sym2.mem_iff, hz, hzy]
  unfold endpointScore
  simp_rw [he, sum_add_distrib, sum_ite_eq']

theorem neighborDegreeSum_eq_score (v : V) :
    G.neighborDegreeSum v =
      ∑ e : Sym2 V, G.weight e * endpointScore (G.neighbors v) e := by
  classical
  unfold neighborDegreeSum
  simp_rw [G.degree_eq_incidence_sum, endpointScore, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ e <;> simp [hx]

theorem conflict_mk_mk_iff {u v x y : V} :
    G.Conflict s(u,v) s(x,y) ↔
      (u = x ∨ G.Adj u x) ∨ (u = y ∨ G.Adj u y) ∨
      (v = x ∨ G.Adj v x) ∨ (v = y ∨ G.Adj v y) := by
  constructor
  · intro h
    rcases h with ⟨a, ha, b, hb, h⟩
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hb with rfl | rfl <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨u, by simp, x, by simp, h⟩
    · exact ⟨u, by simp, y, by simp, h⟩
    · exact ⟨v, by simp, x, by simp, h⟩
    · exact ⟨v, by simp, y, by simp, h⟩

noncomputable def localCharge (f : Sym2 V) (E : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  (if e ∈ G.conflictSet f then G.weight e else 0) + (if e ∈ E then G.weight e else 0)

noncomputable def localBudget (u v : V) (e : Sym2 V) : ℕ :=
  G.weight e * endpointScore (G.neighbors u) e + G.weight e * endpointScore (G.neighbors v) e

theorem sum_localCharge (f : Sym2 V) (E : Finset (Sym2 V)) :
    (∑ e : Sym2 V, G.localCharge f E e) = G.conflictCount f + G.mass E := by
  classical
  have h (A : Finset (Sym2 V)) : (univ.filter (· ∈ A)) = A := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
  simp only [localCharge, Finset.sum_add_distrib, ← Finset.sum_filter, h, conflictCount, mass]

theorem sum_localBudget (u v : V) :
    (∑ e : Sym2 V, G.localBudget u v e) = G.neighborDegreeSum u + G.neighborDegreeSum v := by
  simp only [localBudget, Finset.sum_add_distrib, G.neighborDegreeSum_eq_score]

theorem localCharge_le_localBudget
    {W : Finset V} {u v : V} (huv : G.Adj u v) (hCover : G.CoversPrivate W u v)
    {E : Finset (Sym2 V)} (hE : E ⊆ G.support)
    (hEnds : ∀ e ∈ E, ∀ w ∈ e, w ∈ W) (e : Sym2 V) :
    G.localCharge s(u,v) E e ≤ G.localBudget u v e := by
  classical
  unfold localCharge localBudget
  by_cases hs : e ∈ G.support
  · induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := G.mk_mem_support.mp hs
      rw [endpointScore_mk _ (hxy.ne G), endpointScore_mk _ (hxy.ne G), ← Nat.mul_add]
      have hConflict :
          s(x,y) ∈ G.conflictSet s(u,v) →
            G.Adj u x ∨ G.Adj u y ∨ G.Adj v x ∨ G.Adj v y := by
        rintro h
        have h' := G.conflict_mk_mk_iff.mp (G.mem_conflictSet.mp h).2
        rcases h' with (rfl | h') | (rfl | h') | (rfl | h') | (rfl | h')
        all_goals first
          | exact Or.inl h'
          | exact Or.inr (Or.inl h')
          | exact Or.inr (Or.inr (Or.inl h'))
          | exact Or.inr (Or.inr (Or.inr h'))
          | exact Or.inl huv
          | exact Or.inr (Or.inl huv)
          | exact Or.inr (Or.inr (Or.inl (G.adj_symm huv)))
          | exact Or.inr (Or.inr (Or.inr (G.adj_symm huv)))
      have hOne (h : s(x,y) ∈ G.conflictSet s(u,v)) :
          1 ≤ (((if G.Adj u x then 1 else 0) + (if G.Adj u y then 1 else 0)) +
            ((if G.Adj v x then 1 else 0) + (if G.Adj v y then 1 else 0))) := by
        rcases hConflict h with h | h | h | h <;> simp [h] <;> omega
      have hTwo (h : s(x,y) ∈ E) :
          2 ≤ (((if G.Adj u x then 1 else 0) + (if G.Adj u y then 1 else 0)) +
            ((if G.Adj v x then 1 else 0) + (if G.Adj v y then 1 else 0))) := by
        have hxW := hEnds s(x,y) h x (by simp)
        have hyW := hEnds s(x,y) h y (by simp)
        by_cases hux : G.Adj u x <;> by_cases hvx : G.Adj v x <;>
          by_cases huy : G.Adj u y <;> by_cases hvy : G.Adj v y
        all_goals simp [hux, hvx, huy, hvy]
        all_goals first
          | exact (huy (hCover hxW hyW hxy hux hvx).1).elim
          | exact (hvy (hCover hxW hyW hxy hux hvx).2).elim
          | exact (hux (hCover hyW hxW (G.adj_symm hxy) huy hvy).1).elim
          | exact (hvx (hCover hyW hxW (G.adj_symm hxy) huy hvy).2).elim
      simp only [mem_neighbors]
      by_cases h₁ : s(x,y) ∈ G.conflictSet s(u,v) <;> by_cases h₂ : s(x,y) ∈ E
      · rw [if_pos h₁, if_pos h₂, ← Nat.mul_two]
        exact Nat.mul_le_mul_left _ (hTwo h₂)
      · rw [if_pos h₁, if_neg h₂, Nat.add_zero]
        simpa using Nat.mul_le_mul_left (G.weight s(x,y)) (hOne h₁)
      · rw [if_neg h₁, if_pos h₂, Nat.zero_add]
        simpa using Nat.mul_le_mul_left (G.weight s(x,y)) ((by decide : (1 : ℕ) ≤ 2).trans (hTwo h₂))
      · simp [h₁, h₂]
  · have h₁ : e ∉ G.conflictSet s(u,v) := fun h => hs (G.mem_conflictSet.mp h).1
    have h₂ : e ∉ E := fun h => hs (hE h)
    simp [h₁, h₂]

/-- Local inequality for the weighted conflict count and private edge mass. -/
theorem conflictCount_add_mass_le_of_covers
    {W : Finset V} {u v : V} (huv : G.Adj u v) (hCover : G.CoversPrivate W u v)
    {E : Finset (Sym2 V)} (hE : E ⊆ G.support)
    (hEnds : ∀ e ∈ E, ∀ w ∈ e, w ∈ W) :
    G.conflictCount s(u,v) + G.mass E ≤ G.neighborDegreeSum u + G.neighborDegreeSum v := by
  rw [← G.sum_localCharge, ← G.sum_localBudget]
  exact Finset.sum_le_sum (fun e _ => G.localCharge_le_localBudget huv hCover hE hEnds e)

/-- One strictly undercharged support edge makes the local bound strict. -/
theorem conflictCount_add_mass_lt_of_charge_lt
    {W : Finset V} {u v : V} (huv : G.Adj u v) (hCover : G.CoversPrivate W u v)
    {E : Finset (Sym2 V)} (hE : E ⊆ G.support)
    (hEnds : ∀ e ∈ E, ∀ w ∈ e, w ∈ W) {e : Sym2 V}
    (hlt : G.localCharge s(u,v) E e < G.localBudget u v e) :
    G.conflictCount s(u,v) + G.mass E < G.neighborDegreeSum u + G.neighborDegreeSum v := by
  rw [← G.sum_localCharge, ← G.sum_localBudget]
  exact Finset.sum_lt_sum (fun a _ => G.localCharge_le_localBudget huv hCover hE hEnds a)
    ⟨e, mem_univ e, hlt⟩

theorem localCharge_lt_of_common {u v t : V} (huv : G.Adj u v)
    (hut : G.Adj u t) (hvt : G.Adj v t) (E : Finset (Sym2 V)) :
    G.localCharge s(u,v) E s(u,t) < G.localBudget u v s(u,t) := by
  classical
  have hp : 0 < G.weight s(u,t) := hut
  unfold localCharge localBudget
  rw [endpointScore_mk _ (hut.ne G), endpointScore_mk _ (hut.ne G)]
  simp only [mem_neighbors, G.adj_self, if_false, if_pos hut, if_pos hvt,
    if_pos (G.adj_symm huv)]
  split <;> split <;> omega

theorem localCharge_lt_of_external {u v t : V} (huv : G.Adj u v)
    (hut : G.Adj u t) {E : Finset (Sym2 V)} (ht : s(u,t) ∉ E) :
    G.localCharge s(u,v) E s(u,t) < G.localBudget u v s(u,t) := by
  classical
  have hp : 0 < G.weight s(u,t) := hut
  unfold localCharge localBudget
  rw [endpointScore_mk _ (hut.ne G), endpointScore_mk _ (hut.ne G)]
  simp only [mem_neighbors, G.adj_self, if_false, if_pos hut,
    if_pos (G.adj_symm huv), if_neg ht]
  split <;> split <;> omega

end C5InducedMatchings.MultiGraph
