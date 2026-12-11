import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite loopless undirected multigraphs with natural-number edge multiplicities. -/

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace C5InducedMatchings

structure MultiGraph (V : Type*) where
  weight : Sym2 V → ℕ
  loopless : ∀ v, weight s(v,v) = 0

namespace MultiGraph

variable {V : Type*} (G : MultiGraph V)

def Adj (u v : V) : Prop := 0 < G.weight s(u,v)

instance adjDecidable (u v : V) : Decidable (G.Adj u v) :=
  inferInstanceAs (Decidable (0 < G.weight s(u,v)))

theorem weight_symm (u v : V) : G.weight s(u,v) = G.weight s(v,u) := by
  rw [Sym2.eq_swap]

theorem adj_symm {u v : V} (h : G.Adj u v) : G.Adj v u := by
  simpa [Adj, G.weight_symm v u] using h

@[simp] theorem adj_self (v : V) : ¬ G.Adj v v := by
  simp [Adj, G.loopless]

theorem Adj.ne {u v : V} (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact G.adj_self u h

def simpleSupport : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨G.adj_self⟩

@[simp] theorem simpleSupport_adj (u v : V) : G.simpleSupport.Adj u v ↔ G.Adj u v :=
  Iff.rfl

/-- Forbids every ordinary five-cycle, including cycles with chords. -/
def NoC5 : Prop :=
  ∀ f : Fin 5 → V, Function.Injective f → (∀ i, G.Adj (f i) (f (i + 1))) → False

/-- Support edges conflict if their endpoint sets intersect or are joined by an edge. -/
def Conflict (e f : Sym2 V) : Prop :=
  ∃ u ∈ e, ∃ v ∈ f, u = v ∨ G.Adj u v

theorem conflict_symm {e f : Sym2 V} (h : G.Conflict e f) : G.Conflict f e := by
  rcases h with ⟨u, hu, v, hv, h | h⟩
  · exact ⟨v, hv, u, hu, Or.inl h.symm⟩
  · exact ⟨v, hv, u, hu, Or.inr (G.adj_symm h)⟩

theorem conflict_self (e : Sym2 V) : G.Conflict e e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact ⟨u, by simp, u, by simp, Or.inl rfl⟩

variable [Fintype V] [DecidableEq V]

def support : Finset (Sym2 V) :=
  univ.filter fun e => 0 < G.weight e

@[simp] theorem mem_support {e : Sym2 V} : e ∈ G.support ↔ 0 < G.weight e := by
  simp [support]

@[simp] theorem mk_mem_support {u v : V} : s(u,v) ∈ G.support ↔ G.Adj u v :=
  G.mem_support

def edgeCount : ℕ := ∑ e : Sym2 V, G.weight e

theorem edgeCount_eq_sum_support : G.edgeCount = ∑ e ∈ G.support, G.weight e := by
  simp only [edgeCount, support, sum_filter]
  apply sum_congr rfl
  intro e _
  split <;> omega

/-- This type indexes individual copies, including copies on the same support edge. -/
abbrev EdgeCopy := Σ e : Sym2 V, Fin (G.weight e)

theorem edgeCopy_card : Fintype.card G.EdgeCopy = G.edgeCount := by
  simp [EdgeCopy, edgeCount, Fintype.card_sigma]

def neighbors (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] theorem mem_neighbors {v u : V} : u ∈ G.neighbors v ↔ G.Adj v u := by
  simp [neighbors]

def degree (v : V) : ℕ := ∑ u : V, G.weight s(v,u)

def supportDegree (v : V) : ℕ := (G.neighbors v).card

def maxDegree : ℕ := univ.sup G.degree

def maxSupportDegree : ℕ := univ.sup G.supportDegree

theorem degree_le_maxDegree (v : V) : G.degree v ≤ G.maxDegree :=
  le_sup (f := G.degree) (mem_univ v)

theorem supportDegree_le_maxSupportDegree (v : V) : G.supportDegree v ≤ G.maxSupportDegree :=
  le_sup (f := G.supportDegree) (mem_univ v)

def neighborDegreeSum (v : V) : ℕ := ∑ u ∈ G.neighbors v, G.degree u

theorem neighborDegreeSum_le (v : V) :
    G.neighborDegreeSum v ≤ G.maxDegree * G.maxSupportDegree := by
  calc
    _ ≤ ∑ _u ∈ G.neighbors v, G.maxDegree := by
      exact sum_le_sum fun u _ => G.degree_le_maxDegree u
    _ = (G.neighbors v).card * G.maxDegree := by simp
    _ ≤ _ := by
      rw [Nat.mul_comm G.maxDegree G.maxSupportDegree]
      exact Nat.mul_le_mul_right _ (G.supportDegree_le_maxSupportDegree v)

def IsInducedMatching (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.support ∧ (M : Set (Sym2 V)).Pairwise (fun e f => ¬ G.Conflict e f)

noncomputable def inducedMatchings : Finset (Finset (Sym2 V)) := by
  classical
  exact G.support.powerset.filter G.IsInducedMatching

@[simp] theorem mem_inducedMatchings {M : Finset (Sym2 V)} :
    M ∈ G.inducedMatchings ↔ G.IsInducedMatching M := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩

noncomputable def inducedMatchingNumber : ℕ := G.inducedMatchings.sup Finset.card

theorem card_le_inducedMatchingNumber {M : Finset (Sym2 V)} (h : G.IsInducedMatching M) :
    M.card ≤ G.inducedMatchingNumber :=
  le_sup (f := Finset.card) (G.mem_inducedMatchings.mpr h)

noncomputable def induce (W : Finset V) : MultiGraph V := by
  classical
  exact {
    weight := fun e => if (∀ v ∈ e, v ∈ W) then G.weight e else 0
    loopless := by intro v; split <;> simp [G.loopless]
  }

@[simp] theorem induce_weight {W : Finset V} {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    (G.induce W).weight s(u,v) = G.weight s(u,v) := by
  classical
  unfold induce
  apply if_pos
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hu
  · exact hv

@[simp] theorem induce_adj {W : Finset V} {u v : V} :
    (G.induce W).Adj u v ↔ u ∈ W ∧ v ∈ W ∧ G.Adj u v := by
  classical
  have he : (∀ x ∈ s(u,v), x ∈ W) ↔ u ∈ W ∧ v ∈ W := by
    simp [Sym2.mem_iff]
  change (0 < if (∀ x ∈ s(u,v), x ∈ W) then G.weight s(u,v) else 0) ↔ _
  by_cases h : u ∈ W ∧ v ∈ W
  · rw [if_pos (he.mpr h)]
    exact ⟨fun hp => ⟨h.1, h.2, hp⟩, fun hp => hp.2.2⟩
  · rw [if_neg (he.not.mpr h)]
    exact ⟨fun hp => (Nat.lt_irrefl 0 hp).elim, fun hp => (h ⟨hp.1, hp.2.1⟩).elim⟩

end MultiGraph

end C5InducedMatchings
