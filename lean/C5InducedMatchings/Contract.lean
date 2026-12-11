import C5InducedMatchings.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Statements of the paper's results, separated from their proof modules. -/

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

def localBoundConstant : ℕ :=
  G.support.sup fun e =>
    Sym2.lift ⟨fun u v => G.neighborDegreeSum u + G.neighborDegreeSum v,
      fun _ _ => Nat.add_comm _ _⟩ e

def LocalBoundStatement : Prop :=
  G.NoC5 → 2 * G.edgeCount ≤ G.inducedMatchingNumber * G.localBoundConstant

def MainBoundStatement : Prop :=
  G.NoC5 → G.edgeCount ≤ G.maxDegree * G.maxSupportDegree * G.inducedMatchingNumber

noncomputable def deficit : ℕ := G.maxDegree * G.maxSupportDegree * G.inducedMatchingNumber - G.edgeCount

def IsComponentOn (W : Finset V) : Prop :=
  ∃ r ∈ W, ∀ x, x ∈ W ↔ G.simpleSupport.Reachable r x

def IsIndependentOn (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def BalancedChainOn (s : ℕ) (W : Finset V) : Prop :=
  ∃ A B : Finset V,
    Disjoint A B ∧ A ∪ B = W ∧ A.card = s ∧ B.card = s ∧
    G.IsIndependentOn A ∧ G.IsIndependentOn B ∧
    (∀ a ∈ A, ∀ a' ∈ A,
      (∀ b ∈ B, G.Adj a b → G.Adj a' b) ∨ (∀ b ∈ B, G.Adj a' b → G.Adj a b)) ∧
    (∀ b ∈ B, ∀ b' ∈ B,
      (∀ a ∈ A, G.Adj b a → G.Adj b' a) ∨ (∀ a ∈ A, G.Adj b' a → G.Adj b a))

def C8BlowupOn (s : ℕ) (W : Finset V) : Prop :=
  ∃ parts : Fin 8 → Finset V,
    (∀ i, (parts i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
    (∀ x, x ∈ W ↔ ∃ i, x ∈ parts i) ∧
    (∀ i j, ∀ x ∈ parts i, ∀ y ∈ parts j, G.Adj x y ↔ i + 1 = j ∨ j + 1 = i) ∧
    (∀ x ∈ W, G.supportDegree x = s)

def EqualityComponent (D s : ℕ) (W : Finset V) : Prop :=
  G.IsComponentOn W ∧ (∀ x ∈ W, G.degree x = D) ∧
    (G.BalancedChainOn s W ∨ G.C8BlowupOn s W)

def EqualityComponents (D s : ℕ) : Prop :=
  ∀ x, (∃ y, G.Adj x y) → ∃ W : Finset V, x ∈ W ∧ G.EqualityComponent D s W

def EqualityStatement : Prop :=
  G.NoC5 → (G.edgeCount = G.maxDegree * G.maxSupportDegree * G.inducedMatchingNumber ↔
    G.EqualityComponents G.maxDegree G.maxSupportDegree)

def StabilityStatement : Prop :=
  G.NoC5 →
    ∃ deleted : Finset V,
      (∀ x ∈ deleted, ∃ y, G.Adj x y) ∧
      deleted.card ≤
        (4 * G.maxSupportDegree +
          4 * (2 * G.maxSupportDegree + 1) * (G.maxSupportDegree - 1)^2) * G.deficit ∧
      (G.induce (univ \ deleted)).EqualityComponents G.maxDegree G.maxSupportDegree

/-- Equivalent to the ceiling lower bound for the integral deficit. -/
def ConnectedGapStatement : Prop :=
  G.NoC5 → G.simpleSupport.Connected → 3 ≤ G.inducedMatchingNumber →
    G.inducedMatchingNumber ≤
      (2 + 4 * (G.maxSupportDegree - 1)^2) * G.deficit

def ConnectedDegreeTwoStatement : Prop :=
  G.NoC5 → G.simpleSupport.Connected → G.maxSupportDegree = 2 →
    G.edgeCount ≤
      if G.inducedMatchingNumber = 1 then 2 * G.maxDegree
      else G.maxDegree * (3 * G.inducedMatchingNumber + 2) / 2

end C5InducedMatchings.MultiGraph
