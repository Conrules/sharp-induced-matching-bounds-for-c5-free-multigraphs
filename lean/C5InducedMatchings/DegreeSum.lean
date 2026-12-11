import C5InducedMatchings.Counting

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

/-- Handshaking counts each copy twice, once at each of its distinct endpoints. -/
theorem sum_degree_eq_two_mul_edgeCount :
    (∑ x : V, G.degree x) = 2 * G.edgeCount := by
  classical
  simp_rw [G.degree_eq_incidence_sum]
  rw [Finset.sum_comm, edgeCount, Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | _ a b =>
    by_cases hab : a = b
    · subst b
      simp [G.loopless]
    · have h (x : V) :
          (if x ∈ s(a,b) then G.weight s(a,b) else 0) =
          (if x = a then G.weight s(a,b) else 0) +
          (if x = b then G.weight s(a,b) else 0) := by
        by_cases ha : x = a
        · subst x
          simp [hab]
        · by_cases hb : x = b
          · subst x
            simp [Ne.symm hab]
          · simp [Sym2.mem_iff, ha, hb]
      simp_rw [h, sum_add_distrib]
      simp [two_mul]

theorem two_mul_edgeCount_le_card_mul_maxDegree :
    2 * G.edgeCount ≤ Fintype.card V * G.maxDegree := by
  rw [← G.sum_degree_eq_two_mul_edgeCount]
  simpa using (Finset.sum_le_sum (s := (univ : Finset V))
    (fun x _ => G.degree_le_maxDegree x))

end C5InducedMatchings.MultiGraph
