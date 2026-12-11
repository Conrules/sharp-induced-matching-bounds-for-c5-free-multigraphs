import C5InducedMatchings.Contract
import C5InducedMatchings.Selection
import C5InducedMatchings.Structural

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

theorem exists_private_cover (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.LocalMatching M) {e : Sym2 V} (he : e ∈ M) :
    let W := G.privateVertices M e
    ∃ u ∈ W, ∃ v ∈ W, s(u,v) ∈ G.privateSet M e ∧ G.Adj u v ∧ G.CoversPrivate W u v ∧
      ((G.TriangleFreeOn W ∧ ∀ x ∈ W, G.Adj u x ∨ G.Adj v x) ∨
        ∃ x ∈ W, G.Adj u x ∧ G.Adj v x) := by
  let W := G.privateVertices M e
  have hPair : G.NoInducedPairOn W := by
    intro x y a b hx hy ha hb hxy hab
    exact hM.privatePair e he _ (G.privateVertices_induce hM hx hy hxy)
      _ (G.privateVertices_induce hM ha hb hab)
  obtain ⟨u,hu,v,hv,huv,hCover,hCase⟩ := G.exists_covers_private
    (G.privateVertices_nonempty hM.induced he) hC5
    (fun _ hx => G.privateVertices_neighbor hx) hPair
  exact ⟨u,hu,v,hv,G.privateVertices_induce hM hu hv huv,huv,hCover,hCase⟩

theorem localBound_of_adj {u v : V} (huv : G.Adj u v) :
    G.neighborDegreeSum u + G.neighborDegreeSum v ≤ G.localBoundConstant :=
  Finset.le_sup (f := fun e => Sym2.lift ⟨fun u v => G.neighborDegreeSum u + G.neighborDegreeSum v,
    fun _ _ => Nat.add_comm _ _⟩ e) (G.mk_mem_support.mpr huv)

theorem localBoundConstant_le :
    G.localBoundConstant ≤ 2 * (G.maxDegree * G.maxSupportDegree) := by
  apply Finset.sup_le
  intro e _
  induction e using Sym2.inductionOn with
  | _ u v =>
    change G.neighborDegreeSum u + G.neighborDegreeSum v ≤ _
    rw [two_mul]
    exact Nat.add_le_add (G.neighborDegreeSum_le u) (G.neighborDegreeSum_le v)

theorem conflict_private_le_localBound (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.LocalMatching M) {e : Sym2 V} (he : e ∈ M) :
    G.conflictCount e + G.mass (G.privateSet M e) ≤ G.localBoundConstant := by
  obtain ⟨u,_,v,_,hPriv,huv,hCover,_⟩ := G.exists_private_cover hC5 hM he
  have hEnds (f : Sym2 V) (hf : f ∈ G.privateSet M e) (w : V) (hw : w ∈ f) :
      w ∈ G.privateVertices M e := G.mem_privateVertices.mpr ⟨f,hf,hw⟩
  calc
    _ ≤ G.conflictCount s(u,v) + G.mass (G.privateSet M e) :=
      Nat.add_le_add_right (hM.privateMinimal e he s(u,v) hPriv) _
    _ ≤ G.neighborDegreeSum u + G.neighborDegreeSum v :=
      G.conflictCount_add_mass_le_of_covers huv hCover (fun _ hf => (G.mem_privateSet.mp hf).1) hEnds
    _ ≤ _ := G.localBound_of_adj huv

/-- The exact local-coefficient conclusion holds for every matching at which
the three local-search operations cease to improve. -/
theorem two_mul_edgeCount_le_of_local (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.LocalMatching M) : 2 * G.edgeCount ≤ M.card * G.localBoundConstant := by
  calc
    _ ≤ ∑ e ∈ M, (G.conflictCount e + G.mass (G.privateSet M e)) :=
      G.two_mul_edgeCount_le_conflict_private_sum hM
    _ ≤ ∑ _e ∈ M, G.localBoundConstant :=
      Finset.sum_le_sum fun _ he => G.conflict_private_le_localBound hC5 hM he
    _ = _ := by simp

/-- Paper Theorem 1, including all finite loopless multigraphs. -/
theorem localBound : G.LocalBoundStatement := by
  intro hC5
  obtain ⟨M,hM⟩ := G.exists_optimal_matching
  simpa only [hM.maximum] using G.two_mul_edgeCount_le_of_local hC5 (hM.toLocal G)

theorem mainBound : G.MainBoundStatement := by
  intro hC5
  have hle := (G.localBound hC5).trans
    (Nat.mul_le_mul_left G.inducedMatchingNumber G.localBoundConstant_le)
  have heq : G.inducedMatchingNumber * (2 * (G.maxDegree * G.maxSupportDegree)) =
      2 * (G.maxDegree * G.maxSupportDegree * G.inducedMatchingNumber) := by
    ac_rfl
  rw [heq] at hle
  omega

theorem supportDegree_le_degree (v : V) : G.supportDegree v ≤ G.degree v := by
  classical
  calc
    _ = ∑ _u ∈ G.neighbors v, (1 : ℕ) := by simp [supportDegree]
    _ ≤ ∑ u ∈ G.neighbors v, G.weight s(v,u) := by
      exact Finset.sum_le_sum (fun _ hu => Nat.succ_le_of_lt (G.mem_neighbors.mp hu))
    _ ≤ _ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem maxSupportDegree_le_maxDegree : G.maxSupportDegree ≤ G.maxDegree := by
  apply Finset.sup_le
  intro v _
  exact (G.supportDegree_le_degree v).trans (G.degree_le_maxDegree v)

theorem edgeCount_le_maxDegree_sq_mul_inducedMatchingNumber (hC5 : G.NoC5) :
    G.edgeCount ≤ G.maxDegree ^ 2 * G.inducedMatchingNumber := by
  rw [pow_two]
  exact (G.mainBound hC5).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ G.maxSupportDegree_le_maxDegree))

/-- Integral local deficit. Its nonnegativity and its sum bound follow from
the weighted conflict count and the local coefficient bound. -/
noncomputable def localDeficit (M : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  2 * (G.maxDegree * G.maxSupportDegree) - (G.conflictCount e + G.mass (G.privateSet M e))

theorem conflict_private_le_two_max (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.LocalMatching M) {e : Sym2 V} (he : e ∈ M) :
    G.conflictCount e + G.mass (G.privateSet M e) ≤ 2 * (G.maxDegree * G.maxSupportDegree) :=
  (G.conflict_private_le_localBound hC5 hM he).trans G.localBoundConstant_le

theorem localDeficit_eq_zero_iff (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.LocalMatching M) {e : Sym2 V} (he : e ∈ M) :
    G.localDeficit M e = 0 ↔
      G.conflictCount e + G.mass (G.privateSet M e) = 2 * (G.maxDegree * G.maxSupportDegree) := by
  unfold localDeficit
  have hl := G.conflict_private_le_two_max hC5 hM he
  omega

theorem sum_localDeficit_le (hC5 : G.NoC5) {M : Finset (Sym2 V)}
    (hM : G.OptimalMatching M) :
    (∑ e ∈ M, G.localDeficit M e) ≤ 2 * G.deficit := by
  have hLocal := hM.toLocal G
  have hGlobal := G.two_mul_edgeCount_le_conflict_private_sum hLocal
  have hs : (∑ e ∈ M, G.localDeficit M e) +
      (∑ e ∈ M, (G.conflictCount e + G.mass (G.privateSet M e))) =
        2 * (G.maxDegree * G.maxSupportDegree * G.inducedMatchingNumber) := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _e ∈ M, 2 * (G.maxDegree * G.maxSupportDegree)
    · apply Finset.sum_congr rfl
      intro e he
      unfold localDeficit
      exact Nat.sub_add_cancel (G.conflict_private_le_two_max hC5 hLocal he)
    · rw [Finset.sum_const]
      change M.card * (2 * (G.maxDegree * G.maxSupportDegree)) = _
      rw [hM.maximum]
      ac_rfl
  unfold deficit
  rw [Nat.mul_sub_left_distrib]
  omega

end C5InducedMatchings.MultiGraph
