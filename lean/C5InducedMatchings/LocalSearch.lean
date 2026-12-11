import C5InducedMatchings.Main

open scoped BigOperators
open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

/-- The number of support edges with a strictly smaller conflict count. -/
noncomputable def searchRank (e : Sym2 V) : ℕ :=
  (G.support.filter fun f => G.conflictCount f < G.conflictCount e).card

noncomputable def searchWeight (e : Sym2 V) : ℕ := 2 * G.support.card - G.searchRank e

noncomputable def searchPotential (M : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ M, G.searchWeight e

theorem searchRank_lt_card {e : Sym2 V} (he : e ∈ G.support) :
    G.searchRank e < G.support.card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have hf := mem_filter.mp (h.symm ▸ he)
  exact lt_irrefl _ hf.2

theorem searchRank_strict {e f : Sym2 V} (hf : f ∈ G.support)
    (h : G.conflictCount f < G.conflictCount e) : G.searchRank f < G.searchRank e := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans h⟩
  · intro hEq
    have hmem : f ∈ G.support.filter (fun z => G.conflictCount z < G.conflictCount e) :=
      mem_filter.mpr ⟨hf,h⟩
    have hmem' : f ∈ G.support.filter (fun z => G.conflictCount z < G.conflictCount f) :=
      hEq.symm ▸ hmem
    exact lt_irrefl _ (mem_filter.mp hmem').2

theorem searchWeight_lower {e : Sym2 V} (he : e ∈ G.support) :
    G.support.card < G.searchWeight e := by
  have h := G.searchRank_lt_card he
  unfold searchWeight
  omega

theorem searchWeight_upper (e : Sym2 V) : G.searchWeight e ≤ 2 * G.support.card :=
  Nat.sub_le _ _

theorem searchPotential_bound {M : Finset (Sym2 V)} (hM : G.IsInducedMatching M) :
    G.searchPotential M ≤ 2 * G.support.card ^ 2 := by
  calc
    _ ≤ ∑ _e ∈ M, (2 * G.support.card) :=
      Finset.sum_le_sum (fun e _ => G.searchWeight_upper e)
    _ = M.card * (2 * G.support.card) := by simp
    _ ≤ G.support.card * (2 * G.support.card) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hM.1)
    _ = _ := by rw [pow_two]; ac_rfl

/-- The three local moves on support-edge representatives in the paper. -/
inductive SearchStep (M : Finset (Sym2 V)) : Finset (Sym2 V) → Prop
  | add {f : Sym2 V} (hf : f ∈ G.support) (h : ∀ e ∈ M, ¬ G.Conflict e f) :
      SearchStep M (insert f M)
  | split {e f g : Sym2 V} (he : e ∈ M)
      (hf : f ∈ G.privateSet M e) (hg : g ∈ G.privateSet M e) (h : ¬ G.Conflict f g) :
      SearchStep M (M.erase e ∪ {f,g})
  | swap {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ G.privateSet M e)
      (h : G.conflictCount f < G.conflictCount e) :
      SearchStep M (M.erase e ∪ {f})

theorem searchStep_sound {M N : Finset (Sym2 V)} (hM : G.IsInducedMatching M)
    (h : G.SearchStep M N) : G.IsInducedMatching N ∧ G.searchPotential M < G.searchPotential N := by
  classical
  induction h with
  | @add f hf h =>
    have hn : f ∉ M := fun hm => h f hm (G.conflict_self f)
    have hcross : ∀ e ∈ M, ∀ t ∈ ({f} : Finset (Sym2 V)), ¬ G.Conflict e t := by
      intro e he t ht
      rw [mem_singleton.mp ht]
      exact h e he
    refine ⟨by simpa using G.induced_union hM (G.induced_singleton hf) hcross, ?_⟩
    rw [searchPotential, searchPotential, sum_insert hn]
    have hw := G.searchWeight_lower hf
    omega
  | @split e f g he hf hg h =>
    have hs := (G.mem_privateSet.mp hf).1
    have ht := (G.mem_privateSet.mp hg).1
    have hne : f ≠ g := fun heq => h (heq ▸ G.conflict_self f)
    have hp : ({f,g} : Finset (Sym2 V)) ⊆ G.privateSet M e := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hf
      · simpa only [mem_singleton.mp ha] using hg
    obtain ⟨hi, hd⟩ := G.replace_with_private hM (G.induced_pair hs ht h) hp
    refine ⟨hi, ?_⟩
    rw [searchPotential, searchPotential, sum_union hd, sum_pair hne,
      ← sum_erase_add M _ he]
    have h₁ := G.searchWeight_lower hs
    have h₂ := G.searchWeight_lower ht
    have h₃ := G.searchWeight_upper e
    omega
  | @swap e f he hf h =>
    have hs := (G.mem_privateSet.mp hf).1
    obtain ⟨hi, hd⟩ := G.replace_with_private hM (G.induced_singleton hs)
      (singleton_subset_iff.mpr hf)
    refine ⟨hi, ?_⟩
    rw [searchPotential, searchPotential, sum_union hd, sum_singleton,
      ← sum_erase_add M _ he]
    have hr := G.searchRank_strict hs h
    have ht := G.searchRank_lt_card (hM.1 he)
    unfold searchWeight
    omega

theorem localMatching_of_no_searchStep {M : Finset (Sym2 V)}
    (hM : G.IsInducedMatching M) (hn : ∀ N, ¬ G.SearchStep M N) :
    G.LocalMatching M := by
  classical
  refine ⟨hM, ?_, ?_, ?_⟩
  · intro f hf
    by_contra! h
    exact hn _ (SearchStep.add hf h)
  · intro e he f hf g hg
    by_contra h
    exact hn _ (SearchStep.split he hf hg h)
  · intro e he f hf
    by_contra! h
    exact hn _ (SearchStep.swap he hf h)

/-- A run counts the number of support-level moves. -/
inductive SearchRun : Finset (Sym2 V) → ℕ → Finset (Sym2 V) → Prop
  | nil {M : Finset (Sym2 V)} : SearchRun M 0 M
  | cons {M N P : Finset (Sym2 V)} {n : ℕ}
      (step : G.SearchStep M N) (rest : SearchRun N n P) : SearchRun M (n + 1) P

theorem exists_terminal_search {M : Finset (Sym2 V)} (hM : G.IsInducedMatching M) :
    ∃ n N, G.SearchRun M n N ∧ G.LocalMatching N ∧
      n + G.searchPotential M ≤ 2 * G.support.card ^ 2 := by
  classical
  let bound := 2 * G.support.card ^ 2
  have run (fuel : ℕ) : ∀ M, G.IsInducedMatching M → fuel = bound - G.searchPotential M →
      ∃ n N, G.SearchRun M n N ∧ G.LocalMatching N ∧ n + G.searchPotential M ≤ bound := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
        intro M hM hfuel
        have hm := G.searchPotential_bound hM
        change G.searchPotential M ≤ bound at hm
        by_cases hnext : ∃ N, G.SearchStep M N
        · obtain ⟨N,hstep⟩ := hnext
          obtain ⟨hN, hincrease⟩ := G.searchStep_sound hM hstep
          have hn := G.searchPotential_bound hN
          change G.searchPotential N ≤ bound at hn
          obtain ⟨n,P,hpath,hterminal,hcost⟩ :=
            ih (bound - G.searchPotential N) (by omega) N hN rfl
          exact ⟨n + 1, P, SearchRun.cons hstep hpath, hterminal, by omega⟩
        · exact ⟨0, M, SearchRun.nil, G.localMatching_of_no_searchStep hM
            (fun N h => hnext ⟨N,h⟩), by simpa using hm⟩
  exact run (bound - G.searchPotential M) M hM rfl

/-- The constructive edge bound is attained after quadratically many support-level moves. -/
theorem constructive_local_bound (hC5 : G.NoC5) :
    ∃ n M, G.SearchRun ∅ n M ∧ G.IsInducedMatching M ∧
      n ≤ 2 * G.support.card ^ 2 ∧ 2 * G.edgeCount ≤ M.card * G.localBoundConstant := by
  have hempty : G.IsInducedMatching ∅ := by constructor <;> simp
  obtain ⟨n,M,hrun,hM,hsteps⟩ := G.exists_terminal_search hempty
  exact ⟨n,M,hrun,hM.induced,by simpa [searchPotential] using hsteps,
    G.two_mul_edgeCount_le_of_local hC5 hM⟩

end C5InducedMatchings.MultiGraph
