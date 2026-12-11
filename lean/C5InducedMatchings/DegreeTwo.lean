import C5InducedMatchings.DegreeSum
import C5InducedMatchings.Contract
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! The connected degree-two bound and a construction attaining it. -/

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

/-- The order admits consecutive edges and optionally the wraparound edge. -/
def ConsecutiveOrWrap (n : ℕ) (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)

private def spacedStart {n : ℕ} (i : Fin (n / 3)) : Fin n :=
  ⟨3 * i.val, by have := i.isLt; omega⟩

private def spacedEnd {n : ℕ} (i : Fin (n / 3)) : Fin n :=
  ⟨3 * i.val + 1, by have := i.isLt; omega⟩

private theorem spaced_no_touch {n : ℕ} (i j : Fin (n / 3))
    (hne : i ≠ j) (a b : Fin n)
    (ha : a = spacedStart i ∨ a = spacedEnd i)
    (hb : b = spacedStart j ∨ b = spacedEnd j) :
    a ≠ b ∧ ¬ ConsecutiveOrWrap n a b := by
  have hival := i.isLt
  have hjval := j.isLt
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hsep {a b : Fin n}
      (h₁ : a.val = 3 * i.val ∨ a.val = 3 * i.val + 1)
      (h₂ : b.val = 3 * j.val ∨ b.val = 3 * j.val + 1) :
      a.val ≠ b.val ∧ ¬ ConsecutiveOrWrap n a b := by
    unfold ConsecutiveOrWrap
    omega
  obtain ⟨hneq, hnear⟩ := hsep (a := a) (b := b)
    (ha.elim (fun h => Or.inl (congrArg Fin.val h)) (fun h => Or.inr (congrArg Fin.val h)))
    (hb.elim (fun h => Or.inl (congrArg Fin.val h)) (fun h => Or.inr (congrArg Fin.val h)))
  exact ⟨fun h => hneq (congrArg Fin.val h), hnear⟩

/-- Every third edge of a linear ordering gives an induced matching, even if
the support also contains the edge from the first vertex to the last one. -/
theorem div_three_le_inducedMatchingNumber_of_order {n : ℕ} (c : Fin n ↪ V)
    (hconsecutive : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (c i) (c j))
    (honly : ∀ i j : Fin n, G.Adj (c i) (c j) → ConsecutiveOrWrap n i j) :
    n / 3 ≤ G.inducedMatchingNumber := by
  classical
  let edge (i : Fin (n / 3)) := s(c (spacedStart i), c (spacedEnd i))
  have hf : Function.Injective edge := by
    intro i j he
    by_contra hij
    have hsep := spaced_no_touch i j hij (spacedStart i)
    rcases Sym2.eq_iff.mp he with h | h
    · exact (hsep (spacedStart j) (Or.inl rfl) (Or.inl rfl)).1 (c.injective h.1)
    · exact (hsep (spacedEnd j) (Or.inl rfl) (Or.inr rfl)).1 (c.injective h.1)
  let M := (univ : Finset (Fin (n / 3))).map ⟨edge, hf⟩
  have hc : M.card = n / 3 := by simp [M]
  rw [← hc]
  apply G.card_le_inducedMatchingNumber
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_map.mp he
    exact G.mk_mem_support.mpr (hconsecutive (spacedStart i) (spacedEnd i) rfl)
  · intro e he f hfi hef hconf
    obtain ⟨i, _, rfl⟩ := mem_map.mp (show e ∈ M from he)
    obtain ⟨j, _, rfl⟩ := mem_map.mp (show f ∈ M from hfi)
    have hij : i ≠ j := fun heq => hef (congrArg edge heq)
    obtain ⟨x, hx, y, hy, hc⟩ := hconf
    change x ∈ s(c (spacedStart i), c (spacedEnd i)) at hx
    change y ∈ s(c (spacedStart j), c (spacedEnd j)) at hy
    simp only [Sym2.mem_iff] at hx hy
    have hx' : ∃ a, (a = spacedStart i ∨ a = spacedEnd i) ∧ x = c a := by
      rcases hx with h | h
      · exact ⟨spacedStart i, Or.inl rfl, h⟩
      · exact ⟨spacedEnd i, Or.inr rfl, h⟩
    have hy' : ∃ b, (b = spacedStart j ∨ b = spacedEnd j) ∧ y = c b := by
      rcases hy with h | h
      · exact ⟨spacedStart j, Or.inl rfl, h⟩
      · exact ⟨spacedEnd j, Or.inr rfl, h⟩
    obtain ⟨a, ha, rfl⟩ := hx'
    obtain ⟨b, hb, rfl⟩ := hy'
    obtain ⟨hneq, hnear⟩ := spaced_no_touch i j hij a b ha hb
    exact hc.elim (fun h => hneq (c.injective h)) (fun h => hnear (honly a b h))

/-- A path listed from one endpoint to the other, without repeated vertices. -/
private def PathOrder (n : ℕ) : Prop :=
  ∃ c : Fin n ↪ V, ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (c i) (c j)

private def lastVertex {n : ℕ} (hn : 0 < n) : Fin n :=
  ⟨n - 1, by omega⟩

private theorem pathOrder_append {n : ℕ} (hn : 0 < n) (c : Fin n ↪ V)
    (hc : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (c i) (c j))
    (x : V) (hx : ∀ i, c i ≠ x) (hax : G.Adj (c (lastVertex hn)) x) :
    G.PathOrder (n + 1) := by
  let f (i : Fin (n + 1)) : V := if hi : i.val < n then c ⟨i.val, hi⟩ else x
  have hf : Function.Injective f := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    by_cases ha : i.val < n <;> by_cases hb : j.val < n
    · simp only [f, dif_pos ha, dif_pos hb] at h
      have he : i.val = j.val := congrArg (fun t : Fin n => t.val) (c.injective h)
      exact Fin.ext he
    · simp only [f, dif_pos ha, dif_neg hb] at h
      exact (hx _ h).elim
    · simp only [f, dif_neg ha, dif_pos hb] at h
      exact (hx _ h.symm).elim
    · apply Fin.ext
      omega
  refine ⟨⟨f, hf⟩, ?_⟩
  intro i j hij
  have hj := j.isLt
  have hi : i.val < n := by omega
  change G.Adj (f i) (f j)
  by_cases hjn : j.val < n
  · simp only [f, dif_pos hi, dif_pos hjn]
    exact hc _ _ hij
  · have he : (⟨i.val, hi⟩ : Fin n) = lastVertex hn := by
      apply Fin.ext
      change i.val = n - 1
      omega
    simpa only [f, dif_pos hi, dif_neg hjn, he] using hax

private def reverseVertex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

private theorem reverseVertex_inj {n : ℕ} : Function.Injective (@reverseVertex n) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have he : n - 1 - i.val = n - 1 - j.val := congrArg Fin.val h
  apply Fin.ext
  omega

private theorem pathOrder_prepend {n : ℕ} (hn : 0 < n) (c : Fin n ↪ V)
    (hc : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (c i) (c j))
    (x : V) (hx : ∀ i, c i ≠ x) (hax : G.Adj (c ⟨0, hn⟩) x) :
    G.PathOrder (n + 1) := by
  let f : Fin n ↪ V := ⟨fun i => c (reverseVertex i), c.injective.comp reverseVertex_inj⟩
  refine G.pathOrder_append hn f ?_ x (fun i => hx (reverseVertex i)) ?_
  · intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hr : (reverseVertex j).val + 1 = (reverseVertex i).val := by
      change n - 1 - j.val + 1 = n - 1 - i.val
      omega
    exact G.adj_symm (hc _ _ hr)
  · have hr : reverseVertex (lastVertex hn) = ⟨0, hn⟩ := by
      apply Fin.ext
      change n - 1 - (n - 1) = 0
      omega
    simpa only [f, Function.Embedding.coeFn_mk, hr] using hax

private theorem eq_of_mem_card_le_two {W : Finset V} {a b x : V}
    (hW : W.card ≤ 2) (ha : a ∈ W) (hb : b ∈ W) (hx : x ∈ W) (hab : a ≠ b) :
    x = a ∨ x = b := by
  by_contra hc
  push Not at hc
  have hs : ({x, a, b} : Finset V) ⊆ W := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hcard : ({x, a, b} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem]
    · simp
    · simpa using hab
    · simpa using hc
  have hle := card_le_card hs
  omega

private theorem adj_of_internal {n : ℕ} (hD : G.maxSupportDegree ≤ 2)
    (c : Fin n ↪ V) (hc : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (c i) (c j))
    (i : Fin n) (hi : 0 < i.val) (hi' : i.val + 1 < n) {x : V} (hx : G.Adj (c i) x) :
    x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨i.val + 1, hi'⟩ := by
  let prev : Fin n := ⟨i.val - 1, by omega⟩
  let next : Fin n := ⟨i.val + 1, hi'⟩
  have hp : G.Adj (c i) (c prev) := G.adj_symm (hc prev i (by
    change i.val - 1 + 1 = i.val
    omega))
  have hn : G.Adj (c i) (c next) := hc i next rfl
  have hcard : (G.neighbors (c i)).card ≤ 2 :=
    (G.supportDegree_le_maxSupportDegree (c i)).trans hD
  apply eq_of_mem_card_le_two hcard (G.mem_neighbors.mpr hp) (G.mem_neighbors.mpr hn)
    (G.mem_neighbors.mpr hx)
  intro h
  have hval : i.val - 1 = i.val + 1 := congrArg Fin.val (c.injective h)
  omega

/-- A longest simple path in a connected graph of support degree at most two
contains every vertex. An extra edge can only close its two ends. -/
theorem exists_spanning_order_of_maxSupportDegree_le_two (hconn : G.simpleSupport.Connected)
    (hD : G.maxSupportDegree ≤ 2) :
    ∃ n : ℕ, ∃ c : Fin n ↪ V, Function.Surjective c ∧
      (∀ i j : Fin n, i.val + 1 = j.val → G.Adj (c i) (c j)) ∧
      (∀ i j : Fin n, G.Adj (c i) (c j) → ConsecutiveOrWrap n i j) := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  let good := (range (Fintype.card V + 1)).filter G.PathOrder
  have hgood : (1 : ℕ) ∈ good := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega), ?_⟩
    refine ⟨⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i j hj
    omega
  let n := good.max' ⟨1, hgood⟩
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_max' _ _ hgood)
  have hmax (m : ℕ) (hm : G.PathOrder m) : m ≤ n := by
    obtain ⟨f, hf⟩ := hm
    have hle : m ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective f f.injective
    apply le_max'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨f, hf⟩⟩
  have hmem : n ∈ good := max'_mem _ _
  obtain ⟨c, hc⟩ := (mem_filter.mp hmem).2
  have closed (i : Fin n) (x : V) (hx : G.Adj (c i) x) : ∃ j, c j = x := by
    by_contra hh
    push Not at hh
    by_cases hi : i.val = 0
    · have he : i = ⟨0, hn⟩ := Fin.ext hi
      have ha : G.Adj (c ⟨0, hn⟩) x := he ▸ hx
      have hle := hmax _ (G.pathOrder_prepend hn c hc x hh ha)
      omega
    · by_cases hi' : i.val + 1 = n
      · have he : i = lastVertex hn := Fin.ext (by
          change i.val = n - 1
          omega)
        have ha : G.Adj (c (lastVertex hn)) x := he ▸ hx
        have hle := hmax _ (G.pathOrder_append hn c hc x hh ha)
        omega
      · obtain h | h := G.adj_of_internal hD c hc i (by omega) (by omega) hx
        · exact hh _ h.symm
        · exact hh _ h.symm
  have hsurj : Function.Surjective c := by
    intro x
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨p⟩ := hconn.preconnected (c i₀) x
    have walkClosure {a b : V} (w : G.simpleSupport.Walk a b) (ha : ∃ i, c i = a) :
        ∃ j, c j = b := by
      induction w with
      | nil => exact ha
      | @cons a b z hab w ih =>
        obtain ⟨i, rfl⟩ := ha
        exact ih (closed i b hab)
    exact walkClosure p ⟨i₀, rfl⟩
  refine ⟨n, c, hsurj, hc, ?_⟩
  intro i j ha
  by_cases hi : 0 < i.val ∧ i.val + 1 < n
  · obtain h | h := G.adj_of_internal hD c hc i hi.1 hi.2 ha
    · have hv : j.val = i.val - 1 := congrArg Fin.val (c.injective h)
      exact Or.inr (Or.inl (by omega))
    · have hv : j.val = i.val + 1 := congrArg Fin.val (c.injective h)
      exact Or.inl hv.symm
  · by_cases hj : 0 < j.val ∧ j.val + 1 < n
    · obtain h | h := G.adj_of_internal hD c hc j hj.1 hj.2 (G.adj_symm ha)
      · have hv : i.val = j.val - 1 := congrArg Fin.val (c.injective h)
        exact Or.inl (by omega)
      · have hv : i.val = j.val + 1 := congrArg Fin.val (c.injective h)
        exact Or.inr (Or.inl hv.symm)
    · have hne : i.val ≠ j.val := fun he => (Adj.ne G ha) (congrArg c (Fin.ext he))
      have hil := i.isLt
      have hjl := j.isLt
      unfold ConsecutiveOrWrap
      omega

theorem card_vertices_le_three_mul_inducedMatchingNumber_add_two
    (hconn : G.simpleSupport.Connected) (hD : G.maxSupportDegree ≤ 2) :
    Fintype.card V ≤ 3 * G.inducedMatchingNumber + 2 := by
  obtain ⟨n, c, hsurj, hc, hcases⟩ := G.exists_spanning_order_of_maxSupportDegree_le_two hconn hD
  have hn : Fintype.card V = n := by
    symm
    simpa using Fintype.card_congr (Equiv.ofBijective c ⟨c.injective, hsurj⟩)
  have hmatch := G.div_three_le_inducedMatchingNumber_of_order c hc hcases
  omega

theorem connected_degree_two_bound (hconn : G.simpleSupport.Connected)
    (hD : G.maxSupportDegree ≤ 2) :
    G.edgeCount ≤ G.maxDegree * (3 * G.inducedMatchingNumber + 2) / 2 := by
  have hcard := G.card_vertices_le_three_mul_inducedMatchingNumber_add_two hconn hD
  have hdeg := G.two_mul_edgeCount_le_card_mul_maxDegree
  have hmul := Nat.mul_le_mul_left G.maxDegree hcard
  rw [Nat.mul_comm (Fintype.card V) G.maxDegree] at hdeg
  omega

private theorem one_matching_card_bound (hC5 : G.NoC5)
    (hconn : G.simpleSupport.Connected) (hD : G.maxSupportDegree ≤ 2)
    (hk : G.inducedMatchingNumber = 1) : Fintype.card V ≤ 4 := by
  obtain ⟨n, c, hsurj, hc, hcases⟩ := G.exists_spanning_order_of_maxSupportDegree_le_two hconn hD
  have hncard : Fintype.card V = n := by
    symm
    simpa using Fintype.card_congr (Equiv.ofBijective c ⟨c.injective, hsurj⟩)
  have hmatch := G.div_three_le_inducedMatchingNumber_of_order c hc hcases
  by_contra h
  have hn : n = 5 := by omega
  clear hncard
  subst n
  have hwrap : ¬G.Adj (c 0) (c 4) := by
    intro hclose
    apply hC5 c c.injective
    intro i
    have hi := i.isLt
    by_cases ht : i.val + 1 < 5
    · apply hc
      change i.val + 1 = (i.val + 1) % 5
      exact (Nat.mod_eq_of_lt ht).symm
    · have he : i = 4 := Fin.ext (by change i.val = 4; omega)
      subst i
      exact G.adj_symm hclose
  let e : Sym2 V := s(c 0, c 1)
  let f : Sym2 V := s(c 3, c 4)
  have hef : e ≠ f := by
    intro h
    obtain h | h := Sym2.eq_iff.mp h
    · exact (by decide : (0 : Fin 5) ≠ 3) (c.injective h.1)
    · exact (by decide : (0 : Fin 5) ≠ 4) (c.injective h.1)
  have hno : ¬G.Conflict e f := by
    rintro ⟨a, ha, b, hb, hab⟩
    simp only [e, f, Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals
      rcases hab with hsame | hadj
      · exact (by decide : ¬_) (c.injective hsame)
      · first | exact hwrap hadj
              | exact (by unfold ConsecutiveOrWrap; decide : ¬ ConsecutiveOrWrap 5 _ _)
                  (hcases _ _ hadj)
  let M : Finset (Sym2 V) := {e,f}
  have hM : G.IsInducedMatching M := by
    constructor
    · intro g hg
      rcases (by simpa [M] using hg : g = e ∨ g = f) with rfl | rfl
      · exact G.mk_mem_support.mpr (hc 0 1 rfl)
      · exact G.mk_mem_support.mpr (hc 3 4 rfl)
    · intro a ha b hb hne hab
      have ha' : a = e ∨ a = f := by simpa [M] using ha
      have hb' : b = e ∨ b = f := by simpa [M] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact hne rfl
      · exact hno hab
      · exact hno (G.conflict_symm hab)
      · exact hne rfl
  have hcard : M.card = 2 := Finset.card_pair hef
  have hcontr := G.card_le_inducedMatchingNumber hM
  omega

/-- The degree-two upper bound in its original case-wise form. -/
theorem connected_degree_two : G.ConnectedDegreeTwoStatement := by
  intro hC5 hconn hD
  split
  · rename_i hk
    have hcard := G.one_matching_card_bound hC5 hconn hD.le hk
    have hdeg := G.two_mul_edgeCount_le_card_mul_maxDegree
    have hmul := Nat.mul_le_mul_right G.maxDegree hcard
    omega
  · exact G.connected_degree_two_bound hconn hD.le

end C5InducedMatchings.MultiGraph

namespace C5InducedMatchings.WeightedCycle

open MultiGraph

variable {n : ℕ} [NeZero n]

private theorem val_next (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have ho : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, ho]
  have hi := i.isLt
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have hs : i.val + 1 = n := by omega
    rw [hs, Nat.mod_self]

private theorem next_ne (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_next hn] at hv
  split at hv <;> omega

private theorem next_next_ne (hn : 3 ≤ n) (i : Fin n) : (i + 1) + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_next (by omega), val_next (by omega)] at hv
  split at hv <;> split at hv <;> omega

private theorem prev_ne_next (hn : 3 ≤ n) (i : Fin n) : i - 1 ≠ i + 1 := by
  intro h
  have he := congrArg (fun t : Fin n => t + 1) h
  exact next_next_ne hn i (by simpa only [sub_add_cancel] using he.symm)

private def weightOn (w : Fin n → ℕ) (i j : Fin n) : ℕ :=
  if i + 1 = j then w i else if j + 1 = i then w j else 0

private theorem weightOn_symm (hn : 3 ≤ n) (w : Fin n → ℕ) (i j : Fin n) :
    weightOn w i j = weightOn w j i := by
  by_cases ha : i + 1 = j <;> by_cases hb : j + 1 = i
  · exact (next_next_ne hn i (ha ▸ hb)).elim
  all_goals simp [weightOn, ha, hb]

/-- The weight indexed by i belongs to the edge from i to i+1 cyclically. -/
def withWeights (hn : 3 ≤ n) (w : Fin n → ℕ) : MultiGraph (Fin n) where
  weight := Sym2.lift ⟨weightOn w, weightOn_symm hn w⟩
  loopless i := by change weightOn w i i = 0; simp [weightOn, next_ne (by omega : 2 ≤ n)]

theorem adj_iff (hn : 3 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (i j : Fin n) :
    (withWeights hn w).Adj i j ↔ i + 1 = j ∨ j + 1 = i := by
  change 0 < weightOn w i j ↔ _
  by_cases ha : i + 1 = j <;> by_cases hb : j + 1 = i <;>
    simp [weightOn, ha, hb, hw]

theorem degree_eq (hn : 3 ≤ n) (w : Fin n → ℕ) (i : Fin n) :
    (withWeights hn w).degree i = w i + w (i - 1) := by
  change (∑ j : Fin n, weightOn w i j) = _
  have hterm (j : Fin n) : weightOn w i j =
      (if j = i + 1 then w i else 0) + (if j = i - 1 then w (i - 1) else 0) := by
    have he : j + 1 = i ↔ j = i - 1 := eq_sub_iff_add_eq.symm
    by_cases h₁ : j = i + 1
    · have h₂ : j ≠ i - 1 := fun h => prev_ne_next hn i (h.symm.trans h₁)
      simp only [weightOn, if_pos h₁.symm, if_pos h₁, if_neg h₂, Nat.add_zero]
    · by_cases h₂ : j = i - 1
      · subst j
        simp [weightOn, prev_ne_next hn i, Ne.symm (prev_ne_next hn i)]
      · simp only [weightOn, if_neg (Ne.symm h₁), if_neg h₁, if_neg (mt he.mp h₂),
          if_neg h₂, Nat.zero_add]
  simp_rw [hterm]
  rw [sum_add_distrib]
  simp

theorem supportDegree_eq (hn : 3 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (i : Fin n) :
    (withWeights hn w).supportDegree i = 2 := by
  have he : (withWeights hn w).neighbors i = {i - 1, i + 1} := by
    ext j
    rw [mem_neighbors, adj_iff hn w hw]
    have h : j + 1 = i ↔ j = i - 1 := eq_sub_iff_add_eq.symm
    simp [h, eq_comm, or_comm]
  rw [supportDegree, he, card_pair (prev_ne_next hn i)]

theorem maxSupportDegree_eq (hn : 3 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    (withWeights hn w).maxSupportDegree = 2 := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => (supportDegree_eq hn w hw x).le
  · rw [← supportDegree_eq hn w hw 0]
    exact (withWeights hn w).supportDegree_le_maxSupportDegree 0

theorem simpleSupport_eq (hn : 3 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    (withWeights hn w).simpleSupport = SimpleGraph.cycleGraph n := by
  ext i j
  rw [simpleSupport_adj, adj_iff hn w hw, SimpleGraph.cycleGraph_adj']
  have ho : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [← ho]
  simp only [Fin.val_inj, sub_eq_iff_eq_add]
  constructor
  · rintro (h | h)
    · exact Or.inr (by simpa only [add_comm] using h.symm)
    · exact Or.inl (by simpa only [add_comm] using h.symm)
  · rintro (h | h)
    · exact Or.inr (by simpa only [add_comm] using h.symm)
    · exact Or.inl (by simpa only [add_comm] using h.symm)

theorem connected (hn : 3 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    (withWeights hn w).simpleSupport.Connected := by
  rw [simpleSupport_eq hn w hw]
  cases n with
  | zero => omega
  | succ n => exact SimpleGraph.cycleGraph_connected (n := n)

/-- Five cyclically ordered distinct vertices would exhaust their two neighbors,
so they would be the entire vertex set of the connected cycle. -/
theorem noC5 (hn : 6 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    (withWeights (by omega : 3 ≤ n) w).NoC5 := by
  let G := withWeights (by omega : 3 ≤ n) w
  intro f hf hcycle
  have hdeg (i : Fin n) : G.supportDegree i = 2 := supportDegree_eq (by omega) w hw i
  have hconn : G.simpleSupport.Connected := connected (by omega) w hw
  have hclosed (i : Fin 5) (v : Fin n) (hv : G.Adj (f i) v) : ∃ j, f j = v := by
    have hp : G.Adj (f i) (f (i-1)) := G.adj_symm (by simpa using hcycle (i - 1))
    have hq : G.Adj (f i) (f (i+1)) := hcycle i
    have hne : f (i-1) ≠ f (i+1) :=
      fun h => prev_ne_next (n := 5) (by decide) i (hf h)
    obtain h | h := MultiGraph.eq_of_mem_card_le_two (hdeg (f i)).le
      (G.mem_neighbors.mpr hp) (G.mem_neighbors.mpr hq) (G.mem_neighbors.mpr hv) hne
    · exact ⟨i - 1, h.symm⟩
    · exact ⟨i + 1, h.symm⟩
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨p⟩ := hconn.preconnected (f 0) v
    have walkClosure {a b : Fin n} (p : G.simpleSupport.Walk a b) (ha : ∃ i, f i = a) :
        ∃ j, f j = b := by
      induction p with
      | nil => exact ha
      | @cons a b z hab p ih =>
        obtain ⟨i, rfl⟩ := ha
        exact ih (hclosed i b hab)
    exact walkClosure p ⟨0, rfl⟩
  have hle : n ≤ 5 := by simpa using Fintype.card_le_of_surjective f hsurj
  omega

/-- The low weight occurs at all even-indexed edges. At the wrap, the
two weights are either complementary or both the low weight. -/
def alternatingWeight (D : ℕ) (i : Fin n) : ℕ :=
  if i.val % 2 = 0 then D / 2 else D - D / 2

theorem alternatingWeight_pos (D : ℕ) (hD : 2 ≤ D) (i : Fin n) :
    0 < alternatingWeight D i := by
  unfold alternatingWeight
  split <;> omega

private theorem alternating_pair (hn : 3 ≤ n) (D : ℕ) (i : Fin n) :
    (i ≠ 0 → alternatingWeight D i + alternatingWeight D (i-1) = D) ∧
    (alternatingWeight D i + alternatingWeight D (i-1) ≤ D) ∧
    (D ≤ alternatingWeight D i + alternatingWeight D (i-1) + 1) := by
  have hsucc := val_next (by omega : 2 ≤ n) (i - 1)
  rw [sub_add_cancel] at hsucc
  by_cases hz : i = 0
  · subst i
    have ho : (0 : Fin n).val = 0 := rfl
    unfold alternatingWeight
    rw [ho]
    split <;> split <;> omega
  · have hi0 : i.val ≠ 0 := fun h => hz (Fin.ext h)
    have hprev : (i - 1).val + 1 = i.val := by
      split at hsucc <;> omega
    unfold alternatingWeight
    split <;> split <;> omega

theorem maxDegree_eq (hn : 3 ≤ n) (D : ℕ) :
    (withWeights hn (alternatingWeight D)).maxDegree = D := by
  let G := withWeights hn (alternatingWeight D)
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [degree_eq hn]
    exact (alternating_pair hn D i).2.1
  · have hnonzero : (1 : Fin n) ≠ 0 := by
      intro h
      have he : 1 % n = 0 := congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at he
      omega
    have h₁ := G.degree_le_maxDegree 1
    rw [degree_eq hn, (alternating_pair hn D 1).1 hnonzero] at h₁
    exact h₁

theorem edgeCount_eq (hn : 3 ≤ n) (D : ℕ) :
    (withWeights hn (alternatingWeight D)).edgeCount = n * D / 2 := by
  let G := withWeights hn (alternatingWeight D)
  have hsum : (∑ i : Fin n, G.degree i) = 2 * G.edgeCount := G.sum_degree_eq_two_mul_edgeCount
  have htop := G.two_mul_edgeCount_le_card_mul_maxDegree
  rw [maxDegree_eq hn D, Fintype.card_fin] at htop
  have hbottom : n * D ≤ 2 * G.edgeCount + 1 := by
    calc
      n * D = ∑ _i : Fin n, D := by simp
      _ ≤ ∑ i : Fin n, (G.degree i + if i = 0 then 1 else 0) := by
        apply sum_le_sum
        intro i _
        rw [degree_eq hn]
        by_cases hi : i = 0
        · simpa only [if_pos hi] using (alternating_pair hn D i).2.2
        · simp only [if_neg hi, Nat.add_zero, (alternating_pair hn D i).1 hi, le_refl]
      _ = 2 * G.edgeCount + 1 := by rw [sum_add_distrib, hsum]; simp
  change G.edgeCount = n * D / 2
  omega

private def offset (a : ℕ) : Fin n :=
  ⟨a % n, Nat.mod_lt _ (NeZero.pos n)⟩

private theorem offset_zero : offset (n := n) 0 = 0 := rfl
private theorem offset_one : offset (n := n) 1 = 1 := rfl
private theorem offset_two : offset (n := n) 2 = 2 := rfl

private theorem fin_one_add_one : (1 : Fin n) + 1 = 2 := by
  apply Fin.ext
  change (1 % n + 1 % n) % n = 2 % n
  exact (Nat.add_mod 1 1 n).symm

private theorem nearby_of_offsets {a b : Fin n} {r s : Fin 3}
    (h : a + offset r.val = b + offset s.val) :
    a = b ∨ a + 1 = b ∨ b + 1 = a ∨ a + 2 = b ∨ b + 2 = a := by
  have hr : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by have := r.isLt; omega
  have hs : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by have := s.isLt; omega
  rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;> rw [hr, hs] at h
  all_goals simp only [offset_zero, offset_one, offset_two, add_zero] at h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (add_right_cancel h)
  · have he : a + 1 = (b + 1) + 1 := by simpa only [add_assoc, fin_one_add_one] using h
    exact Or.inr (Or.inr (Or.inl (add_right_cancel he).symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have he : (a + 1) + 1 = b + 1 := by simpa only [add_assoc, fin_one_add_one] using h
    exact Or.inr (Or.inl (add_right_cancel he))
  · exact Or.inl (add_right_cancel h)

/-- Packing three cyclic vertices after each selected start gives the upper
bound on the size of an induced matching in a cycle. -/
theorem inducedMatchingNumber_eq (hn : 3 ≤ n) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    (withWeights hn w).inducedMatchingNumber = n / 3 := by
  let G := withWeights hn w
  apply le_antisymm
  · apply Finset.sup_le
    intro M hM0
    have hM := G.mem_inducedMatchings.mp hM0
    have starts {e : Sym2 (Fin n)} (hm : e ∈ M) : ∃ i : Fin n, e = s(i, i + 1) := by
      induction e using Sym2.inductionOn with
      | _ a b =>
        have h := (adj_iff hn w hw a b).mp (G.mk_mem_support.mp (hM.1 hm))
        rcases h with h | h
        · exact ⟨a, by rw [h]⟩
        · exact ⟨b, by rw [h, Sym2.eq_swap]⟩
    classical
    let start (e : M) : Fin n := Classical.choose (starts e.property)
    have heq (e : M) : e.val = s(start e, start e + 1) := Classical.choose_spec (starts e.property)
    have hconf₁ (e f : M) (h : start e + 1 = start f) : G.Conflict e.val f.val :=
      ⟨start e + 1, by rw [heq e]; simp, start f, by rw [heq f]; simp, Or.inl h⟩
    have hconf₂ (e f : M) (h : start e + 2 = start f) : G.Conflict e.val f.val := by
      refine ⟨start e + 1, by rw [heq e]; simp, start f, by rw [heq f]; simp, Or.inr ?_⟩
      exact (adj_iff hn w hw _ _).mpr (Or.inl (by simpa only [add_assoc, fin_one_add_one] using h))
    let assign (p : M × Fin 3) : Fin n := start p.1 + offset p.2.val
    have hinj : Function.Injective assign := by
      intro ⟨e,r⟩ ⟨f,s⟩ h
      have h' : start e + offset r.val = start f + offset s.val := h
      have he : e.val = f.val := by
        by_contra hne
        have hnot := hM.2 e.property f.property hne
        rcases nearby_of_offsets h' with hs | hs | hs | hs | hs
        · exact hne (by rw [heq e, heq f, hs])
        · exact hnot (hconf₁ e f hs)
        · exact hnot (G.conflict_symm (hconf₁ f e hs))
        · exact hnot (hconf₂ e f hs)
        · exact hnot (G.conflict_symm (hconf₂ f e hs))
      have hp : e = f := Subtype.ext he
      have hs : offset (n := n) r.val = offset s.val :=
        add_left_cancel (by simpa only [hp] using h')
      have hrn : r.val < n := by have := r.isLt; omega
      have hsn : s.val < n := by have := s.isLt; omega
      have hval : r.val = s.val := by
        simpa only [offset, Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hsn] using
          congrArg Fin.val hs
      exact Prod.ext hp (Fin.ext hval)
    have hbound : M.card * 3 ≤ n := by
      simpa using Fintype.card_le_of_injective assign hinj
    omega
  · apply G.div_three_le_inducedMatchingNumber_of_order (Function.Embedding.refl (Fin n))
    · intro i j h
      change G.Adj i j
      apply (adj_iff hn w hw i j).mpr
      left
      apply Fin.ext
      rw [val_next (by omega : 2 ≤ n), if_pos (h ▸ j.isLt)]
      exact h
    · intro i j h
      change G.Adj i j at h
      have hip := i.isLt
      have hjp := j.isLt
      have chart {i j : Fin n} (h : i + 1 = j) :
          i.val + 1 = j.val ∨ j.val = 0 ∧ i.val + 1 = n := by
        have he := congrArg Fin.val h
        rw [val_next (by omega : 2 ≤ n)] at he
        have hi := i.isLt
        split at he <;> omega
      obtain h | h := (adj_iff hn w hw i j).mp h
      · obtain hs | hs := chart h
        · exact Or.inl hs
        · exact Or.inr (Or.inr (Or.inr hs))
      · obtain hs | hs := chart h
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr (Or.inl hs))

/-- For each k at least two, the cycle of length 3k+2 attains the connected bound. -/
theorem attains_connected_degree_two_bound {D k : ℕ} (hD : 2 ≤ D) (hk : 2 ≤ k) :
    ∃ G : MultiGraph (Fin (3 * k + 2)), G.NoC5 ∧ G.simpleSupport.Connected ∧
      G.maxSupportDegree = 2 ∧ G.maxDegree = D ∧ G.inducedMatchingNumber = k ∧
      G.edgeCount = D * (3 * k + 2) / 2 := by
  let : NeZero (3 * k + 2) := ⟨by omega⟩
  let w : Fin (3 * k + 2) → ℕ := alternatingWeight D
  have hn : 3 ≤ 3 * k + 2 := by omega
  let G := withWeights hn w
  have hw : ∀ i, 0 < w i := alternatingWeight_pos D hD
  refine ⟨G, noC5 (by omega) w hw, connected hn w hw, maxSupportDegree_eq hn w hw,
    maxDegree_eq hn D, ?_, ?_⟩
  · rw [inducedMatchingNumber_eq hn w hw]
    omega
  · rw [edgeCount_eq hn D, Nat.mul_comm]

theorem attains_connected_degree_two_bound_one {D : ℕ} (hD : 2 ≤ D) :
    ∃ G : MultiGraph (Fin 4), G.NoC5 ∧ G.simpleSupport.Connected ∧
      G.maxSupportDegree = 2 ∧ G.maxDegree = D ∧ G.inducedMatchingNumber = 1 ∧
      G.edgeCount = 2 * D := by
  let w : Fin 4 → ℕ := alternatingWeight D
  let G := withWeights (by decide) w
  have hw : ∀ i, 0 < w i := alternatingWeight_pos D hD
  refine ⟨G, ?_, connected (by decide) w hw, maxSupportDegree_eq (by decide) w hw,
    maxDegree_eq (by decide) D, inducedMatchingNumber_eq (by decide) w hw, ?_⟩
  · intro f hf _
    have hle : 5 ≤ 4 := by simpa using Fintype.card_le_of_injective f hf
    omega
  · rw [edgeCount_eq (by decide) D]
    omega

end C5InducedMatchings.WeightedCycle
