import C5InducedMatchings.EqualityBlocks
import C5InducedMatchings.Contract

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : MultiGraph V} {D S : ℕ}

set_option linter.unusedSectionVars false

/-- A walk starting in a neighbor-closed set stays in the set. -/
theorem walk_target_mem_of_adj_closed {W : Finset V}
    (closed : ∀ a ∈ W, ∀ b, G.Adj a b → b ∈ W)
    {x y : V} (w : G.simpleSupport.Walk x y) (hx : x ∈ W) : y ∈ W := by
  induction w with
  | nil => exact hx
  | cons adj _ ih => exact ih (closed _ hx _ adj)

theorem isComponentOn_of_closed {W : Finset V} (hne : W.Nonempty)
    (closed : ∀ a ∈ W, ∀ b, G.Adj a b → b ∈ W)
    (connected : ∀ x ∈ W, ∀ y ∈ W, G.simpleSupport.Reachable x y) :
    G.IsComponentOn W := by
  obtain ⟨r, hr⟩ := hne
  exact ⟨r, hr, fun x => ⟨connected r hr x, fun ⟨w⟩ => walk_target_mem_of_adj_closed closed w hr⟩⟩

theorem isComponentOn_closed {W : Finset V} (hW : G.IsComponentOn W)
    {x y : V} (hx : x ∈ W) (adj : G.Adj x y) : y ∈ W := by
  obtain ⟨r, _, h⟩ := hW
  exact (h y).mpr (((h x).mp hx).trans (SimpleGraph.Adj.reachable
    (show G.simpleSupport.Adj x y from adj)))

namespace ZeroBlock

variable (B : ZeroBlock G D S)

theorem reachable_root {x : V} (hx : x ∈ B.vertices) :
    G.simpleSupport.Reachable x (B.root false) := by
  have lift {a b : V} (h : G.Adj a b) : G.simpleSupport.Reachable a b :=
    SimpleGraph.Adj.reachable (show G.simpleSupport.Adj a b from h)
  obtain ⟨s, hs⟩ := B.exists_side hx
  cases s
  · exact (lift (G.adj_symm ((B.root_nb true x).mpr hs))).trans (lift (B.root_adj true))
  · exact lift (G.adj_symm ((B.root_nb false x).mpr hs))

theorem component_if_no_outside
    (h : ∀ x ∈ B.vertices, ∀ y, G.Adj x y → y ∈ B.vertices) :
    G.IsComponentOn B.vertices := by
  refine isComponentOn_of_closed ⟨_, B.mem_vertices (B.root_mem false)⟩ h ?_
  intro x hx y hy
  exact (B.reachable_root hx).trans (B.reachable_root hy).symm

theorem regular_vertices {x : V} (hx : x ∈ B.vertices) : G.degree x = D := by
  obtain ⟨b, hb⟩ := B.exists_side hx
  exact B.regular b x hb

theorem equalityComponent_if_no_outside
    (h : ∀ x ∈ B.vertices, ∀ y, G.Adj x y → y ∈ B.vertices) :
    G.EqualityComponent D S B.vertices := by
  refine ⟨B.component_if_no_outside h, fun _ hx => B.regular_vertices hx, Or.inl ?_⟩
  exact ⟨B.side false, B.side true, B.disjoint, rfl, B.side_card false, B.side_card true,
    fun _ hx _ hy => B.side_indep false hx hy, fun _ hx _ hy => B.side_indep true hx hy,
    fun _ hx _ hy => B.nested false hx hy, fun _ hx _ hy => B.nested true hx hy⟩

private def portion (b d : Bool) : Finset V :=
  if d then B.deficient b else B.side b \ B.deficient b

private theorem mem_portion {b d : Bool} {x : V} :
    x ∈ B.portion b d ↔ x ∈ B.side b ∧ (x ∈ B.deficient b ↔ d = true) := by
  cases d
  · simp [portion]
  · constructor
    · intro h
      have hx : x ∈ B.deficient b := h
      exact ⟨(B.mem_deficient.mp hx).1, by simp [hx]⟩
    · rintro ⟨_, h⟩
      exact h.mpr rfl

private theorem portion_nonempty (b d : Bool) (h : (B.deficient b).Nonempty) :
    (B.portion b d).Nonempty := by
  cases d
  · have missing_empty : B.missing b (B.root b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (B.mem_missing.mp hx).2 ((B.root_nb _ _).mpr (B.mem_missing.mp hx).1)
    have not_def : B.root b ∉ B.deficient b := by
      intro hx
      simpa [missing_empty] using (B.mem_deficient.mp hx).2
    exact ⟨B.root b, B.mem_portion.mpr ⟨B.root_mem b, by simp [not_def]⟩⟩
  · exact h

private theorem eq_of_mem_sides {b c : Bool} {x : V} (hb : x ∈ B.side b) (hc : x ∈ B.side c) :
    b = c := by
  cases b <;> cases c
  · rfl
  · exact (B.side_ne hb hc rfl).elim
  · exact (B.side_ne hb hc rfl).elim
  · rfl

private theorem eq_of_mem_portions {b c d e : Bool} {x : V}
    (h₁ : x ∈ B.portion b d) (h₂ : x ∈ B.portion c e) : b = c ∧ d = e := by
  obtain ⟨bmem, defb⟩ := B.mem_portion.mp h₁
  obtain ⟨cmem, defc⟩ := B.mem_portion.mp h₂
  have eq := B.eq_of_mem_sides bmem cmem
  subst c
  exact ⟨rfl, Bool.eq_iff_iff.mpr (defb.symm.trans defc)⟩

private theorem adj_within
    (hm : ∀ b x, x ∈ B.side b →
      B.missing b x = (if x ∈ B.deficient b then B.deficient (!b) else ∅))
    {b c d e : Bool} {x y : V} (hx : x ∈ B.portion b d) (hy : y ∈ B.portion c e) :
    G.Adj x y ↔ b ≠ c ∧ (d = false ∨ e = false) := by
  obtain ⟨hx, defX⟩ := B.mem_portion.mp hx
  obtain ⟨hy, defY⟩ := B.mem_portion.mp hy
  by_cases same : b = c
  · subst c
    simp [B.side_indep b hx hy]
  · have bc : c = !b := by cases c <;> cases b <;> simp at same ⊢
    subst c
    have hm := hm b x hx
    have absent : ¬ G.Adj x y ↔ d = true ∧ e = true := by
      rw [← (show y ∈ B.missing b x ↔ ¬ G.Adj x y by simp [hy]), hm]
      by_cases hd : x ∈ B.deficient b
      · simp [hd, ← defX, ← defY]
      · simp [hd, ← defX]
    cases d <;> cases e <;> simp_all

private theorem adj_across {A B : ZeroBlock G D S} {i j : Bool}
    (hAB : Disjoint A.vertices B.vertices) (h : Paired A B i j)
    {b c d e : Bool} {x y : V} (hx : x ∈ A.portion b d) (hy : y ∈ B.portion c e) :
    G.Adj x y ↔ c = corresponding i j b ∧ d = true ∧ e = true := by
  obtain ⟨hx, defX⟩ := A.mem_portion.mp hx
  obtain ⟨hy, defY⟩ := B.mem_portion.mp hy
  have out : y ∉ A.vertices := fun h => Finset.disjoint_left.mp hAB h (B.mem_vertices hy)
  rw [← (show y ∈ A.outside x ↔ G.Adj x y by simp [out]), (h.neighborsA b x hx).2.1]
  have read {z : Bool} : y ∈ B.deficient z ↔ c = z ∧ e = true := by
    constructor
    · intro hm
      have eq := B.eq_of_mem_sides hy (B.mem_deficient.mp hm).1
      exact ⟨eq, defY.mp (eq.symm ▸ hm)⟩
    · rintro ⟨eq, he⟩
      exact eq ▸ defY.mpr he
  by_cases hd : x ∈ A.deficient b
  · simp [hd, read, ← defX]
  · simp [hd, ← defX]

private def orient (i b : Bool) : Bool := if b then !i else i

private theorem orient_eq (i b c : Bool) : orient i b = orient i c ↔ b = c := by
  cases i <;> cases b <;> cases c <;> decide

private theorem orient_orient (i b : Bool) : orient i (orient i b) = b := by
  cases i <;> cases b <;> decide

private theorem correspond_orient (i j b : Bool) :
    corresponding i j (orient i b) = orient j b := by
  cases b <;> simp [orient]

private abbrev Cell := Bool × Bool × Bool

private def cellPart (A B : ZeroBlock G D S) (i j : Bool) (p : Cell) : Finset V :=
  if p.1 then B.portion (orient j p.2.1) p.2.2 else A.portion (orient i p.2.1) p.2.2

private def cellAdjacent (a b : Cell) : Prop :=
  if a.1 = b.1 then a.2.1 ≠ b.2.1 ∧ (a.2.2 = false ∨ b.2.2 = false)
  else a.2.1 = b.2.1 ∧ a.2.2 = true ∧ b.2.2 = true

private instance cellAdjacent_decidable (a b : Cell) : Decidable (cellAdjacent a b) := by
  unfold cellAdjacent
  infer_instance

private theorem adj_cellPart {A B : ZeroBlock G D S} {i j : Bool}
    (hAB : Disjoint A.vertices B.vertices) (h : Paired A B i j)
    {a b : Cell} {x y : V} (hx : x ∈ cellPart A B i j a) (hy : y ∈ cellPart A B i j b) :
    G.Adj x y ↔ cellAdjacent a b := by
  rcases a with ⟨a, s, d⟩
  rcases b with ⟨b, t, e⟩
  cases a <;> cases b
  · change x ∈ A.portion (orient i s) d at hx
    change y ∈ A.portion (orient i t) e at hy
    change G.Adj x y ↔ s ≠ t ∧ (d = false ∨ e = false)
    simpa only [ne_eq, orient_eq] using A.adj_within (fun b x hx => (h.neighborsA b x hx).1) hx hy
  · change x ∈ A.portion (orient i s) d at hx
    change y ∈ B.portion (orient j t) e at hy
    change G.Adj x y ↔ s = t ∧ d = true ∧ e = true
    simpa only [correspond_orient, orient_eq, eq_comm] using adj_across hAB h hx hy
  · change x ∈ B.portion (orient j s) d at hx
    change y ∈ A.portion (orient i t) e at hy
    change G.Adj x y ↔ s = t ∧ d = true ∧ e = true
    have read : G.Adj y x ↔
        orient j s = corresponding i j (orient i t) ∧ e = true ∧ d = true := by
      exact adj_across hAB h hy hx
    rw [correspond_orient, orient_eq] at read
    exact ⟨fun hxy => let h' := read.mp (G.adj_symm hxy); ⟨h'.1, h'.2.2, h'.2.1⟩,
      fun ⟨hst, hd, he⟩ => G.adj_symm (read.mpr ⟨hst, he, hd⟩)⟩
  · change x ∈ B.portion (orient j s) d at hx
    change y ∈ B.portion (orient j t) e at hy
    change G.Adj x y ↔ s ≠ t ∧ (d = false ∨ e = false)
    simpa only [ne_eq, orient_eq] using B.adj_within (fun b x hx => (h.neighborsB b x hx).1) hx hy

private theorem cellPart_nonempty {A B : ZeroBlock G D S} {i j : Bool}
    (h : Paired A B i j) (p : Cell) : (cellPart A B i j p).Nonempty := by
  rcases p with ⟨b, s, d⟩
  cases b
  · exact A.portion_nonempty _ _ (h.nonemptyA _)
  · exact B.portion_nonempty _ _ (h.nonemptyB _)

private theorem cellPart_eq_of_common {A B : ZeroBlock G D S} {i j : Bool}
    (hAB : Disjoint A.vertices B.vertices) {a b : Cell} {x : V}
    (hx : x ∈ cellPart A B i j a) (hy : x ∈ cellPart A B i j b) : a = b := by
  rcases a with ⟨a, s, d⟩
  rcases b with ⟨b, t, e⟩
  cases a <;> cases b
  · obtain ⟨hst, hde⟩ := A.eq_of_mem_portions hx hy
    exact congrArg₂ (fun s d => (false, s, d)) ((orient_eq i _ _).mp hst) hde
  · exact (Finset.disjoint_left.mp hAB (A.mem_vertices (A.mem_portion.mp hx).1)
      (B.mem_vertices (B.mem_portion.mp hy).1)).elim
  · exact (Finset.disjoint_left.mp hAB (A.mem_vertices (A.mem_portion.mp hy).1)
      (B.mem_vertices (B.mem_portion.mp hx).1)).elim
  · obtain ⟨hst, hde⟩ := B.eq_of_mem_portions hx hy
    exact congrArg₂ (fun s d => (true, s, d)) ((orient_eq j _ _).mp hst) hde

private theorem cellPart_covers (A B : ZeroBlock G D S) (i j : Bool) (x : V) :
    x ∈ A.vertices ∪ B.vertices ↔ ∃ p, x ∈ cellPart A B i j p := by
  constructor
  · intro hok
    rcases mem_union.mp hok with ha | hb
    · obtain ⟨s, hs⟩ := A.exists_side ha
      refine ⟨(false, orient i s, decide (x ∈ A.deficient s)), ?_⟩
      change x ∈ A.portion (orient i (orient i s)) _
      rw [orient_orient]
      exact A.mem_portion.mpr ⟨hs, by simp⟩
    · obtain ⟨s, hs⟩ := B.exists_side hb
      refine ⟨(true, orient j s, decide (x ∈ B.deficient s)), ?_⟩
      change x ∈ B.portion (orient j (orient j s)) _
      rw [orient_orient]
      exact B.mem_portion.mpr ⟨hs, by simp⟩
  · rintro ⟨⟨b, s, d⟩, h⟩
    cases b
    · exact mem_union_left _ (A.mem_vertices (A.mem_portion.mp h).1)
    · exact mem_union_right _ (B.mem_vertices (B.mem_portion.mp h).1)

private def cycleCell (k : Fin 8) : Cell :=
  ![(false,false,false), (false,true,true), (true,true,true), (true,false,false),
    (true,true,false), (true,false,true), (false,false,true), (false,true,false)] k

private theorem cycleCell_injective : Function.Injective cycleCell := by decide +kernel

private theorem cycleCell_surjective : Function.Surjective cycleCell := by decide +kernel

private theorem cycleCell_adj (a b : Fin 8) :
    cellAdjacent (cycleCell a) (cycleCell b) ↔ a + 1 = b ∨ b + 1 = a := by
  revert a b
  decide +kernel

private theorem closed_one_side {A B : ZeroBlock G D S} {i j : Bool}
    (h : Paired A B i j) {x y : V} (hx : x ∈ A.vertices) (adj : G.Adj x y) :
    y ∈ A.vertices ∪ B.vertices := by
  by_cases hy : y ∈ A.vertices
  · exact mem_union_left _ hy
  · obtain ⟨b, hx⟩ := A.exists_side hx
    have ho := A.mem_outside.mpr ⟨adj, hy⟩
    rw [(h.neighborsA b x hx).2.1] at ho
    split at ho
    · exact mem_union_right _ (B.mem_vertices (B.mem_deficient.mp ho).1)
    · exact (notMem_empty y ho).elim

theorem Paired.closed_union {A B : ZeroBlock G D S} {i j : Bool}
    (h : Paired A B i j) : ∀ x ∈ A.vertices ∪ B.vertices, ∀ y, G.Adj x y →
      y ∈ A.vertices ∪ B.vertices := by
  intro x hx y adj
  rcases mem_union.mp hx with ha | hb
  · exact closed_one_side h ha adj
  · have hr : Paired B A j i := ⟨h.nonemptyB, h.nonemptyA, h.neighborsB, h.neighborsA⟩
    simpa only [union_comm] using closed_one_side hr hb adj

theorem Paired.blowup {A B : ZeroBlock G D S} {i j : Bool}
    (hAB : Disjoint A.vertices B.vertices) (h : Paired A B i j) :
    G.C8BlowupOn S (A.vertices ∪ B.vertices) := by
  let parts : Fin 8 → Finset V := fun k => cellPart A B i j (cycleCell k)
  refine ⟨parts, fun k => cellPart_nonempty h _, ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    exact Finset.disjoint_left.mpr fun x hx hy =>
      hkl (cycleCell_injective (cellPart_eq_of_common hAB hx hy))
  · intro x
    rw [cellPart_covers A B i j]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨k, rfl⟩ := cycleCell_surjective p
      exact ⟨k, hp⟩
    · rintro ⟨k, hk⟩
      exact ⟨cycleCell k, hk⟩
  · intro k l x hx y hy
    exact (adj_cellPart hAB h hx hy).trans (cycleCell_adj k l)
  · intro x hx
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨b, hb⟩ := A.exists_side ha
      exact (h.neighborsA b x hb).2.2
    · obtain ⟨b, hb⟩ := B.exists_side hb
      exact (h.neighborsB b x hb).2.2

/-- A cross edge between paired blocks makes their union one whole regular
component, with support exactly a nonempty blow-up of the eight-cycle. -/
theorem Paired.toEqualityComponent {A B : ZeroBlock G D S} {i j : Bool}
    (hAB : Disjoint A.vertices B.vertices) (h : Paired A B i j)
    {x y : V} (hx : x ∈ A.vertices) (hy : y ∈ B.vertices) (adj : G.Adj x y) :
    G.EqualityComponent D S (A.vertices ∪ B.vertices) := by
  have path : G.simpleSupport.Reachable (A.root false) (B.root false) :=
    (A.reachable_root hx).symm.trans ((SimpleGraph.Adj.reachable
      (show G.simpleSupport.Adj x y from adj)).trans (B.reachable_root hy))
  have toRoot {v : V} (hv : v ∈ A.vertices ∪ B.vertices) :
      G.simpleSupport.Reachable v (A.root false) := by
    rcases mem_union.mp hv with ha | hb
    · exact A.reachable_root ha
    · exact (B.reachable_root hb).trans path.symm
  refine ⟨isComponentOn_of_closed ⟨x, mem_union_left _ hx⟩ h.closed_union ?_, ?_,
    Or.inr (h.blowup hAB)⟩
  · intro a ha b hb
    exact (toRoot ha).trans (toRoot hb).symm
  · intro z hz
    rcases mem_union.mp hz with ha | hb
    · exact A.regular_vertices ha
    · exact B.regular_vertices hb

end ZeroBlock

end C5InducedMatchings.MultiGraph
