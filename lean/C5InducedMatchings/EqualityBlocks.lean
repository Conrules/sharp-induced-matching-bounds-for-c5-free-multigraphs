import C5InducedMatchings.Selection
import C5InducedMatchings.Structural

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : MultiGraph V} {D S : ℕ}

set_option linter.unusedSectionVars false

/-- A regular chain block equipped with its two dominating vertices. The
dominating vertices have their entire support neighborhoods inside the block. -/
structure ZeroBlock (G : MultiGraph V) (D S : ℕ) where
  side : Bool → Finset V
  root : Bool → V
  root_mem : ∀ b, root b ∈ side b
  side_card : ∀ b, (side b).card = S
  disjoint : Disjoint (side false) (side true)
  side_indep : ∀ b ⦃u v⦄, u ∈ side b → v ∈ side b → ¬ G.Adj u v
  root_nb : ∀ b v, G.Adj (root b) v ↔ v ∈ side (!b)
  nested : ∀ b ⦃x y⦄, x ∈ side b → y ∈ side b →
    (∀ z ∈ side (!b), G.Adj x z → G.Adj y z) ∨
    (∀ z ∈ side (!b), G.Adj y z → G.Adj x z)
  regular : ∀ b v, v ∈ side b → G.degree v = D

namespace ZeroBlock

variable (B : ZeroBlock G D S)

def vertices : Finset V := B.side false ∪ B.side true

def edge : Sym2 V := s(B.root false,B.root true)

def PrivateTo (M : Finset (Sym2 V)) : Prop :=
  B.edge ∈ M ∧ ∀ x ∈ B.vertices, ∀ e ∈ M, e ≠ B.edge → ∀ z ∈ e, x ≠ z ∧ ¬ G.Adj x z

theorem mem_vertices {x : V} {b : Bool} (hx : x ∈ B.side b) : x ∈ B.vertices := by
  cases b
  · exact mem_union_left _ hx
  · exact mem_union_right _ hx

theorem exists_side {x : V} (hx : x ∈ B.vertices) : ∃ b, x ∈ B.side b := by
  rcases mem_union.mp hx with hx | hx
  · exact ⟨false, hx⟩
  · exact ⟨true, hx⟩

theorem side_disjoint (b : Bool) : Disjoint (B.side b) (B.side (!b)) := by
  cases b
  · exact B.disjoint
  · exact B.disjoint.symm

theorem side_ne {b : Bool} {x y : V} (hx : x ∈ B.side b) (hy : y ∈ B.side (!b)) : x ≠ y := by
  intro eq
  exact Finset.disjoint_left.mp (B.side_disjoint b) hx (eq.symm ▸ hy)

theorem root_adj (b : Bool) : G.Adj (B.root b) (B.root (!b)) :=
  (B.root_nb _ _).mpr (B.root_mem _)

theorem root_no_out {z : V} (hz : z ∉ B.vertices) (b : Bool) : ¬ G.Adj (B.root b) z :=
  fun adj => hz (B.mem_vertices ((B.root_nb _ _).mp adj))

theorem ne_root_of_out_adj {x z : V} (hz : z ∉ B.vertices) (adj : G.Adj x z) (b : Bool) :
    x ≠ B.root b :=
  fun eq => B.root_no_out hz b (eq ▸ adj)

/-- An outside vertex cannot touch both sides: the two dominating vertices
complete an ordinary five-cycle. -/
theorem no_two_sides (hG : G.NoC5) {b : Bool} {x a a' : V} (hx : x ∉ B.vertices)
    (ha : a ∈ B.side b) (ha' : a' ∈ B.side (!b))
    (hxa : G.Adj x a) (hxa' : G.Adj x a') : False := by
  have abr : G.Adj a (B.root (!b)) := G.adj_symm ((B.root_nb _ _).mpr (by simpa using ha))
  have bra : G.Adj (B.root b) a' := (B.root_nb _ _).mpr ha'
  have near_root (c : Bool) : x ≠ B.root c := fun e => hx (e.symm ▸ B.mem_vertices (B.root_mem c))
  exact G.noC5_five hG hxa abr (G.adj_symm (B.root_adj b)) bra (G.adj_symm hxa')
    (near_root (!b)) (near_root b) (B.ne_root_of_out_adj hx (G.adj_symm hxa) b)
    (B.side_ne ha ha') (Ne.symm (B.ne_root_of_out_adj hx (G.adj_symm hxa') (!b)))

/-- Vertices on the opposite side that are missing from a neighborhood. -/
def missing (b : Bool) (x : V) : Finset V := (B.side (!b)).filter fun y => ¬ G.Adj x y

/-- Vertices on one side with an incomplete neighborhood in the block. -/
def deficient (b : Bool) : Finset V := (B.side b).filter fun x => (B.missing b x).Nonempty

@[simp] theorem mem_missing {b : Bool} {x y : V} :
    y ∈ B.missing b x ↔ y ∈ B.side (!b) ∧ ¬ G.Adj x y :=
  mem_filter

@[simp] theorem mem_deficient {b : Bool} {x : V} :
    x ∈ B.deficient b ↔ x ∈ B.side b ∧ (B.missing b x).Nonempty :=
  mem_filter

theorem missing_subset_deficient {b : Bool} {x : V} (hx : x ∈ B.side b) :
    B.missing b x ⊆ B.deficient (!b) := by
  intro y hy
  obtain ⟨hside, hmiss⟩ := B.mem_missing.mp hy
  refine B.mem_deficient.mpr ⟨hside, x, B.mem_missing.mpr ⟨by simpa using hx, ?_⟩⟩
  exact fun hyx => hmiss (G.adj_symm hyx)

theorem missing_nested {b : Bool} {x y : V} (hx : x ∈ B.side b) (hy : y ∈ B.side b) :
    B.missing b x ⊆ B.missing b y ∨ B.missing b y ⊆ B.missing b x := by
  rcases B.nested b hx hy with h | h
  · exact Or.inr fun z hz => B.mem_missing.mpr
      ⟨(B.mem_missing.mp hz).1, fun he => (B.mem_missing.mp hz).2 (h z (B.mem_missing.mp hz).1 he)⟩
  · exact Or.inl fun z hz => B.mem_missing.mpr
      ⟨(B.mem_missing.mp hz).1, fun he => (B.mem_missing.mp hz).2 (h z (B.mem_missing.mp hz).1 he)⟩

theorem missing_inter_nonempty {b : Bool} {x y : V}
    (hx : x ∈ B.deficient b) (hy : y ∈ B.deficient b) :
    ∃ z, z ∈ B.missing b x ∧ z ∈ B.missing b y := by
  obtain ⟨hx, x', hx'⟩ := B.mem_deficient.mp hx
  obtain ⟨hy, y', hy'⟩ := B.mem_deficient.mp hy
  rcases B.missing_nested hx hy with h | h
  · exact ⟨x', hx', h hx'⟩
  · exact ⟨y', h hy', hy'⟩

private theorem disjoint_vertices_ne {A B : ZeroBlock G D S} (hAB : Disjoint A.vertices B.vertices)
    {x y : V} (hx : x ∈ A.vertices) (hy : y ∈ B.vertices) : x ≠ y := by
  intro eq
  exact Finset.disjoint_left.mp hAB hx (eq.symm ▸ hy)

private theorem edge_ne_of_disjoint {A B : ZeroBlock G D S} (hAB : Disjoint A.vertices B.vertices) :
    A.edge ≠ B.edge := by
  intro eq
  have h : A.root false ∈ B.edge := by
    rw [← eq]
    simp [edge]
  have hb : A.root false ∈ B.vertices := by
    rcases Sym2.mem_iff.mp h with h | h
    · exact h.symm ▸ B.mem_vertices (B.root_mem false)
    · exact h.symm ▸ B.mem_vertices (B.root_mem true)
  exact Finset.disjoint_left.mp hAB (A.mem_vertices (A.root_mem false)) hb

private theorem compatible_with_remainder {A B : ZeroBlock G D S} {M : Finset (Sym2 V)}
    (hA : A.PrivateTo M) (hB : B.PrivateTo M) {e f : Sym2 V} (hf : f ∈ M)
    (hfA : f ≠ A.edge) (hfB : f ≠ B.edge)
    (he : ∀ v ∈ e, v ∈ A.vertices ∨ v ∈ B.vertices) : ¬ G.Conflict e f := by
  rintro ⟨v, hv, z, hz, h⟩
  rcases he v hv with hv | hv
  · obtain ⟨hne, hno⟩ := hA.2 v hv f hf hfA z hz
    exact h.elim hne hno
  · obtain ⟨hne, hno⟩ := hB.2 v hv f hf hfB z hz
    exact h.elim hne hno

private theorem not_three_replacement {A B : ZeroBlock G D S} {M T : Finset (Sym2 V)}
    (hM : G.OptimalMatching M) (hA : A.PrivateTo M) (hB : B.PrivateTo M)
    (hAB : Disjoint A.vertices B.vertices) (hT : G.IsInducedMatching T) (cardT : T.card = 3)
    (ht : ∀ e ∈ T, ∀ v ∈ e, v ∈ A.vertices ∨ v ∈ B.vertices) : False := by
  let residual := (M.erase A.edge).erase B.edge
  have hsubset : residual ⊆ M := (erase_subset _ _).trans (erase_subset _ _)
  have compatible : ∀ e ∈ residual, ∀ f ∈ T, ¬ G.Conflict e f := by
    intro e he f hf con
    exact compatible_with_remainder hA hB (hsubset he)
      (ne_of_mem_erase (mem_of_mem_erase he)) (ne_of_mem_erase he) (ht f hf) (G.conflict_symm con)
  have hj := G.induced_union (G.induced_subset hM.induced hsubset) hT compatible
  have hd : Disjoint residual T :=
    Finset.disjoint_left.mpr fun e he hf => compatible e he e hf (G.conflict_self e)
  have hc := G.card_le_inducedMatchingNumber hj
  have memB : B.edge ∈ M.erase A.edge :=
    mem_erase.mpr ⟨(edge_ne_of_disjoint hAB).symm, hB.1⟩
  have positive : 0 < (M.erase A.edge).card := card_pos.mpr ⟨_, memB⟩
  rw [card_union_of_disjoint hd, cardT, ← hM.maximum] at hc
  dsimp [residual] at hc
  rw [card_erase_of_mem memB, card_erase_of_mem hA.1] at hc
  rw [card_erase_of_mem hA.1] at positive
  omega

/-- Missing opposite-side neighbors of the endpoints of a cross edge
must themselves be adjacent, as otherwise three edges replace two. -/
theorem cross_forces_opposite {A B : ZeroBlock G D S} {M : Finset (Sym2 V)}
    (hG : G.NoC5) (hM : G.OptimalMatching M) (hA : A.PrivateTo M) (hB : B.PrivateTo M)
    (hAB : Disjoint A.vertices B.vertices) {i j : Bool} {x y x' y' : V}
    (hx : x ∈ A.side i) (hy : y ∈ B.side j) (cross : G.Adj x y)
    (hx' : x' ∈ A.missing i x) (hy' : y' ∈ B.missing j y) : G.Adj x' y' := by
  by_contra no
  obtain ⟨hx', missX⟩ := A.mem_missing.mp hx'
  obtain ⟨hy', missY⟩ := B.mem_missing.mp hy'
  have outsideA {z : V} (hz : z ∈ B.vertices) : z ∉ A.vertices :=
    fun hm => Finset.disjoint_left.mp hAB hm hz
  have outsideB {z : V} (hz : z ∈ A.vertices) : z ∉ B.vertices :=
    fun hm => Finset.disjoint_left.mp hAB hz hm
  have xIn := A.mem_vertices hx
  have yIn := B.mem_vertices hy
  have x'In := A.mem_vertices hx'
  have y'In := B.mem_vertices hy'
  have aIn := A.mem_vertices (A.root_mem i)
  have bIn := B.mem_vertices (B.root_mem j)
  have y_out := outsideA yIn
  have x_out := outsideB xIn
  have noYx' : ¬ G.Adj y x' := fun e =>
    A.no_two_sides hG y_out hx hx' (G.adj_symm cross) e
  have noXy' : ¬ G.Adj x y' := fun e =>
    B.no_two_sides hG x_out hy hy' cross e
  have edgeA : G.Adj (A.root i) x' := (A.root_nb _ _).mpr hx'
  have edgeB : G.Adj (B.root j) y' := (B.root_nb _ _).mpr hy'
  let e := s(x,y)
  let f := s(A.root i,x')
  let g := s(B.root j,y')
  have nef : ¬ G.Conflict e f := by
    rw [G.conflict_mk_mk_iff]
    push Not
    exact ⟨⟨A.ne_root_of_out_adj y_out cross i, A.side_indep i hx (A.root_mem i)⟩,
      ⟨A.side_ne hx hx', missX⟩,
      ⟨(disjoint_vertices_ne hAB aIn yIn).symm, fun e => A.root_no_out y_out i (G.adj_symm e)⟩,
      ⟨(disjoint_vertices_ne hAB x'In yIn).symm, noYx'⟩⟩
  have neg : ¬ G.Conflict e g := by
    rw [G.conflict_mk_mk_iff]
    push Not
    exact ⟨⟨disjoint_vertices_ne hAB xIn bIn, fun e => B.root_no_out x_out j (G.adj_symm e)⟩,
      ⟨disjoint_vertices_ne hAB xIn y'In, noXy'⟩,
      ⟨B.ne_root_of_out_adj x_out (G.adj_symm cross) j, B.side_indep j hy (B.root_mem j)⟩,
      ⟨B.side_ne hy hy', missY⟩⟩
  have nfg : ¬ G.Conflict f g := by
    rw [G.conflict_mk_mk_iff]
    push Not
    exact ⟨⟨disjoint_vertices_ne hAB aIn bIn, A.root_no_out (outsideA bIn) i⟩,
      ⟨disjoint_vertices_ne hAB aIn y'In, A.root_no_out (outsideA y'In) i⟩,
      ⟨disjoint_vertices_ne hAB x'In bIn, fun e => B.root_no_out (outsideB x'In) j (G.adj_symm e)⟩,
      ⟨disjoint_vertices_ne hAB x'In y'In, no⟩⟩
  have hef : e ≠ f := fun eq => nef (eq ▸ G.conflict_self e)
  have heg : e ≠ g := fun eq => neg (eq ▸ G.conflict_self e)
  have hfg : f ≠ g := fun eq => nfg (eq ▸ G.conflict_self f)
  have hf : f ∈ G.support := G.mk_mem_support.mpr edgeA
  have hg : g ∈ G.support := G.mk_mem_support.mpr edgeB
  have he : e ∈ G.support := G.mk_mem_support.mpr cross
  have hT : G.IsInducedMatching {e, f, g} := by
    have hh := G.induced_union (G.induced_singleton he) (G.induced_pair hf hg nfg)
      (by simp [nef, neg])
    convert hh using 1
    ext z
    simp only [mem_insert, mem_singleton, mem_union]
  have cT : ({e, f, g} : Finset (Sym2 V)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hef, heg]), card_pair hfg]
  apply not_three_replacement hM hA hB hAB hT cT
  intro t ht v hv
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inl xIn
    · exact Or.inr yIn
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inl aIn
    · exact Or.inl x'In
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inr bIn
    · exact Or.inr y'In

/-- Support neighbors outside the block. -/
def outside (x : V) : Finset V := G.neighbors x \ B.vertices

@[simp] theorem mem_outside {x y : V} :
    y ∈ B.outside x ↔ G.Adj x y ∧ y ∉ B.vertices := by
  simp [outside]

theorem card_neighbors_add_card_missing {b : Bool} {x : V} (hx : x ∈ B.side b) :
    G.supportDegree x + (B.missing b x).card = S + (B.outside x).card := by
  let internal := (B.side (!b)).filter (G.Adj x)
  have disj : Disjoint internal (B.outside x) := by
    refine Finset.disjoint_left.mpr fun v hi ho => (B.mem_outside.mp ho).2 ?_
    exact B.mem_vertices (mem_filter.mp hi).1
  have full : internal ∪ B.outside x = G.neighbors x := by
    ext v
    constructor
    · rintro h
      rcases mem_union.mp h with h | h
      · exact G.mem_neighbors.mpr (mem_filter.mp h).2
      · exact G.mem_neighbors.mpr (B.mem_outside.mp h).1
    · intro hv
      have h := G.mem_neighbors.mp hv
      by_cases hb : v ∈ B.vertices
      · obtain ⟨i, hvi⟩ := B.exists_side hb
        have bi : i = !b := by
          cases b <;> cases i
          · exact (B.side_indep false hx hvi h).elim
          · rfl
          · rfl
          · exact (B.side_indep true hx hvi h).elim
        exact mem_union_left _ (mem_filter.mpr ⟨bi ▸ hvi, h⟩)
      · exact mem_union_right _ (B.mem_outside.mpr ⟨h, hb⟩)
  have hc := card_union_of_disjoint disj
  rw [full, ← supportDegree] at hc
  have hi : internal.card + (B.missing b x).card = S := by
    simpa only [internal, missing, B.side_card] using
      (card_filter_add_card_filter_not (s := B.side (!b)) (p := G.Adj x))
  omega

theorem outside_budget {b : Bool} {x : V} (hx : x ∈ B.side b)
    (hs : G.maxSupportDegree ≤ S) :
    (B.outside x).card ≤ (B.missing b x).card := by
  have h := B.card_neighbors_add_card_missing hx
  have hdeg := (G.supportDegree_le_maxSupportDegree x).trans hs
  omega

theorem deficient_of_outside {b : Bool} {x y : V} (hx : x ∈ B.side b)
    (hs : G.maxSupportDegree ≤ S) (hy : y ∈ B.outside x) :
    x ∈ B.deficient b := by
  refine B.mem_deficient.mpr ⟨hx, card_pos.mp ?_⟩
  exact lt_of_lt_of_le (card_pos.mpr ⟨y, hy⟩) (B.outside_budget hx hs)

theorem complete_if_not_deficient {b : Bool} {x : V} (hx : x ∈ B.side b)
    (hs : G.maxSupportDegree ≤ S) (h : x ∉ B.deficient b) :
    B.missing b x = ∅ ∧ B.outside x = ∅ ∧ G.supportDegree x = S := by
  have zero : (B.missing b x).card = 0 := by
    by_contra hz
    exact h (B.mem_deficient.mpr ⟨hx, card_pos.mp (Nat.pos_of_ne_zero hz)⟩)
  have out_zero : (B.outside x).card = 0 :=
    Nat.eq_zero_of_le_zero (zero ▸ B.outside_budget hx hs)
  have hc := B.card_neighbors_add_card_missing hx
  exact ⟨card_eq_zero.mp zero, card_eq_zero.mp out_zero, by omega⟩

def Joined (X Y : Finset V) : Prop := ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y

theorem Joined.symm {X Y : Finset V} (h : Joined (G := G) X Y) :
    Joined (G := G) Y X :=
  fun y hy x hx => G.adj_symm (h x hx y hy)

/-- One cross edge makes the two sets of deficient same-side vertices
completely adjacent. -/
theorem cross_complete {A B : ZeroBlock G D S} {M : Finset (Sym2 V)}
    (hG : G.NoC5) (hM : G.OptimalMatching M) (hA : A.PrivateTo M) (hB : B.PrivateTo M)
    (hAB : Disjoint A.vertices B.vertices) {i j : Bool} {x y : V}
    (hx : x ∈ A.deficient i) (hy : y ∈ B.deficient j) (cross : G.Adj x y) :
    Joined (G := G) (A.deficient i) (B.deficient j) := by
  intro u hu v hv
  obtain ⟨x', hxx', hux'⟩ := A.missing_inter_nonempty hx hu
  obtain ⟨y', hyy', hvy'⟩ := B.missing_inter_nonempty hy hv
  have sep := cross_forces_opposite hG hM hA hB hAB
    (A.mem_deficient.mp hx).1 (B.mem_deficient.mp hy).1 cross hxx' hyy'
  obtain ⟨hx', hnoA⟩ := A.mem_missing.mp hux'
  obtain ⟨hy', hnoB⟩ := B.mem_missing.mp hvy'
  simpa using cross_forces_opposite hG hM hA hB hAB hx' hy' sep
    (A.mem_missing.mpr ⟨by simpa using (A.mem_deficient.mp hu).1, fun h => hnoA (G.adj_symm h)⟩)
    (B.mem_missing.mpr ⟨by simpa using (B.mem_deficient.mp hv).1, fun h => hnoB (G.adj_symm h)⟩)

private theorem inside_outside_eq_of_joins {A B : ZeroBlock G D S} (hs : G.maxSupportDegree ≤ S)
    (hAB : Disjoint A.vertices B.vertices) {i j : Bool}
    (p : Joined (G := G) (A.deficient i) (B.deficient j))
    (q : Joined (G := G) (A.deficient (!i)) (B.deficient (!j)))
    (ne : (B.deficient (!j)).Nonempty) {x : V} (hx : x ∈ A.deficient i) :
    A.missing i x = A.deficient (!i) ∧ A.outside x = B.deficient j ∧ G.supportDegree x = S := by
  have xside := (A.mem_deficient.mp hx).1
  have subY : B.deficient j ⊆ A.outside x := by
    intro y hy
    exact A.mem_outside.mpr ⟨p x hx y hy, fun h =>
      Finset.disjoint_left.mp hAB h (B.mem_vertices (B.mem_deficient.mp hy).1)⟩
  have subMissing := A.missing_subset_deficient xside
  obtain ⟨y, hy⟩ := ne
  have subX : A.deficient (!i) ⊆ B.outside y := by
    intro z hz
    exact B.mem_outside.mpr ⟨G.adj_symm (q z hz y hy), fun h =>
      Finset.disjoint_left.mp hAB (A.mem_vertices (A.mem_deficient.mp hz).1) h⟩
  have capY := B.outside_budget (B.mem_deficient.mp hy).1 hs
  have missY := card_le_card (B.missing_subset_deficient (B.mem_deficient.mp hy).1)
  have leYX := card_le_card subY
  have leXY := card_le_card subX
  have capX := A.outside_budget xside hs
  have missX := card_le_card subMissing
  have hx1 := Finset.eq_of_subset_of_card_le subMissing (by simpa using (show
    (A.deficient (!i)).card ≤ (A.missing i x).card from by
      simp only [Bool.not_not] at missY
      omega))
  have hx2 := (Finset.eq_of_subset_of_card_le subY (by
    simp only [Bool.not_not] at missY
    omega)).symm
  have hx3 := A.card_neighbors_add_card_missing xside
  simp only [Bool.not_not] at missY
  exact ⟨hx1, hx2, by omega⟩

/-- The two paired sides containing the initial cross edge are indexed by
`i` and `j`. Their opposite sides are paired with each other. -/
def corresponding (i j b : Bool) : Bool := if b = i then j else !j

@[simp] theorem corresponding_self (i j : Bool) : corresponding i j i = j := by
  simp [corresponding]

@[simp] theorem corresponding_other (i j : Bool) : corresponding i j (!i) = !j := by
  cases i <;> simp [corresponding]

/-- The edge boundary and the missing neighbors of each vertex are determined
by its side and whether it is deficient. -/
structure Paired (A B : ZeroBlock G D S) (i j : Bool) : Prop where
  nonemptyA : ∀ b, (A.deficient b).Nonempty
  nonemptyB : ∀ b, (B.deficient b).Nonempty
  neighborsA : ∀ b x, x ∈ A.side b →
    A.missing b x = (if x ∈ A.deficient b then A.deficient (!b) else ∅) ∧
    A.outside x = (if x ∈ A.deficient b then B.deficient (corresponding i j b) else ∅) ∧
    G.supportDegree x = S
  neighborsB : ∀ b x, x ∈ B.side b →
    B.missing b x = (if x ∈ B.deficient b then B.deficient (!b) else ∅) ∧
    B.outside x = (if x ∈ B.deficient b then A.deficient (corresponding j i b) else ∅) ∧
    G.supportDegree x = S

private theorem nonempty_both {f : Bool → Finset V} {i : Bool}
    (h : (f i).Nonempty) (h' : (f (!i)).Nonempty) : ∀ b, (f b).Nonempty := by
  intro b
  cases i <;> cases b <;> assumption

private theorem neighbor_equations {A B : ZeroBlock G D S} (hs : G.maxSupportDegree ≤ S)
    (hAB : Disjoint A.vertices B.vertices) {i j : Bool}
    (p : Joined (G := G) (A.deficient i) (B.deficient j))
    (q : Joined (G := G) (A.deficient (!i)) (B.deficient (!j)))
    (neB : ∀ b, (B.deficient b).Nonempty) :
    ∀ b x, x ∈ A.side b →
      A.missing b x = (if x ∈ A.deficient b then A.deficient (!b) else ∅) ∧
      A.outside x = (if x ∈ A.deficient b then B.deficient (corresponding i j b) else ∅) ∧
      G.supportDegree x = S := by
  intro b x hx
  by_cases h : x ∈ A.deficient b
  · simp only [if_pos h]
    by_cases bi : b = i
    · subst b
      simpa only [corresponding_self] using inside_outside_eq_of_joins hs hAB p q (neB (!j)) h
    · have eq : b = !i := by cases b <;> cases i <;> simp_all
      subst b
      simpa only [corresponding_other] using (show A.missing (!i) x = A.deficient (!(!i)) ∧
        A.outside x = B.deficient (!j) ∧ G.supportDegree x = S from
        inside_outside_eq_of_joins hs hAB q (by simpa only [Bool.not_not] using p) (neB _) h)
  · simpa only [if_neg h] using A.complete_if_not_deficient hx hs h

/-- Cross edges pair up zero blocks, saturating all their vertices' support
degrees. The conclusion determines every internal absence and external neighbor. -/
theorem pairing {A B : ZeroBlock G D S} {M : Finset (Sym2 V)}
    (hG : G.NoC5) (hM : G.OptimalMatching M) (hs : G.maxSupportDegree ≤ S)
    (hA : A.PrivateTo M) (hB : B.PrivateTo M) (hAB : Disjoint A.vertices B.vertices)
    {i j : Bool} {x y : V} (hx : x ∈ A.side i) (hy : y ∈ B.side j) (cross : G.Adj x y) :
    Paired A B i j := by
  have outY : y ∈ A.outside x := A.mem_outside.mpr ⟨cross, fun h =>
    Finset.disjoint_left.mp hAB h (B.mem_vertices hy)⟩
  have outX : x ∈ B.outside y := B.mem_outside.mpr ⟨G.adj_symm cross, fun h =>
    Finset.disjoint_left.mp hAB (A.mem_vertices hx) h⟩
  have defX := A.deficient_of_outside hx hs outY
  have defY := B.deficient_of_outside hy hs outX
  have p := cross_complete hG hM hA hB hAB defX defY cross
  obtain ⟨x', hx'⟩ := (A.mem_deficient.mp defX).2
  obtain ⟨y', hy'⟩ := (B.mem_deficient.mp defY).2
  have defX' := A.missing_subset_deficient hx hx'
  have defY' := B.missing_subset_deficient hy hy'
  have cross' := cross_forces_opposite hG hM hA hB hAB hx hy cross hx' hy'
  have q := cross_complete hG hM hA hB hAB defX' defY' cross'
  have neA : ∀ b, (A.deficient b).Nonempty := nonempty_both ⟨x, defX⟩ ⟨x', defX'⟩
  have neB : ∀ b, (B.deficient b).Nonempty := nonempty_both ⟨y, defY⟩ ⟨y', defY'⟩
  exact ⟨neA, neB, neighbor_equations hs hAB p q neB,
    neighbor_equations hs hAB.symm p.symm q.symm neA⟩

end ZeroBlock

end C5InducedMatchings.MultiGraph
