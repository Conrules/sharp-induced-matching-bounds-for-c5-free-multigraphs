import C5InducedMatchings.Counting
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

/-- All support edges within W conflict pairwise. -/
def NoInducedPairOn (W : Finset V) : Prop :=
  ∀ ⦃a b c d : V⦄, a ∈ W → b ∈ W → c ∈ W → d ∈ W →
    G.Adj a b → G.Adj c d → G.Conflict s(a,b) s(c,d)

def TriangleFreeOn (W : Finset V) : Prop :=
  ∀ ⦃a b c : V⦄, a ∈ W → b ∈ W → c ∈ W → G.Adj a b → G.Adj b c → ¬ G.Adj c a

def NoIsolatesOn (W : Finset V) : Prop :=
  ∀ x ∈ W, ∃ y ∈ W, G.Adj x y

/-- Apply the ordinary (rather than induced) five-cycle prohibition to named vertices. -/
theorem noC5_five (h : G.NoC5) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    False := by
  have hab' := hab.ne G
  have hbc' := hbc.ne G
  have hcd' := hcd.ne G
  have hde' := hde.ne G
  have hae := (hea.ne G).symm
  apply h ![a,b,c,d,e]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> first | exact hab | exact hbc | exact hcd | exact hde | exact hea

theorem triangleFree_has_dominating_edge
    {W : Finset V} (hW : W.Nonempty) (hC5 : G.NoC5)
    (hIso : G.NoIsolatesOn W) (hPair : G.NoInducedPairOn W)
    (hTriangle : G.TriangleFreeOn W) :
    ∃ u ∈ W, ∃ v ∈ W, G.Adj u v ∧ ∀ z ∈ W, G.Adj u z ∨ G.Adj v z := by
  let N : V → Finset V := fun x => W.filter (G.Adj x)
  have hN {x z : V} : z ∈ N x ↔ z ∈ W ∧ G.Adj x z := mem_filter
  have improve {a b z y : V} (ha : a ∈ W) (hb : b ∈ W) (hz : z ∈ W) (hy : y ∈ W)
      (hab : G.Adj a b) (hzy : G.Adj z y)
      (haz : ¬ G.Adj a z) (hbz : ¬ G.Adj b z) (hay : G.Adj a y) :
      (N b).card < (N y).card := by
    have hby : ¬ G.Adj b y := fun h => hTriangle ha hb hy hab h (G.adj_symm hay)
    have hzb : z ≠ b := fun h => haz (h.symm ▸ hab)
    have hza : z ≠ a := fun h => hbz (h.symm ▸ G.adj_symm hab)
    have hyb : y ≠ b := fun h => hbz (h ▸ G.adj_symm hzy)
    have hsub : N b ⊆ N y := by
      intro t ht
      obtain ⟨htW, hbt⟩ := hN.mp ht
      apply hN.mpr
      refine ⟨htW, ?_⟩
      by_contra hyt
      have hzt : G.Adj z t := by
        have hno := G.conflict_mk_mk_iff.mp (hPair hb htW hz hy hbt hzy)
        have htz : t ≠ z := fun h => hbz (h ▸ hbt)
        have hty : t ≠ y := fun h => hby (h ▸ hbt)
        have hty' : ¬ G.Adj t y := fun h => hyt (G.adj_symm h)
        have htz' : G.Adj t z := by
          tauto
        exact G.adj_symm htz'
      have hyt' : y ≠ t := fun h => hby (h.symm ▸ hbt)
      have hat : a ≠ t := fun h => hyt (h ▸ G.adj_symm hay)
      exact G.noC5_five hC5 hzy (G.adj_symm hay) hab hbt (G.adj_symm hzt)
        hza hzb hyb hyt' hat
    have hzN : z ∈ N y := hN.mpr ⟨hz, G.adj_symm hzy⟩
    by_contra! hcard
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    exact hbz ((hN.mp (heq.symm ▸ hzN)).2)
  let edges := (W ×ˢ W).filter fun p : V × V => G.Adj p.1 p.2
  have heMem {a b : V} : (a,b) ∈ edges ↔ a ∈ W ∧ b ∈ W ∧ G.Adj a b := by
    simp [edges, and_assoc]
  have hne : edges.Nonempty := by
    obtain ⟨x,hx⟩ := hW
    obtain ⟨y,hy,hxy⟩ := hIso x hx
    exact ⟨(x,y), heMem.mpr ⟨hx,hy,hxy⟩⟩
  obtain ⟨⟨u,v⟩, huv, hmax⟩ :=
    Finset.exists_max_image edges (fun p => (N p.1).card + (N p.2).card) hne
  obtain ⟨hu, hv, huv'⟩ := heMem.mp huv
  refine ⟨u, hu, v, hv, huv', fun z hz => ?_⟩
  by_contra! h
  obtain ⟨huz, hvz⟩ := h
  obtain ⟨y, hy, hzy⟩ := hIso z hz
  have huz' : u ≠ z := fun h => hvz (h ▸ G.adj_symm huv')
  have hvz' : v ≠ z := fun h => huz (h ▸ huv')
  have huy' : u ≠ y := fun h => huz (h.symm ▸ G.adj_symm hzy)
  have hvy' : v ≠ y := fun h => hvz (h.symm ▸ G.adj_symm hzy)
  have hc := G.conflict_mk_mk_iff.mp (hPair hu hv hz hy huv' hzy)
  have hh : G.Adj u y ∨ G.Adj v y := by tauto
  rcases hh with huy | hvy
  · have hlt := improve hu hv hz hy huv' hzy huz hvz huy
    have hle := hmax (u,y) (heMem.mpr ⟨hu,hy,huy⟩)
    dsimp at hle
    omega
  · have hlt := improve hv hu hz hy (G.adj_symm huv') hzy hvz huz hvy
    have hle := hmax (y,v) (heMem.mpr ⟨hy,hv,G.adj_symm hvy⟩)
    dsimp at hle
    omega

/-- A finite clique, expressed in terms of the multigraph support. -/
def Clique (Q : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ Q → y ∈ Q → x ≠ y → G.Adj x y

theorem clique_card_le_four {Q : Finset V} (hC5 : G.NoC5) (hQ : G.Clique Q) :
    Q.card ≤ 4 := by
  by_contra! hcard
  have h : 5 ≤ Q.card := hcard
  let f : Fin 5 → V := fun i => (Q.equivFin.symm (i.castLE h)).val
  have hf : Function.Injective f := by
    intro i j hij
    have hh := Q.equivFin.symm.injective (Subtype.ext hij)
    exact Fin.ext (congrArg (fun t : Fin Q.card => t.val) hh)
  have hm (i : Fin 5) : f i ∈ Q := (Q.equivFin.symm (i.castLE h)).property
  apply hC5 f hf
  intro i
  refine hQ (hm i) (hm (i+1)) (fun h => ?_)
  have he := hf h
  fin_cases i <;> contradiction

theorem exists_dominating_clique
    {W T : Finset V} (hIso : G.NoIsolatesOn W) (hPair : G.NoInducedPairOn W)
    (hTW : T ⊆ W) (hT : G.Clique T) (hTcard : 3 ≤ T.card) :
    ∃ Q : Finset V, Q ⊆ W ∧ G.Clique Q ∧ 3 ≤ Q.card ∧
      ∀ z ∈ W, z ∈ Q ∨ ∃ x ∈ Q, G.Adj z x := by
  classical
  let cliques := W.powerset.filter G.Clique
  have hcliques {Q : Finset V} : Q ∈ cliques ↔ Q ⊆ W ∧ G.Clique Q := by
    simp [cliques]
  obtain ⟨P, hP, hPmax⟩ := Finset.exists_max_image cliques Finset.card
    ⟨T, hcliques.mpr ⟨hTW,hT⟩⟩
  let maxCliques := cliques.filter (fun Q => Q.card = P.card)
  let closed (Q : Finset V) := W.filter (fun z => z ∈ Q ∨ ∃ x ∈ Q, G.Adj z x)
  have hclosed {Q : Finset V} {z : V} :
      z ∈ closed Q ↔ z ∈ W ∧ (z ∈ Q ∨ ∃ x ∈ Q, G.Adj z x) := by
    simp [closed]
  obtain ⟨Q, hQ₀, hQmax⟩ := Finset.exists_max_image maxCliques (fun C => (closed C).card)
    ⟨P, mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨hQ₁, hPQ⟩ := mem_filter.mp hQ₀
  obtain ⟨hQW, hQ⟩ := hcliques.mp hQ₁
  have hQcard : 3 ≤ Q.card := hTcard.trans ((hPmax T (hcliques.mpr ⟨hTW,hT⟩)).trans_eq hPQ.symm)
  refine ⟨Q,hQW,hQ,hQcard,?_⟩
  intro z hz
  by_contra! hz'
  obtain ⟨y,hy,hzy⟩ := hIso z hz
  have hyQ : y ∉ Q := fun h => hz'.2 y h hzy
  have allButOne {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
      (hya : ¬ G.Adj y a) (hyb : ¬ G.Adj y b) : False := by
    have hh := G.conflict_mk_mk_iff.mp (hPair hz hy (hQW ha) (hQW hb) hzy (hQ ha hb hab))
    have hza : z ≠ a := fun h => hz'.1 (h.symm ▸ ha)
    have hzb : z ≠ b := fun h => hz'.1 (h.symm ▸ hb)
    have hya' : y ≠ a := fun h => hyQ (h.symm ▸ ha)
    have hyb' : y ≠ b := fun h => hyQ (h.symm ▸ hb)
    have hza' := hz'.2 a ha
    have hzb' := hz'.2 b hb
    tauto
  have hMiss : ∃ x ∈ Q, ¬ G.Adj y x := by
    by_contra! h
    have hClique : G.Clique (insert y Q) := by
      intro a b ha hb hab
      have ha' := mem_insert.mp ha
      have hb' := mem_insert.mp hb
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · exact (hab (ha'.trans hb'.symm)).elim
      · rw [ha']; exact h b hb'
      · rw [hb']; exact G.adj_symm (h a ha')
      · exact hQ ha' hb' hab
    have hle := hPmax _ (hcliques.mpr ⟨insert_subset_iff.mpr ⟨hy,hQW⟩, hClique⟩)
    rw [card_insert_of_notMem hyQ, ← hPQ] at hle
    omega
  obtain ⟨x,hx,hyx⟩ := hMiss
  let R := Q.erase x
  let Q' := insert y R
  have hR {w : V} : w ∈ R ↔ w ≠ x ∧ w ∈ Q := mem_erase
  have hyR : y ∉ R := fun h => hyQ (hR.mp h).2
  have hRcard : 1 < R.card := by
    change 1 < (Q.erase x).card
    rw [card_erase_of_mem hx]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hRcard
  have hAdjR (t : V) (ht : t ∈ R) : G.Adj y t := by
    by_contra hyt
    exact allButOne (hR.mp ht).2 hx (hR.mp ht).1 hyt hyx
  have hQ'W : Q' ⊆ W := insert_subset_iff.mpr ⟨hy,(erase_subset ..).trans hQW⟩
  have hQ'Clique : G.Clique Q' := by
    intro u v hu hv huv
    have hu' : u = y ∨ u ∈ R := mem_insert.mp hu
    have hv' : v = y ∨ v ∈ R := mem_insert.mp hv
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact (huv (hu'.trans hv'.symm)).elim
    · rw [hu']; exact hAdjR v hv'
    · rw [hv']; exact G.adj_symm (hAdjR u hu')
    · exact hQ (hR.mp hu').2 (hR.mp hv').2 huv
  have hQ'card : Q'.card = P.card := by
    change (insert y (Q.erase x)).card = P.card
    rw [card_insert_of_notMem hyR, card_erase_of_mem hx, ← hPQ]
    omega
  have hclosedSub : closed Q ⊆ closed Q' := by
    intro w hw
    obtain ⟨hwW, hw⟩ := hclosed.mp hw
    refine hclosed.mpr ⟨hwW,?_⟩
    by_contra! hw'
    have haQ' : a ∈ Q' := mem_insert_of_mem ha
    have hbQ' : b ∈ Q' := mem_insert_of_mem hb
    have hyQ' : y ∈ Q' := mem_insert_self ..
    have hwQ : w ∉ Q := by
      intro hwQ
      by_cases hEq : w = x
      · subst w
        exact hw'.2 a haQ' (hQ hx (hR.mp ha).2 (hR.mp ha).1.symm)
      · exact hw'.1 (mem_insert_of_mem (hR.mpr ⟨hEq,hwQ⟩))
    have hwx : G.Adj w x := by
      rcases hw with hw | ⟨t,ht,hwt⟩
      · exact (hwQ hw).elim
      · by_cases hEq : t = x
        · exact hEq ▸ hwt
        · exact (hw'.2 t (mem_insert_of_mem (hR.mpr ⟨hEq,ht⟩)) hwt).elim
    have hwz : G.Adj w z := by
      have hconf := G.conflict_mk_mk_iff.mp (hPair (hQW hx) hwW hy hz (G.adj_symm hwx)
        (G.adj_symm hzy))
      have hxy : x ≠ y := fun h => hyQ (h ▸ hx)
      have hxz : x ≠ z := fun h => hz'.1 (h ▸ hx)
      have hwy' : w ≠ y := fun h => hw'.1 (h.symm ▸ hyQ')
      have hwz' : w ≠ z := fun h => hz'.2 x hx (h ▸ hwx)
      have hxy' : ¬ G.Adj x y := fun h => hyx (G.adj_symm h)
      have hxz' : ¬ G.Adj x z := fun h => hz'.2 x hx (G.adj_symm h)
      have hwy := hw'.2 y hyQ'
      tauto
    have haQ := (hR.mp ha).2
    have hbQ := (hR.mp hb).2
    have hconf := G.conflict_mk_mk_iff.mp (hPair hwW hz (hQW haQ) (hQW hbQ) hwz (hQ haQ hbQ hab))
    have hwa : w ≠ a := fun h => hwQ (h.symm ▸ haQ)
    have hwb : w ≠ b := fun h => hwQ (h.symm ▸ hbQ)
    have hza : z ≠ a := fun h => hz'.1 (h.symm ▸ haQ)
    have hzb : z ≠ b := fun h => hz'.1 (h.symm ▸ hbQ)
    have hwa' := hw'.2 a haQ'
    have hwb' := hw'.2 b hbQ'
    have hza' := hz'.2 a haQ
    have hzb' := hz'.2 b hbQ
    tauto
  have hzNew : z ∈ closed Q' := hclosed.mpr ⟨hz,Or.inr ⟨y,mem_insert_self ..,hzy⟩⟩
  have hzOld : z ∉ closed Q := fun h => by
    have hh := (hclosed.mp h).2
    rcases hh with hh | ⟨v,hv,hzv⟩
    · exact hz'.1 hh
    · exact hz'.2 v hv hzv
  have hle := hQmax Q' (mem_filter.mpr ⟨hcliques.mpr ⟨hQ'W,hQ'Clique⟩,hQ'card⟩)
  exact hzOld ((Finset.eq_of_subset_of_card_le hclosedSub hle).symm ▸ hzNew)

private theorem covers_dominating_triangle
    {W : Finset V} {a u v : V} (hC5 : G.NoC5) (hPair : G.NoInducedPairOn W)
    (ha : a ∈ W) (hu : u ∈ W) (hv : v ∈ W)
    (hau : G.Adj a u) (hav : G.Adj a v) (huv : G.Adj u v)
    (hDom : ∀ z ∈ W, z ∈ ({a,u,v} : Finset V) ∨ ∃ x ∈ ({a,u,v} : Finset V), G.Adj z x) :
    G.CoversPrivate W u v := by
  intro z y hz hy hzy huz hvz
  have hza : z ≠ a := fun h => huz (h.symm ▸ G.adj_symm hau)
  have hzu : z ≠ u := fun h => hvz (h.symm ▸ G.adj_symm huv)
  have hzv : z ≠ v := fun h => huz (h.symm ▸ huv)
  have hza' : G.Adj z a := by
    have hdom := hDom z hz
    simp only [mem_insert, mem_singleton] at hdom
    have hzu' : ¬ G.Adj z u := fun h => huz (G.adj_symm h)
    have hzv' : ¬ G.Adj z v := fun h => hvz (G.adj_symm h)
    rcases hdom with (h | h | h) | ⟨x, (rfl | rfl | rfl), h⟩ <;> tauto
  by_cases hya : y = a
  · rw [hya]
    exact ⟨G.adj_symm hau,G.adj_symm hav⟩
  · exfalso
    have hyu : y ≠ u := fun h => huz (h ▸ G.adj_symm hzy)
    have hyv : y ≠ v := fun h => hvz (h ▸ G.adj_symm hzy)
    have huy : ¬ G.Adj u y := by
      intro h
      exact G.noC5_five hC5 hza' hav (G.adj_symm huv) h (G.adj_symm hzy)
        hzv hzu (hau.ne G) (Ne.symm hya) hyv.symm
    have hvy : ¬ G.Adj v y := by
      intro h
      exact G.noC5_five hC5 hza' hau huv h (G.adj_symm hzy)
        hzu hzv (hav.ne G) (Ne.symm hya) hyu.symm
    have hc := G.conflict_mk_mk_iff.mp (hPair hu hv hz hy huv hzy)
    have huz' := hzu.symm
    have hvz' := hzv.symm
    have huy' := hyu.symm
    have hvy' := hyv.symm
    tauto

private theorem quad_outside_adj_unique {Q : Finset V} (hC5 : G.NoC5)
    (hQ : G.Clique Q) (hQcard : Q.card = 4) {y a b : V} (hy : y ∉ Q)
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hya : G.Adj y a) (hyb : G.Adj y b) : False := by
  have hba : b ∈ Q.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  let R := (Q.erase a).erase b
  have hR : 1 < R.card := by
    change 1 < ((Q.erase a).erase b).card
    rw [card_erase_of_mem hba, card_erase_of_mem ha, hQcard]
    decide
  obtain ⟨r,hr,t,ht,hrt⟩ := Finset.one_lt_card.mp hR
  have hr' := mem_erase.mp hr
  have ht' := mem_erase.mp ht
  have hr'' := mem_erase.mp hr'.2
  have ht'' := mem_erase.mp ht'.2
  exact G.noC5_five hC5 hya (hQ ha hr''.2 hr''.1.symm)
    (hQ hr''.2 ht''.2 hrt) (hQ ht''.2 hb ht'.1) (G.adj_symm hyb)
    (fun h => hy (h.symm ▸ hr''.2)) (fun h => hy (h.symm ▸ ht''.2))
    ht''.1.symm hab hr'.1

private theorem quad_outside_independent {W Q : Finset V} (hC5 : G.NoC5)
    (hPair : G.NoInducedPairOn W) (hQW : Q ⊆ W) (hQ : G.Clique Q) (hQcard : Q.card = 4)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hx' : x ∉ Q) (hy' : y ∉ Q) : ¬ G.Adj x y := by
  intro hxy
  let nx := Q.filter (G.Adj x)
  let ny := Q.filter (G.Adj y)
  have hcard (z : V) (hz : z ∉ Q) : (Q.filter (G.Adj z)).card ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
    obtain ⟨ha, hza⟩ := mem_filter.mp ha
    obtain ⟨hb, hzb⟩ := mem_filter.mp hb
    exact G.quad_outside_adj_unique hC5 hQ hQcard hz ha hb hab hza hzb
  have hnx : nx.card ≤ 1 := hcard _ hx'
  have hny : ny.card ≤ 1 := hcard _ hy'
  have hsub : nx ∪ ny ⊆ Q := union_subset (filter_subset ..) (filter_subset ..)
  have hle := Finset.card_union_le nx ny
  have hrem : 1 < (Q \ (nx ∪ ny)).card := by
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hrem
  obtain ⟨ha, ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
  have hxa : x ≠ a := fun h => hx' (h.symm ▸ ha)
  have hxb : x ≠ b := fun h => hx' (h.symm ▸ hb)
  have hya : y ≠ a := fun h => hy' (h.symm ▸ ha)
  have hyb : y ≠ b := fun h => hy' (h.symm ▸ hb)
  have hxa' : ¬ G.Adj x a := fun h => ha' (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
  have hxb' : ¬ G.Adj x b := fun h => hb' (mem_union_left _ (mem_filter.mpr ⟨hb,h⟩))
  have hya' : ¬ G.Adj y a := fun h => ha' (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩))
  have hyb' : ¬ G.Adj y b := fun h => hb' (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
  have hc := G.conflict_mk_mk_iff.mp (hPair hx hy (hQW ha) (hQW hb) hxy (hQ ha hb hab))
  tauto

private theorem covers_clique_four {W Q : Finset V} {u v : V} (hC5 : G.NoC5)
    (hPair : G.NoInducedPairOn W) (hQW : Q ⊆ W) (hQ : G.Clique Q) (hQcard : Q.card = 4)
    (hu : u ∈ Q) (hv : v ∈ Q) (huv : G.Adj u v) : G.CoversPrivate W u v := by
  intro z y hz hy hzy huz hvz
  have hzu : z ≠ u := fun h => hvz (h.symm ▸ G.adj_symm huv)
  have hzv : z ≠ v := fun h => huz (h.symm ▸ huv)
  have hz' : z ∉ Q := fun h => huz (hQ hu h hzu.symm)
  have hy' : y ∈ Q := by
    by_contra h
    exact G.quad_outside_independent hC5 hPair hQW hQ hQcard hz hy hz' h hzy
  have hyu : y ≠ u := fun h => huz (h ▸ G.adj_symm hzy)
  have hyv : y ≠ v := fun h => hvz (h ▸ G.adj_symm hzy)
  exact ⟨hQ hu hy' hyu.symm,hQ hv hy' hyv.symm⟩

/-- A suitable edge exists. Either the support is triangle-free and the edge
dominates its vertices, or the selected edge has a common neighbor in W. -/
theorem exists_covers_private {W : Finset V} (hW : W.Nonempty) (hC5 : G.NoC5)
    (hIso : G.NoIsolatesOn W) (hPair : G.NoInducedPairOn W) :
    ∃ u ∈ W, ∃ v ∈ W, G.Adj u v ∧ G.CoversPrivate W u v ∧
      ((G.TriangleFreeOn W ∧ ∀ x ∈ W, G.Adj u x ∨ G.Adj v x) ∨
        ∃ x ∈ W, G.Adj u x ∧ G.Adj v x) := by
  classical
  by_cases hTriangle : G.TriangleFreeOn W
  · obtain ⟨u,hu,v,hv,huv,hDom⟩ := G.triangleFree_has_dominating_edge hW hC5 hIso hPair hTriangle
    have hCover : G.CoversPrivate W u v := by
      intro x y hx _ _ hux hvx
      exact (hDom x hx).elim (fun h => (hux h).elim) (fun h => (hvx h).elim)
    exact ⟨u,hu,v,hv,huv,hCover,Or.inl ⟨hTriangle,hDom⟩⟩
  · unfold TriangleFreeOn at hTriangle
    push Not at hTriangle
    obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hca⟩ := hTriangle
    let T : Finset V := {a,b,c}
    have hTcard : T.card = 3 :=
      Finset.card_eq_three.mpr ⟨a,b,c,hab.ne G,(hca.ne G).symm,hbc.ne G,rfl⟩
    have hT : G.Clique T := by
      intro x y hx hy hxy
      have hx' : x = a ∨ x = b ∨ x = c := by simpa [T] using hx
      have hy' : y = a ∨ y = b ∨ y = c := by simpa [T] using hy
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | assumption | exact G.adj_symm (by assumption)
    have hTW : T ⊆ W :=
      insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
    obtain ⟨Q,hQW,hQ,hQcard,hDom⟩ :=
      G.exists_dominating_clique hIso hPair hTW hT (Nat.le_of_eq hTcard.symm)
    have hle := G.clique_card_le_four hC5 hQ
    rcases (show Q.card = 3 ∨ Q.card = 4 by omega) with h₃ | h₄
    · obtain ⟨a,u,v,hau,hav,huv,rfl⟩ := Finset.card_eq_three.mp h₃
      have ha : a ∈ ({a,u,v} : Finset V) := by simp
      have hu : u ∈ ({a,u,v} : Finset V) := by simp
      have hv : v ∈ ({a,u,v} : Finset V) := by simp
      have h₁ := hQ ha hu hau
      have h₂ := hQ ha hv hav
      have h₃ := hQ hu hv huv
      exact ⟨u,hQW hu,v,hQW hv,h₃,G.covers_dominating_triangle hC5 hPair
        (hQW ha) (hQW hu) (hQW hv) h₁ h₂ h₃ hDom,
        Or.inr ⟨a,hQW ha,G.adj_symm h₁,G.adj_symm h₂⟩⟩
    · obtain ⟨a,u,v,b,hau,hav,_,huv,_,_,rfl⟩ := Finset.card_eq_four.mp h₄
      have ha : a ∈ ({a,u,v,b} : Finset V) := by simp
      have hu : u ∈ ({a,u,v,b} : Finset V) := by simp
      have hv : v ∈ ({a,u,v,b} : Finset V) := by simp
      have h₁ := hQ ha hu hau
      have h₂ := hQ ha hv hav
      have h₃ := hQ hu hv huv
      exact ⟨u,hQW hu,v,hQW hv,h₃,G.covers_clique_four hC5 hPair hQW hQ h₄ hu hv h₃,
        Or.inr ⟨a,hQW ha,G.adj_symm h₁,G.adj_symm h₂⟩⟩

end C5InducedMatchings.MultiGraph
