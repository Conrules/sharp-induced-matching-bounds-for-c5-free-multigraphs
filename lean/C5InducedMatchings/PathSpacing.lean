import C5InducedMatchings.DegreeTwo

/-! The induced matching number of a path, expressed in terms of its vertex count. -/

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

private def pathStart {n : ℕ} (i : Fin ((n + 1) / 3)) : Fin n :=
  ⟨3 * i.val, by have := i.isLt; omega⟩

private def pathEnd {n : ℕ} (i : Fin ((n + 1) / 3)) : Fin n :=
  ⟨3 * i.val + 1, by have := i.isLt; omega⟩

private theorem pathSpaced {n : ℕ} (i j : Fin ((n+1)/3)) (hij : i ≠ j)
    (a b : Fin n) (ha : a = pathStart i ∨ a = pathEnd i) (hb : b = pathStart j ∨ b = pathEnd j) :
    a ≠ b ∧ ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals
    constructor
    · intro h
      have he := congrArg Fin.val h
      simp only [pathStart, pathEnd] at he
      omega
    · intro h
      simp only [pathStart, pathEnd] at h
      omega

private theorem path_inducedMatchingNumber_lower {n : ℕ} (c : Fin n ↪ V)
    (hc : ∀ i j, G.Adj (c i) (c j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    (n + 1) / 3 ≤ G.inducedMatchingNumber := by
  classical
  let edge (i : Fin ((n+1)/3)) := s(c (pathStart i), c (pathEnd i))
  have hf : Function.Injective edge := by
    intro i j he
    by_contra hij
    rcases Sym2.eq_iff.mp he with h | h
    · exact (pathSpaced i j hij _ _ (Or.inl rfl) (Or.inl rfl)).1 (c.injective h.1)
    · exact (pathSpaced i j hij _ _ (Or.inl rfl) (Or.inr rfl)).1 (c.injective h.1)
  let M := (univ : Finset (Fin ((n+1)/3))).map ⟨edge,hf⟩
  have hMcard : M.card = (n+1)/3 := by simp [M]
  rw [← hMcard]
  apply G.card_le_inducedMatchingNumber
  constructor
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_map.mp he
    exact G.mk_mem_support.mpr ((hc _ _).mpr (Or.inl rfl))
  · intro e he f hfi hef hconf
    obtain ⟨i, _, rfl⟩ := mem_map.mp (show e ∈ M from he)
    obtain ⟨j, _, rfl⟩ := mem_map.mp (show f ∈ M from hfi)
    have hij : i ≠ j := fun heq => hef (congrArg edge heq)
    obtain ⟨x, hx, y, hy, hxy⟩ := hconf
    change x ∈ s(c (pathStart i), c (pathEnd i)) at hx
    change y ∈ s(c (pathStart j), c (pathEnd j)) at hy
    rw [Sym2.mem_iff] at hx hy
    have hx' : ∃ a, (a = pathStart i ∨ a = pathEnd i) ∧ x = c a := by
      rcases hx with h | h
      · exact ⟨pathStart i, Or.inl rfl, h⟩
      · exact ⟨pathEnd i, Or.inr rfl, h⟩
    have hy' : ∃ b, (b = pathStart j ∨ b = pathEnd j) ∧ y = c b := by
      rcases hy with h | h
      · exact ⟨pathStart j, Or.inl rfl, h⟩
      · exact ⟨pathEnd j, Or.inr rfl, h⟩
    obtain ⟨a,ha,rfl⟩ := hx'
    obtain ⟨b,hb,rfl⟩ := hy'
    obtain ⟨hne,hnear⟩ := pathSpaced i j hij a b ha hb
    exact hxy.elim (fun h => hne (c.injective h)) (fun h => hnear ((hc _ _).mp h))

private theorem path_inducedMatchingNumber_upper {n : ℕ} (c : Fin n ≃ V)
    (hc : ∀ i j, G.Adj (c i) (c j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    G.inducedMatchingNumber ≤ (n + 1) / 3 := by
  classical
  apply Finset.sup_le
  intro M hm
  have hM := G.mem_inducedMatchings.mp hm
  have ordered {e : Sym2 V} (he : e ∈ M) :
      ∃ i j : Fin n, i.val + 1 = j.val ∧ e = s(c i,c j) := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨i,rfl⟩ := c.surjective a
      obtain ⟨j,rfl⟩ := c.surjective b
      have h := (hc i j).mp (G.mk_mem_support.mp (hM.1 he))
      rcases h with h | h
      · exact ⟨i,j,h,rfl⟩
      · exact ⟨j,i,h,Sym2.eq_swap⟩
  let start (e : M) : Fin n := Classical.choose (ordered e.property)
  let last (e : M) : Fin n := Classical.choose (Classical.choose_spec (ordered e.property))
  have hnext (e : M) : (start e).val + 1 = (last e).val :=
    (Classical.choose_spec (Classical.choose_spec (ordered e.property))).1
  have heq (e : M) : e.val = s(c (start e),c (last e)) :=
    (Classical.choose_spec (Classical.choose_spec (ordered e.property))).2
  have heither (e f : M) (hle : (start e).val ≤ (start f).val)
      (hmax : (start f).val ≤ (start e).val + 2) :
      e.val = f.val ∨ G.Conflict e.val f.val := by
    have hr : (start f).val = (start e).val ∨ (start e).val + 1 = (start f).val ∨
        (start e).val + 2 = (start f).val := by omega
    rcases hr with hv | hv | hv
    · have hs : start e = start f := Fin.ext hv.symm
      have ht : last e = last f := by
        have he := hnext e
        have hf := hnext f
        apply Fin.ext
        omega
      exact Or.inl (by rw [heq e, heq f, hs, ht])
    · have ht : last e = start f := Fin.ext ((hnext e).symm.trans hv)
      exact Or.inr ⟨c (last e), by rw [heq e]; simp, c (start f), by rw [heq f]; simp,
        Or.inl (congrArg c ht)⟩
    · have hs : (last e).val + 1 = (start f).val := by have := hnext e; omega
      exact Or.inr ⟨c (last e), by rw [heq e]; simp, c (start f), by rw [heq f]; simp,
        Or.inr ((hc _ _).mpr (Or.inl hs))⟩
  let assign (p : M × Fin 3) : Fin (n+1) := ⟨(start p.1).val + p.2.val, by
    have := p.2.isLt
    have := (last p.1).isLt
    have := hnext p.1
    omega⟩
  have hinj : Function.Injective assign := by
    intro ⟨e,r⟩ ⟨f,s⟩ h
    have hv : (start e).val + r.val = (start f).val + s.val := congrArg Fin.val h
    have hr := r.isLt
    have hs := s.isLt
    have he : e = f := by
      apply Subtype.ext
      by_contra hne
      have hnot := hM.2 e.property f.property hne
      by_cases hb : (start e).val ≤ (start f).val
      · rcases heither e f hb (by omega) with h | h
        · exact hne h
        · exact hnot h
      · rcases heither f e (by omega) (by omega) with h | h
        · exact hne h.symm
        · exact hnot (G.conflict_symm h)
    have ht : r.val = s.val := by rw [he] at hv; omega
    exact Prod.ext he (Fin.ext ht)
  have hbound : M.card * 3 ≤ n + 1 := by
    simpa using Fintype.card_le_of_injective assign hinj
  omega

/-- On a path with n vertices, the induced matching number is (n+1)/3,
which equals the ceiling of one third of the edge count for a nonempty path. -/
theorem inducedMatchingNumber_of_path_order {n : ℕ} (c : Fin n ≃ V)
    (hc : ∀ i j, G.Adj (c i) (c j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    G.inducedMatchingNumber = (n + 1) / 3 :=
  le_antisymm (G.path_inducedMatchingNumber_upper c hc)
    (G.path_inducedMatchingNumber_lower c.toEmbedding hc)

end C5InducedMatchings.MultiGraph
