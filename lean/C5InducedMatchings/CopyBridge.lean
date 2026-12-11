import C5InducedMatchings.Main

open Finset

namespace C5InducedMatchings.MultiGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

set_option linter.unusedSectionVars false

/-- The multiplicity index distinguishes parallel copies. Conflict depends
on their endpoint pairs, so two copies of the same pair conflict. -/
def CopyConflict (e f : G.EdgeCopy) : Prop := G.Conflict e.1 f.1

def IsCopyMatching (C : Finset G.EdgeCopy) : Prop :=
  (C : Set G.EdgeCopy).Pairwise (fun e f => ¬ G.CopyConflict e f)

def projectCopies (C : Finset G.EdgeCopy) : Finset (Sym2 V) := C.image Sigma.fst

theorem copy_key_mem_support (e : G.EdgeCopy) : e.1 ∈ G.support :=
  G.mem_support.mpr (Nat.zero_lt_of_lt e.2.isLt)

theorem copyMatching_projection_injective {C : Finset G.EdgeCopy} (hC : G.IsCopyMatching C) :
    Set.InjOn (fun e : G.EdgeCopy => e.1) C := by
  intro e he f hf hef
  by_contra! hne
  apply hC he hf hne
  change e.1 = f.1 at hef
  change G.Conflict e.1 f.1
  simpa only [← hef] using G.conflict_self e.1

theorem copyMatching_projection_card {C : Finset G.EdgeCopy} (hC : G.IsCopyMatching C) :
    (G.projectCopies C).card = C.card :=
  Finset.card_image_of_injOn (G.copyMatching_projection_injective hC)

theorem copyMatching_projects {C : Finset G.EdgeCopy} (hC : G.IsCopyMatching C) :
    G.IsInducedMatching (G.projectCopies C) := by
  constructor
  · intro f hf
    obtain ⟨e,_,rfl⟩ := mem_image.mp hf
    exact G.copy_key_mem_support e
  · intro f hf g hg hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨e',he',rfl⟩ := mem_image.mp hg
    exact hC he he' (fun h => hne (congrArg Sigma.fst h))

private def liftEmbedding (M : Finset (Sym2 V)) (hM : M ⊆ G.support) : M ↪ G.EdgeCopy where
  toFun e := ⟨e.1,⟨0,G.mem_support.mp (hM e.2)⟩⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

/-- Select copy zero for each support edge of a matching. -/
def liftMatching (M : Finset (Sym2 V)) (hM : M ⊆ G.support) : Finset G.EdgeCopy :=
  M.attach.map (G.liftEmbedding M hM)

theorem copyMatching_lift_card (M : Finset (Sym2 V)) (hM : M ⊆ G.support) :
    (G.liftMatching M hM).card = M.card := by
  simp [liftMatching]

theorem project_liftMatching (M : Finset (Sym2 V)) (hM : M ⊆ G.support) :
    G.projectCopies (G.liftMatching M hM) = M := by
  ext e
  constructor
  · intro he
    obtain ⟨c,hc,rfl⟩ := mem_image.mp he
    obtain ⟨x,_,rfl⟩ := mem_map.mp hc
    exact x.2
  · intro he
    exact mem_image.mpr ⟨G.liftEmbedding M hM ⟨e,he⟩,
      mem_map.mpr ⟨⟨e,he⟩,mem_attach _ _,rfl⟩,rfl⟩

theorem matching_lifts {M : Finset (Sym2 V)} (hM : G.IsInducedMatching M) :
    G.IsCopyMatching (G.liftMatching M hM.1) := by
  intro e he f hf hne
  obtain ⟨x,_,rfl⟩ := mem_map.mp he
  obtain ⟨y,_,rfl⟩ := mem_map.mp hf
  refine hM.2 x.2 y.2 (fun h => ?_)
  exact hne (congrArg (G.liftEmbedding M hM.1) (Subtype.ext h))

noncomputable def copyMatchings : Finset (Finset G.EdgeCopy) := by
  classical
  exact univ.powerset.filter G.IsCopyMatching

@[simp] theorem mem_copyMatchings {C : Finset G.EdgeCopy} :
    C ∈ G.copyMatchings ↔ G.IsCopyMatching C := by
  classical
  simp [copyMatchings]

noncomputable def copyMatchingNumber : ℕ := G.copyMatchings.sup Finset.card

theorem inducedMatchingNumber_eq_copyMatchingNumber :
    G.inducedMatchingNumber = G.copyMatchingNumber := by
  apply le_antisymm
  · obtain ⟨M,hM⟩ := G.exists_optimal_matching
    rw [← hM.maximum, ← G.copyMatching_lift_card M hM.induced.1]
    exact Finset.le_sup (f := Finset.card) (G.mem_copyMatchings.mpr (G.matching_lifts hM.induced))
  · apply Finset.sup_le
    intro C hC
    have h := G.mem_copyMatchings.mp hC
    rw [← G.copyMatching_projection_card h]
    exact G.card_le_inducedMatchingNumber (G.copyMatching_projects h)

/-- Copies of a set of support pairs, with the individual multiplicity labels. -/
def copiesOver (E : Finset (Sym2 V)) : Finset G.EdgeCopy :=
  E.sigma fun _ => univ

@[simp] theorem mem_copiesOver {E : Finset (Sym2 V)} {e : G.EdgeCopy} :
    e ∈ G.copiesOver E ↔ e.1 ∈ E := by
  simp [copiesOver]

theorem copiesOver_card (E : Finset (Sym2 V)) : (G.copiesOver E).card = G.mass E := by
  simp [copiesOver, Finset.card_sigma, mass]

noncomputable def copiesConflicting (e : G.EdgeCopy) : Finset G.EdgeCopy := by
  classical
  exact univ.filter (G.CopyConflict e)

theorem conflictCount_eq_card_copies (e : G.EdgeCopy) :
    G.conflictCount e.1 = (G.copiesConflicting e).card := by
  classical
  rw [conflictCount, ← G.copiesOver_card]
  have he : G.copiesOver (G.conflictSet e.1) = G.copiesConflicting e := by
    ext f
    simp [copiesConflicting, CopyConflict, G.copy_key_mem_support f]
  rw [he]

def IsPrivateCopy (C : Finset G.EdgeCopy) (e f : G.EdgeCopy) : Prop :=
  G.CopyConflict e f ∧ ∀ e' ∈ C, e' ≠ e → ¬ G.CopyConflict e' f

theorem privateCopy_iff_privateProjection {C : Finset G.EdgeCopy} (hC : G.IsCopyMatching C)
    {e : G.EdgeCopy} (he : e ∈ C) (f : G.EdgeCopy) :
    G.IsPrivateCopy C e f ↔ G.IsPrivate (G.projectCopies C) e.1 f.1 := by
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro a ha hne
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact h2 b hb (fun h => hne (congrArg Sigma.fst h))
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro a ha hne
    have hne' : a.1 ≠ e.1 := fun h => hne (G.copyMatching_projection_injective hC ha he h)
    exact h2 a.1 (mem_image.mpr ⟨a,ha,rfl⟩) hne'

noncomputable def privateCopies (C : Finset G.EdgeCopy) (e : G.EdgeCopy) : Finset G.EdgeCopy := by
  classical
  exact univ.filter (G.IsPrivateCopy C e)

theorem privateMass_eq_card_copies {C : Finset G.EdgeCopy} (hC : G.IsCopyMatching C)
    {e : G.EdgeCopy} (he : e ∈ C) :
    G.mass (G.privateSet (G.projectCopies C) e.1) = (G.privateCopies C e).card := by
  classical
  rw [← G.copiesOver_card]
  have he' : G.copiesOver (G.privateSet (G.projectCopies C) e.1) = G.privateCopies C e := by
    ext f
    simp [privateCopies, G.copy_key_mem_support f, G.privateCopy_iff_privateProjection hC he f]
  rw [he']

theorem mainBound_labelledCopies (hC5 : G.NoC5) :
    Fintype.card G.EdgeCopy ≤ G.maxDegree * G.maxSupportDegree * G.copyMatchingNumber := by
  simpa only [G.edgeCopy_card, G.inducedMatchingNumber_eq_copyMatchingNumber] using G.mainBound hC5

end C5InducedMatchings.MultiGraph
