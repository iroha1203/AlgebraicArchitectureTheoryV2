import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeScopes

/-! # Exact recovery of the local repair and its permission unit (§22.3)

## Implementation notes

The initial source has no automorphism and the value lies in a
singleton. The actual graph table therefore determines both witnesses,
including when different shift labels define isomorphic repairs.
Cancel its faithful projection only after proving injectivity on objects.
-/

noncomputable section

universe u v w t i j m n s r l o d

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T U : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

open ActionRule ActionData
attribute [local instance] ActionRule.output

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (c : W ≃ (∀ i, J i))

/-- Every local automorphism of the empty active source is the identity. -/
private theorem initial_end (f g : (reading H).obj (Active.initialModel H) ⟶
    (reading H).obj (Active.initialModel H)) : f = g := by
  let L := faithfulReading H
  have h := (Active.initialModelIsInitial H).hom_ext (L.preimage f) (L.preimage g)
  exact (L.map_preimage f).symm.trans ((congrArg (reading H).map h).trans (L.map_preimage g))

/-- Both witnesses are uniquely determined by the actual operations and label. -/
theorem project_obj_injective : Function.Injective (project H L S c).obj := by
  rintro ⟨⟨x, ⟨⟨⟩⟩, e⟩, ⟨⟨⟨⟩, _⟩⟩, θ⟩ ⟨⟨y, ⟨⟨⟩⟩, f⟩, ⟨⟨⟨⟩, _⟩⟩, η⟩ h
  change x = y at h
  subst y
  have he : e = f := Iso.ext (Core.hom_ext (initial_end H _ _))
  subst f
  have hθ : θ = η := Iso.ext (Subsingleton.elim _ _)
  subst η
  rfl

/-- Compare two lifted functors after identifying their values and
checking their composites with a faithful functor. -/
theorem lift_ext {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (P : B ⥤ C) [P.Faithful] {F G : A ⥤ B}
    (e : ∀ x, F.obj x = G.obj x) (h : F ⋙ P = G ⋙ P) : F = G := by
  refine CategoryTheory.Functor.ext e ?_
  intro x y g
  apply P.map_injective
  rw [P.map_comp, P.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h g

/-- An injective object map and faithful arrow map detect equality of functors. -/
private theorem reflect {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (P : B ⥤ C) [P.Faithful] (e : Function.Injective P.obj) {F G : A ⥤ B}
    (h : F ⋙ P = G ⋙ P) : F = G :=
  lift_ext P (fun x => e (Functor.congr_obj h x)) h

/-- Sending any local solution to its table and re-entering both
pullbacks recovers that same solution and comparison. -/
theorem project_enter :
    project H L S c ⋙ Table.toFamily c H L S ⋙ (solutions H L S c).functor = 𝟭 _ := by
  letI := project_isEquivalence H L S c
  apply reflect (project H L S c) (project_obj_injective H L S c)
  rw [Functor.assoc, Functor.assoc, enter_project, Functor.comp_id, Functor.id_comp]

/-- The local repair groupoid and its table category have a specified inverse. -/
def tableEquivalence : Local H L S c ≌ Table H L S J :=
  CategoryTheory.Equivalence.mk (project H L S c)
    (Table.toFamily c H L S ⋙ (solutions H L S c).functor)
    (eqToIso (project_enter H L S c).symm)
    (eqToIso ((Functor.assoc _ _ _).trans (enter_project H L S c)))

/-- Equal permission scopes act by the identity, even on witness labels. -/
theorem enlarge_id : enlarge H c (Set.Subset.refl S) = 𝟭 _ := by
  letI := project_isEquivalence H L S c
  apply reflect (project H L S c) (project_obj_injective H L S c)
  rw [enlarge_project, Table.enlarge_id, Functor.comp_id, Functor.id_comp]

/-- Recover a physical repair with its chosen label, through the actual
native pullbacks on that table. -/
def physicalEquivalence (w : W) : Local H L S c ≌ Repair H L S :=
  (tableEquivalence H L S c).trans (Table.physicalEquivalence c H L S w)

/-- Every physical repair with every label corresponds to exactly one local object. -/
def physicalObjects : Local H L S c ≃ Repair H L S × (∀ i, J i) :=
  let E : Local H L S c ≃ Table H L S J :=
    { toFun := (project H L S c).obj
      invFun := (Table.toFamily c H L S ⋙ (solutions H L S c).functor).obj
      left_inv := CategoryTheory.Functor.congr_obj (project_enter H L S c)
      right_inv := CategoryTheory.Functor.congr_obj (enter_project H L S c) }
  E.trans (Table.physicalObjects H L S J)

/-- The inverse of the equivalence always supplies the specified label. -/
theorem physical_inverse (w : W) (a : Repair H L S) :
    physicalObjects H L S c ((physicalEquivalence H L S c w).inverse.obj a) = (a, c w) := by
  let z := (Table.physicalEquivalence c H L S w).inverse.obj a
  exact (congrArg (Table.physicalObjects H L S J)
    (CategoryTheory.Functor.congr_obj (enter_project H L S c) z)).trans
      (Table.physical_inverse c H L S w a)

/-- The full Hom correspondence is exactly the physical comparison map. -/
theorem physical_hom (w : W) {A B : Local H L S c} (f : A ⟶ B) :
    (physicalEquivalence H L S c w).fullyFaithfulFunctor.homEquiv f =
      (Table.toPhysical H L S J).map f.fst.fst := rfl

end SHIGURE.Reconstruction.RepairRule.Native
