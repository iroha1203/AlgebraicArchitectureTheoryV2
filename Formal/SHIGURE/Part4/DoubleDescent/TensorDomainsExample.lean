import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoExample

/-! # Specified relation and partial value on the tensor unit -/

noncomputable section
namespace SHIGURE.TensorDomains.Example
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open TensorMono.Example

/-- A relation and a partial constant, both on the nullary tensor unit. -/
def sig : Signature where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Unit
  Quantity := Empty
  totalArity := Empty.elim
  relInputs _ := []
  partialArity _ := ⟨[], ()⟩
  quantityArity := Empty.elim

/-- The carrier and both domain modules are the actual structure sheaf. -/
def base : QuasiCoherentSchemeTensorStructure (Spec (CommRingCat.of ℤ)) sig :=
  ⟨⟨fun _ => line, (fun o => nomatch o), (fun q => nomatch q)⟩,
    fun _ => unitModule_isQuasiCoherent _⟩

/-- Change just the domain map of the partial constant. -/
def candidate (f : line ⟶ line) : Presentation (Spec (CommRingCat.of ℤ)) sig :=
  present base (fun _ => line) (fun _ => unitModule_isQuasiCoherent _)
    (fun d => match d with
      | .inl _ => 𝟙 line
      | .inr _ => f)
    (fun _ => 𝟙 line)

/-- The relation is fixed. The zero endomorphism cannot specify the
partial domain, although both data are total tensor structures. -/
theorem contrast :
    valid sig _ (candidate (𝟙 line)) ∧ ¬ valid sig _ (candidate 0) := by
  unfold candidate
  rw [present_valid, present_valid]
  exact ⟨fun d => by cases d <;> exact mono_contrast.1, fun h => mono_contrast.2 (h (.inr ()))⟩

/-- The value on the domain is the given nonzero map. -/
theorem read_value : value (candidate (𝟙 line)) () = 𝟙 line := by
  unfold candidate
  rw [present_value]

/-- Both domains are the full tensor unit. Vary the partial value. -/
def full (p : line ⟶ line) : Model (Spec (CommRingCat.of ℤ)) sig :=
  ofDomains base (fun _ => line) (fun _ => unitModule_isQuasiCoherent _)
    (fun d => match d with
      | .inl _ => 𝟙 line
      | .inr _ => 𝟙 line)
    (fun _ => p) (fun d => by cases d <;> exact mono_contrast.1)

/-- Both inclusions in this example are identity maps. -/
theorem full_inclusion (p : line ⟶ line) (d : Slot sig) :
    inclusion (full p) d = (show line ⟶ tensorModules base.obj.carrier (inputs sig d) from
      match d with
      | .inl _ => 𝟙 line
      | .inr _ => 𝟙 line) := by
  unfold full
  rw [ofDomains_inclusion]

/-- The nonzero partial constant is sent to the zero partial constant
by a zero carrier map and identity maps on the two domains. -/
def collapse : LinearArrow (full (𝟙 line)) (full 0) where
  base := ObjectProperty.homMk {
    onSort := fun _ => (0 : line ⟶ line)
    preservesTotal := fun t => nomatch t
    preservesQuantity := fun q => nomatch q }
  onDomain d := 𝟙 line
  comm d := by
    rw [full_inclusion, full_inclusion]
    cases d <;> rfl
  preserves t := by
    unfold full
    rw [ofDomains_value, ofDomains_value]
    exact Category.id_comp (0 : line ⟶ line) |>.trans (Category.id_comp _).symm

/-- The corresponding arrow of presentations is genuinely noninvertible. -/
theorem collapse_not_iso : ¬ IsIso (extend collapse) := by
  intro h
  apply nonzero
  have e := congrArg (fun m => m.hom.hom.onSort (Sum.inl ()))
    (IsIso.hom_inv_id (extend collapse))
  exact e.symm.trans CategoryTheory.Limits.zero_comp

end SHIGURE.TensorDomains.Example
