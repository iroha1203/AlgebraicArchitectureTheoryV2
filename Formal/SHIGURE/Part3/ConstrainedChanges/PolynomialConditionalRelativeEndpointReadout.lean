import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Relative readout of the two given endpoint identifications -/

universe u v w hu hv hw

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Groupoid.{hu} C] {D : Type v} [Category.{hv} D]
  {A : Type w} [Category.{hw} A]
  (R : C ⥤ D) (K : D ⥤ A) (M : A)

/-- The groupoid of originals with a chosen marking still reads the whole
endpoint of each original record. -/
abbrev markedEndpointReadout : EndpointFiber (R ⋙ K) M ⥤ D :=
  CategoricalPullback.π₁ _ _ ⋙ R

variable (B : D)

/-- Compare the two given markings of the literal endpoint. -/
def relativeEndpointIso (x : EndpointFiber (markedEndpointReadout R K M) B) : M ≅ K.obj B :=
  x.fst.iso.symm ≪≫ K.mapIso x.iso


end SHIGURE.ConstrainedChanges
