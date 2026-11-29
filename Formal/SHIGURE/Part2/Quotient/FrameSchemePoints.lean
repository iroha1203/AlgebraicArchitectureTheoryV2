import Formal.SHIGURE.Part2.Quotient.FrameChartPoints
import Formal.SHIGURE.Part2.Quotient.FrameRepresentation
import Formal.SHIGURE.Part2.Quotient.SchemePointActions

/-! # The representing carrier-frame scheme

Local free charts glue the scheme representing the carrier-frame sheaf.
The finite native general linear group acts by precomposition of frames.
-/

namespace SHIGURE.Copying

open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
universe u

/-- An actual relative representation has the usual relative Yoneda
presheaf, with its chosen representing isomorphism retained. -/
private def RelativeRepresentation.pointPresheafIso {S : Scheme.{u}}
    {F : ZariskiSheaf S} (R : RelativeRepresentation F) :
    yoneda.obj R.space ≅ F.val :=
  (relativePointsPresheafIso R.space).symm ≪≫ (sheafToPresheaf _ _).mapIso R.points

/-- Evaluate a relative representation on all actual test-scheme morphisms. -/
def RelativeRepresentation.pointEquiv {S : Scheme.{u}} {F : ZariskiSheaf S}
    (R : RelativeRepresentation F) (U : Over S) : (U ⟶ R.space) ≃ F.val.obj (op U) :=
  ((R.pointPresheafIso).app (op U)).toEquiv

/-- The evaluated representing equivalence commutes with precomposition. -/
theorem RelativeRepresentation.pointEquiv_natural {S : Scheme.{u}} {F : ZariskiSheaf S}
    (R : RelativeRepresentation F) {U V : Over S} (f : V ⟶ U) (x : U ⟶ R.space) :
    R.pointEquiv V (f ≫ x) = F.val.map f.op (R.pointEquiv U x) :=
  FunctorToTypes.naturality _ _ R.pointPresheafIso.hom f.op x

end
end SHIGURE.Copying

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry
open CategoryTheory.MonoidalCategory
open scoped TensorProduct MonoidalCategory CategoryTheory.MonObj

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- The scheme representing the frame sheaf in the proof of Theorem 6.7,
constructed by gluing its local invertible-matrix charts. -/
def frameScheme [Finite sig.SortType] {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : Over T := (frameSheafRepresentation P rank E).space

/-- The frame scheme represents frames on every object of the actual
slice category, including tests whose object data are not constructor-normalized. -/
def framePointOverEquiv [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b) (U : Over T) :
    (U ⟶ frameScheme P rank E) ≃ Frames P rank E U.hom :=
  ((frameSheafRepresentation P rank E).pointEquiv U).trans
    (frameSheafPointsEquiv P rank E U)

/-- The frame-scheme points retain actual pullback for every map in the slice. -/
theorem framePointOverEquiv_natural [Finite sig.SortType] {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (E : SchemeRealization P rank b)
    {U V : Over T} (f : V ⟶ U) (x : U ⟶ frameScheme P rank E) :
    framePointOverEquiv P rank E V (f ≫ x) =
      fun s => pullFrames P rank E U.hom f.left (framePointOverEquiv P rank E U x) s ≪≫
        (Scheme.Modules.pullbackCongr (Over.w f)).app (E.obj.carrier s) := by
  change frameSheafPointsEquiv P rank E V
    ((frameSheafRepresentation P rank E).pointEquiv V (f ≫ x)) = _
  rw [Copying.RelativeRepresentation.pointEquiv_natural]
  exact frameSheafPointsEquiv_natural_over P rank E f _

/-- Every test scheme over T sees precisely the actual carrier frames.
Naturality is proved below, not assumed as a separate realization field. -/
def framePointEquiv [Finite sig.SortType] {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :
    (Over.mk f ⟶ frameScheme P rank E) ≃ Frames P rank E f :=
  framePointOverEquiv P rank E (Over.mk f)

/-- The frame scheme represents the frame sheaf naturally for arbitrary
maps of test schemes, as required by Theorem 6.7. -/
theorem framePointEquiv_natural [Finite sig.SortType]
    {T U V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (g : V ⟶ U)
    (a : Over.mk f ⟶ frameScheme P rank E) :
    framePointEquiv P rank E (g ≫ f) (Over.homMk g rfl ≫ a) =
      pullFrames P rank E f g (framePointEquiv P rank E f a) := by
  funext s
  have h := congrFun (framePointOverEquiv_natural P rank E
    (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f) a) s
  exact h.trans (Iso.trans_refl _)

end

end SHIGURE.RealizationFamilies.Quotient
