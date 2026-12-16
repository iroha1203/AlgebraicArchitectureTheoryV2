import Formal.SHIGURE.Part4.DoubleDescent.CopyReadFunctor

/-! # Restricting copies of Chapter 3 models

For the splitting argument in §10.1, a copy on a smaller context must use
the same labels as the restriction of the larger copy. The comparison below
records the carrier transports in both directions on every retained sort.
-/

noncomputable section
namespace SHIGURE.CopyRead
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- The Chapter 3 comparison identifies the two native reducts before copying. -/
private theorem underlying_restrict (h : V ≤ U) (A : Models U) :
    underlying (A.restrict h) = (namesOfLE h).restrict (underlying A) := by
  have e := read_res h
  rw [← restrictNativePresentation_eq h] at e
  exact congrArg (fun F : Models U ⥤ Model (theory V) => (F.obj A).obj) e

/-- Transport of a copied structure acts on locally constant sections by
transporting each native label. -/
private theorem constant_eqToHom_onSort (S : Scheme.{u}) {sig : Signature.{u}}
    {M N : Structure sig} (e : M = N) (s : sig.SortType) :
    (eqToHom (congrArg (constantStructure S) e)).onSort s =
      constantCarrierMap S (cast (congrArg (fun A => A.carrier s) e)) := by
  cases e
  ext T a
  rfl

variable (S : Scheme.{u}) (h : V ≤ U) (A : Models U)

/-- Compare the native and sheaf reducts on an overlap of the declaration
cover in §10.1, using the Part II comparison for constant structures. -/
def restriction :
    copied S (A.restrict h) ≅ restrictDeclarations (namesOfLE h) (copied S A) :=
  eqToIso (congrArg (constantStructure S) (underlying_restrict h A)) ≪≫
    (restrictDeclarationsConstantIso (namesOfLE h) (underlying A) S).symm

/-- The forward comparison reads each retained label in the ambient carrier. -/
theorem restriction_hom (s : SortName V) :
    (restriction S h A).hom.onSort s =
      constantCarrierMap S (cast (A.obj.restrict_carrier h s.property)) := by
  change (eqToHom (congrArg (constantStructure S) (underlying_restrict h A))).onSort s ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact constant_eqToHom_onSort S (underlying_restrict h A) s

/-- The inverse returns the same label to the native reduct on the overlap. -/
theorem restriction_inv (s : SortName V) :
    (restriction S h A).inv.onSort s =
      constantCarrierMap S (cast (A.obj.restrict_carrier h s.property).symm) := by
  change 𝟙 _ ≫ (eqToHom (congrArg (constantStructure S) (underlying_restrict h A).symm)).onSort s = _
  rw [Category.id_comp]
  exact constant_eqToHom_onSort S (underlying_restrict h A).symm s

end SHIGURE.CopyRead
