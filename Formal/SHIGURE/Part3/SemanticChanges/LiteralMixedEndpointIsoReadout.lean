import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFunctors
import Mathlib.CategoryTheory.Iso

/-! # Endpoint isomorphisms of actual mixed comparisons

Construction 7.5 and Theorem 7.6 read a mixed comparison isomorphism as
isomorphisms of the two original fixed models of Definition 2.2.

## Implementation notes

The endpoint functors act on an actual mixed isomorphism using mathlib's
`Functor.mapIso`. Thus invertibility comes from the mixed comparison itself;
no invertibility condition is imposed on its interpreted H symbols. The
objects remain the complete `readSource` and `readTarget` fixed models.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5 reads the original source isomorphism from an actual mixed comparison. -/
def readSourceIso (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : readSource f D C ≅ readSource f D C' :=
  (readSourceFunctor f D).mapIso e

/-- Construction 7.5 independently reads the original target isomorphism from the same actual comparison. -/
def readTargetIso (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : readTarget f D C ≅ readTarget f D C' :=
  (readTargetFunctor f D).mapIso e

/-- Source-isomorphism API retains the entire original forward fixed arrow. -/
theorem readSourceIso_hom (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : (readSourceIso f D e).hom = readSourceMap f D e.hom := rfl

/-- Source-isomorphism API retains the entire original inverse fixed arrow. -/
theorem readSourceIso_inv (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : (readSourceIso f D e).inv = readSourceMap f D e.inv := rfl

/-- Target-isomorphism API independently retains the whole original forward fixed arrow. -/
theorem readTargetIso_hom (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : (readTargetIso f D e).hom = readTargetMap f D e.hom := rfl

/-- Target-isomorphism API independently retains the whole original inverse fixed arrow. -/
theorem readTargetIso_inv (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : (readTargetIso f D e).inv = readTargetMap f D e.inv := rfl

/-- Source-isomorphism point API gives the original actual forward component at every source value. -/
theorem readSourceIso_hom_apply (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') (s : P.theory.signature.SortType)
    (x : (readSource f D C).model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readSourceIso f D e).hom).hom.onSort s x =
      (FixedModel.Hom.modelHom e.hom).hom.onSort (leftSort P Q s) x :=
  readSourceMap_apply f D e.hom s x

/-- Source-isomorphism point API gives the original actual inverse component at every source value. -/
theorem readSourceIso_inv_apply (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') (s : P.theory.signature.SortType)
    (x : (readSource f D C').model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readSourceIso f D e).inv).hom.onSort s x =
      (FixedModel.Hom.modelHom e.inv).hom.onSort (leftSort P Q s) x :=
  readSourceMap_apply f D e.inv s x

/-- Target-isomorphism point API gives the independently interpreted actual forward component. -/
theorem readTargetIso_hom_apply (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') (s : Q.theory.signature.SortType)
    (x : (readTarget f D C).model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readTargetIso f D e).hom).hom.onSort s x =
      (FixedModel.Hom.modelHom e.hom).hom.onSort (rightSort P Q s) x :=
  readTargetMap_apply f D e.hom s x

/-- Target-isomorphism point API gives the independently interpreted actual inverse component. -/
theorem readTargetIso_inv_apply (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') (s : Q.theory.signature.SortType)
    (x : (readTarget f D C').model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readTargetIso f D e).inv).hom.onSort s x =
      (FixedModel.Hom.modelHom e.inv).hom.onSort (rightSort P Q s) x :=
  readTargetMap_apply f D e.inv s x

/-- Source-isomorphism API preserves the actual identity comparison. -/
theorem readSourceIso_refl (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    readSourceIso f D (Iso.refl C) = Iso.refl (readSource f D C) :=
  (readSourceFunctor f D).mapIso_refl C

/-- Target-isomorphism API independently preserves the actual identity comparison. -/
theorem readTargetIso_refl (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    readTargetIso f D (Iso.refl C) = Iso.refl (readTarget f D C) :=
  (readTargetFunctor f D).mapIso_refl C

/-- Source-isomorphism API retains comparison inversion. -/
theorem readSourceIso_symm (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : readSourceIso f D e.symm = (readSourceIso f D e).symm :=
  (readSourceFunctor f D).mapIso_symm e

/-- Target-isomorphism API independently retains comparison inversion. -/
theorem readTargetIso_symm (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : C ≅ C') : readTargetIso f D e.symm = (readTargetIso f D e).symm :=
  (readTargetFunctor f D).mapIso_symm e

/-- Source-isomorphism API preserves every composition of actual comparisons in its original order. -/
theorem readSourceIso_trans (f : P ⟶ Q) (D : Structure K) {C C' C'' : ComparisonFixedModel f D}
    (e : C ≅ C') (e' : C' ≅ C'') :
    readSourceIso f D (e ≪≫ e') = readSourceIso f D e ≪≫ readSourceIso f D e' :=
  (readSourceFunctor f D).mapIso_trans e e'

/-- Target-isomorphism API independently preserves every composition of actual comparisons. -/
theorem readTargetIso_trans (f : P ⟶ Q) (D : Structure K) {C C' C'' : ComparisonFixedModel f D}
    (e : C ≅ C') (e' : C' ≅ C'') :
    readTargetIso f D (e ≪≫ e') = readTargetIso f D e ≪≫ readTargetIso f D e' :=
  (readTargetFunctor f D).mapIso_trans e e'

end SHIGURE.SemanticChanges.LiteralMixed
