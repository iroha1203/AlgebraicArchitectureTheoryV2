import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback

/-! # Descent of interpreted changes with arithmetic Laws at both endpoints

## Implementation notes

In Proposition 7.9(3) the Law families constrain the two independently varying
models. The dependent pair retains the original change on their underlying
models. Choosing new endpoints via an abstract inverse equivalence would
require transporting the change and all its comparisons to those choices.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {sigS sigT : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  {IS IT JS JT : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  (c : R →+* Γ(X, ⊤)) (LS : JS → ArithmeticEquation R sigS) (LT : JT → ArithmeticEquation R sigT)
  (cover : FppfCover.{u,v} X)
  (DS : (arithmeticLocalProperty ES m dA c LS cover).FullSubcategory)
  (DT : (arithmeticLocalProperty ET n dB c LT cover).FullSubcategory)
  (i : Interpretation (equationTheory ES) (equationTheory ET))
  (L : ∀ r, SheafPolynomialChange i (DS.obj.obj r) (DT.obj.obj r))
  (compatible : PolynomialMixedCompatible ES ET m n dA dB cover DS.obj DT.obj i L)

/-- Proposition 7.9(3). The local Laws descend on the actual endpoints of the
change obtained from the ordinary transition squares, for arbitrary linear maps. -/
def arithmeticMixedDescendedObject :
    Σ A : (arithmeticModelProperty ES m dA c LS).FullSubcategory,
      Σ B : (arithmeticModelProperty ET n dB c LT).FullSubcategory,
        SheafPolynomialChange i A.obj B.obj :=
  ⟨⟨polynomialDescendedModel ES m dA cover DS.obj,
      polynomialDescendedModel_arithmetic ES m dA c LS cover DS.obj DS.property⟩,
    ⟨polynomialDescendedModel ET n dB cover DT.obj,
      polynomialDescendedModel_arithmetic ET n dB c LT cover DT.obj DT.property⟩,
    polynomialMixedDescendedChange ES ET m n dA dB cover DS.obj DT.obj i L compatible⟩

local notation "W₀" => arithmeticMixedDescendedObject ES ET m n dA dB c LS LT cover DS DT i L compatible

/-- The two counits for Proposition 7.9(3) recover all original transition maps
in the full descent categories of models satisfying their respective Laws. -/
def arithmeticMixedDescendedObjectRecovery :
    ((arithmeticDescentFunctor ES m dA c LS cover).obj (W₀).1 ≅ DS) ×
      ((arithmeticDescentFunctor ET n dB c LT cover).obj (W₀).2.1 ≅ DT) :=
  ⟨ObjectProperty.isoMk _ (polynomialDescendedComparisonIso ES m dA cover DS.obj),
    ObjectProperty.isoMk _ (polynomialDescendedComparisonIso ET n dB cover DT.obj)⟩

/-- Proposition 7.9(3). Among all changes on these descended models, precisely
the generated change pulls back to the original whole local changes under the
two recovering model isomorphisms. No invertibility of the change is required. -/
theorem arithmeticMixedDescendedObject_recovers_iff
    (H : SheafPolynomialChange i (W₀).1.obj (W₀).2.1.obj) :
    (∀ r, SheafPolynomialChange.conjugateByModelIso
      (polynomialDescendedLocalModelIso ES m dA cover DS.obj r).symm
      (polynomialDescendedLocalModelIso ET n dB cover DT.obj r).symm
      (H.pullback (cover.f r)) = L r) ↔ H = (W₀).2.2 := by
  constructor
  · intro h
    apply polynomialMixedDescendedChange_unique ES ET m n dA dB cover DS.obj DT.obj i L compatible H
    intro r s
    let e := polynomialDescendedLocalModelIso ES m dA cover DS.obj r
    let f := polynomialDescendedLocalModelIso ET n dB cover DT.obj r
    have eq := (SheafPolynomialChange.conjugateByModelIso_symm_reverse e f
      (H.pullback (cover.f r))).symm.trans
        (congrArg (SheafPolynomialChange.conjugateByModelIso e f) (h r))
    exact congrFun (congrArg SheafPolynomialChange.onSort eq) s
  · rintro rfl r
    have eq : (W₀).2.2.pullback (cover.f r) =
        polynomialMixedNormalizedLocalChange ES ET m n dA dB cover DS.obj DT.obj i L r :=
      SheafPolynomialChange.ext (funext
        (polynomialMixedDescendedChange_onSort ES ET m n dA dB cover DS.obj DT.obj i L compatible r))
    rw [eq]
    exact polynomialMixedNormalizedLocalChange_inverse ES ET m n dA dB cover DS.obj DT.obj i L r

end SHIGURE.PolynomialRealizations
