import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLoci
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.AffineAlgebraPoints

/-! # The affine scheme and groupoid presentations of the original finite conditions

The chart of each original translation and endpoint theory identification
is a whole affine scheme over the common coefficient ring. Its points recover
the original candidate coefficient map and the chosen endpoint identification.

## Implementation notes

The coefficient map of a chart point is its restriction along the chart's
algebra tower. Using full faithfulness of Spec recovers the given test algebra
directly. The groupoid uses the comparisons of the coordinate presentation
along the resulting point equivalence, so that changing the point presentation
retains every original comparison, including those between different components.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory

section AlgebraTower

variable {R A B S : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  [Algebra R A] [Algebra A B] [Algebra R S]

/-- Read the underlying ring map using the algebra induced by the stored
coefficient point. -/
private def towerPointRingHom
    (x : Σ f : A →ₐ[R] S, letI : Algebra A S := f.toRingHom.toAlgebra; B →ₐ[A] S) :
    B →+* S := by
  letI : Algebra A S := x.1.toRingHom.toAlgebra
  exact x.2.toRingHom

/-- The underlying ring map determines both the coefficient restriction and
the map over that restriction. -/
private theorem towerPoint_ext
    (x y : Σ f : A →ₐ[R] S, letI : Algebra A S := f.toRingHom.toAlgebra; B →ₐ[A] S)
    (h : towerPointRingHom x = towerPointRingHom y) : x = y := by
  have hf : x.1 = y.1 := by
    apply AlgHom.ext
    intro a
    calc
      x.1 a = towerPointRingHom x (algebraMap A B a) := by
        letI : Algebra A S := x.1.toRingHom.toAlgebra
        exact (x.2.commutes a).symm
      _ = towerPointRingHom y (algebraMap A B a) := RingHom.congr_fun h _
      _ = y.1 a := by
        letI : Algebra A S := y.1.toRingHom.toAlgebra
        exact y.2.commutes a
  rcases x with ⟨f, x⟩
  rcases y with ⟨g, y⟩
  change f = g at hf
  subst g
  letI : Algebra A S := f.toRingHom.toAlgebra
  exact Sigma.ext rfl (heq_of_eq (AlgHom.coe_ringHom_injective h))

/-- Split an R-algebra point of a chart into its coefficient map and its
point over that coefficient map. Both maps retain the original ring hom. -/
private def towerPointEquiv :
    letI : Algebra R B := Algebra.compHom B (algebraMap R A)
    (B →ₐ[R] S) ≃
      (Σ f : A →ₐ[R] S, letI : Algebra A S := f.toRingHom.toAlgebra; B →ₐ[A] S) := by
  letI : Algebra R B := Algebra.compHom B (algebraMap R A)
  exact {
    toFun := fun p =>
      let f : A →ₐ[R] S := ⟨p.toRingHom.comp (algebraMap A B), p.commutes⟩
      letI : Algebra A S := f.toRingHom.toAlgebra
      ⟨f, ⟨p.toRingHom, fun _ => rfl⟩⟩
    invFun := fun x => by
      letI : Algebra A S := x.1.toRingHom.toAlgebra
      exact ⟨x.2.toRingHom,
        fun r => (x.2.commutes (algebraMap R A r)).trans (x.1.commutes r)⟩
    left_inv := fun _ => AlgHom.coe_ringHom_injective rfl
    right_inv := fun x => towerPoint_ext _ x rfl }

end AlgebraTower

namespace PolynomialEvaluationChart

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] (C : PolynomialEvaluationChart A)

/-- View the relative chart over the common coefficient scheme by composing
its two structural maps. This is the affine component of the chart assertion
after Corollary 8.9. -/
def schemeOverBase : Over (Spec (CommRingCat.of R)) :=
  letI : Algebra R C.CoordinateRing := Algebra.compHom C.CoordinateRing (algebraMap R A)
  specOver (k := R) C.CoordinateRing

/-- Points of the whole chart over R recover the coefficient map and the
conditional tuple over it, with inverse variables recovered by `pointEquiv`. -/
def affineSchemePointEquiv :
    (specOver (k := R) S ⟶ C.schemeOverBase (R := R)) ≃
      (Σ f : A →ₐ[R] S, letI : Algebra A S := f.toRingHom.toAlgebra; C.Point (R := S)) := by
  letI : Algebra R C.CoordinateRing := Algebra.compHom C.CoordinateRing (algebraMap R A)
  exact (affineAlgebraPointEquiv (R := R) C.CoordinateRing S).trans
    ((towerPointEquiv (R := R) (A := A) (B := C.CoordinateRing) (S := S)).trans
      (Equiv.sigmaCongrRight (fun f => by
        letI : Algebra A S := f.toRingHom.toAlgebra
        exact C.pointEquiv)))

/-- Precomposition along any affine test map transports the original
coefficient restriction and each coordinate of the conditional tuple. -/
theorem affineSchemePointEquiv_precomp
    {S' : Type u} [CommRing S'] [Algebra R S'] (g : S →ₐ[R] S')
    (p : specOver (k := R) S ⟶ C.schemeOverBase (R := R)) :
    let x := C.affineSchemePointEquiv p
    letI : Algebra A S := x.1.toRingHom.toAlgebra
    letI : Algebra A S' := (g.comp x.1).toRingHom.toAlgebra
    let gA : S →ₐ[A] S' := ⟨g.toRingHom, fun _ => rfl⟩
    C.affineSchemePointEquiv (specOverMap g ≫ p) = ⟨g.comp x.1, C.mapPoint gA x.2⟩ := by
  letI : Algebra R C.CoordinateRing := Algebra.compHom C.CoordinateRing (algebraMap R A)
  let readout : (C.CoordinateRing →ₐ[R] S') →
      (Σ f : A →ₐ[R] S', letI : Algebra A S' := f.toRingHom.toAlgebra; C.Point (R := S')) :=
    fun b => Equiv.sigmaCongrRight
      (fun f : A →ₐ[R] S' => by
        letI : Algebra A S' := f.toRingHom.toAlgebra
        exact C.pointEquiv (R := S'))
      ((towerPointEquiv (R := R) (A := A) (B := C.CoordinateRing) (S := S')) b)
  exact congrArg readout (affineAlgebraPointEquiv_precomp (R := R) C.CoordinateRing p g)

end PolynomialEvaluationChart

namespace FinitePolynomialConditionalAffine

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialTotalTerminals PolynomialSupportedTerminals
  FinitePolynomialEndpointAbsolute FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

/-- Each translation and endpoint theory identification indexes an affine
component over R. The original coefficient point is read from the scheme point. -/
abbrev FiniteConditionalSchemePoint :=
  Σ i : I, Σ τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base,
      specOver (k := R) S ⟶
        (componentConditionalChart P Q same edge side a polynomials equations units i τ).schemeOverBase
          (R := R)

/-- Recover the original finite conditional coordinates from the points of
the affine components in the chart assertion after Corollary 8.9. -/
def finiteConditionalSchemePointEquiv :
    FiniteConditionalSchemePoint (S := S) P Q same edge side a polynomials equations units ≃
      FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units :=
  Equiv.sigmaCongrRight (fun i => Equiv.sigmaCongrRight (fun τ =>
    PolynomialEvaluationChart.affineSchemePointEquiv (R := R) (S := S)
      (componentConditionalChart P Q same edge side a polynomials equations units i τ)))

variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

/-- The basis-forgetting groupoid of the affine components retains every
original comparison of the corresponding finite conditional tuples. -/
abbrev FiniteConditionalSchemeGroupoid :=
  letI := indexedSemanticGroupoid (R := S) P Q same T
  InducedCategory
    (FiniteConditionalGroupoid (S := S) P Q same T edge side a polynomials equations units invariant)
    (finiteConditionalSchemePointEquiv (S := S) P Q same edge side a polynomials equations units)

/-- Corollary 8.9's finite chart presentation recovers Construction 8.8 from
actual relative spectrum points and every original comparison. -/
def finiteConditionalSchemeEquivalence :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    FiniteConditionalSchemeGroupoid (S := S) P Q same T edge side a polynomials equations units invariant ≌
      FinitePolynomialConditional.Solutions (R := S) P Q same T edge side
        (fixedAtTest (S := S) a)
        (polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant)
        (PolynomialEvaluationChart.valueLocus equations units S) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  let e : FiniteConditionalSchemePoint (S := S) P Q same edge side a polynomials equations units ≃
      FiniteConditionalGroupoid (S := S) P Q same T edge side a polynomials equations units invariant :=
    finiteConditionalSchemePointEquiv (S := S) P Q same edge side a polynomials equations units
  exact (inducedObjectEquivalence e).trans
    (finiteConditionalEquivalence (S := S) P Q same T edge side a polynomials equations units invariant)

end FinitePolynomialConditionalAffine

end SHIGURE.ConstrainedChanges
