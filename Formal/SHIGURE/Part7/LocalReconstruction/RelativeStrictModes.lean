import Formal.SHIGURE.Part7.LocalReconstruction.RelativeExactModes
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeNativeModes
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDomainModes
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSheafModes
import Formal.SHIGURE.Part7.LocalReconstruction.RelativePolynomialModes

/-! # Exact recovery of named changes in the modes of Equation (22.5)

## Implementation notes

The hypotheses for reading arbitrary admissibility predicates must
come from the primitive model comparison. The first results supply
the required functor equalities for the previously constructed rows.
The public copying mode uses an inverse chosen by equivalence of
categories. Use its explicit readback on preserving carrier families
instead. This leaves the forward reading unchanged and restores the
actual names before testing any predicate. In particular no global
splitting or connectedness assumption on the coefficient is needed.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Relative.Modes

open CategoryTheory AlgebraicGeometry ConstrainedChanges SemanticChanges
open TensorRealization TensorDomains PolynomialRealizations Copying

/-- Fixed-theory models, changing interpretations, sheaf models and locally
split copying models all recover the complete original change groupoid. -/
theorem ordinary_changes :
    (∀ T : Theory.{u},
      (native T).changes.reading.functor ⋙ (native T).changes.reading.inverse = 𝟭 _) ∧
    (total.{u}).changes.reading.functor ⋙ (total.{u}).changes.reading.inverse = 𝟭 _ ∧
    (∀ (T : Theory.{u}) {C : Type v} [Category.{w} C] (J : GrothendieckTopology C),
      (sheaf T J).changes.reading.functor ⋙ (sheaf T J).changes.reading.inverse = 𝟭 _) ∧
    (∀ (T : Theory.{u}) (X : Scheme.{u}),
      (copying T X).changes.reading.functor ⋙ (copying T X).changes.reading.inverse = 𝟭 _) := by
  refine ⟨fun T => (native T).changes_recovery (Row.ofIso_recovery (LocalModel.modelIso T)),
    (total.{u}).changes_recovery (Row.ofIso_recovery Translated.totalIso), ?_,
    fun T X => (copying T X).changes_recovery (Row.ofIso_recovery (CopyingTables.iso T X))⟩
  intro T C i J
  exact (sheaf T J).changes_recovery (Row.ofIso_recovery (SheafTables.Diagram.modelIso T J))

/-- Equation subfunctors require no restriction on a separate theory.
The two natural polynomial readings use their own signature hypotheses. -/
theorem polynomial_changes :
    (∀ (R : Type u) [CommRing R] (T : Theory.{u}) [IsEmpty T.signature.Rel]
        [IsEmpty T.signature.Partial],
      (polynomial R T).changes.reading.functor ⋙ (polynomial R T).changes.reading.inverse = 𝟭 _) ∧
    (∀ (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] (X : Scheme.{u}),
      (polynomialSheaf T X).changes.reading.functor ⋙
        (polynomialSheaf T X).changes.reading.inverse = 𝟭 _) ∧
    (∀ (R : Type u) [CommRing R],
      (equations R).changes.reading.functor ⋙ (equations R).changes.reading.inverse = 𝟭 _) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R i T r p
    exact (polynomial R T).changes_recovery (Polynomial.ModelTable.reading_assembly R T)
  · intro T r p X
    exact (polynomialSheaf T X).changes_recovery (SheafPolynomial.ModelTable.reading_assembly X T)
  · intro R i
    exact (equations R).changes_recovery (Equation.reading_assembly R)

/-- All tensor modes recover arrows without assuming the changed map is invertible,
or that partial domains can be extended along every algebra map in the flat case. -/
theorem tensor_changes (R : Type u) [CommRing R] :
    (∀ {k : Type u} [CommRing k] [Algebra k R] (P : TensorTheory.Presentation k),
      (tensor P R).changes.reading.functor ⋙ (tensor P R).changes.reading.inverse = 𝟭 _) ∧
    (∀ σ : Signature.{u},
      (domains R σ).changes.reading.functor ⋙ (domains R σ).changes.reading.inverse = 𝟭 _ ∧
      (splitDomains R σ).changes.reading.functor ⋙ (splitDomains R σ).changes.reading.inverse =
        𝟭 _) ∧
    (∀ {k L : Type u} [CommRing k] [Algebra k R] (σ : Signature.{u}) (laws : L → TensorLaw k σ),
      (equationDomains R σ laws).changes.reading.functor ⋙
        (equationDomains R σ laws).changes.reading.inverse = 𝟭 _ ∧
      (splitEquationDomains R σ laws).changes.reading.functor ⋙
        (splitEquationDomains R σ laws).changes.reading.inverse = 𝟭 _) := by
  refine ⟨?_, fun σ => ⟨(domains R σ).changes_recovery (Object.reading_assembly R σ),
    (splitDomains R σ).changes_recovery (Row.ofIso_recovery (Extension.splitIso R σ))⟩, ?_⟩
  · intro k i a P
    exact (tensor P R).changes_recovery (Row.ofIso_recovery (TensorGraphs.modelIso P R))
  · intro k L i a σ laws
    exact ⟨(equationDomains R σ laws).changes_recovery (Row.ofIso_recovery (Equations.modelIso laws R)),
      (splitEquationDomains R σ laws).changes_recovery
        (Row.ofIso_recovery (Extension.splitLawIso laws R))⟩

/-- The actual Chapter 7 model row gives the same equality for changes at
any individual coefficient, independent of the chosen algebra homomorphisms. -/
theorem specified_changes {k : Type u} [CommRing k]
    (P : TensorTheory.Specified.Presentation k) (B : CommAlgCat.{u} k) :
    (specifiedDomains P B).changes.reading.functor ⋙
      (specifiedDomains P B).changes.reading.inverse = 𝟭 _ :=
  (specifiedDomains P B).changes_recovery (Row.ofIso_recovery (SpecifiedTables.modelIso P B))

section PublicCopying

variable (T : Theory.{u}) {base : CoefficientRing.{u}} (R : CoefficientAlgebra base)

/-- Compare the public carrier-diagram category and the sheaf category by
the actual preserving carrier families in both directions. -/
private def carrierIso :
    Cat.of ((copyingMode base T).Models R) ≅
      Cat.of (zariskiCopyingProperty T R.scalars.spec).FullSubcategory := by
  letI := R.scalars.ring
  exact {
    hom := (copyingModeModelComparison T R).toCatHom
    inv := (copyingModeModelReadback T R).toCatHom
    hom_inv_id := Cat.ext (show copyingModeModelComparison T R ⋙ copyingModeModelReadback T R =
      𝟭 _ from rfl)
    inv_hom_id := Cat.ext (copyingModeModelReadback_comp T R) }

/-- Keep the exact original carrier names for the public copying mode. -/
def exactCopyingCoefficient : ExactRow ((copyingMode base T).Models R) :=
  ExactRow.ofIso (carrierIso T R ≪≫ CopyingTables.iso T R.scalars.spec)

/-- The forward test is precisely the published comparison to the locally
split tables, on all states and maps. -/
theorem copying_reading :
    (exactCopyingCoefficient T R).val.reading.functor = (copyingCoefficient T R).reading.functor :=
  rfl

open Opposite

/-- Every graph family between locally split tables recovers a unique preserving
carrier family in the public mode. The test includes all sections on the big site. -/
theorem copying_carrier_arrow {A B : CopyingTables.Models T R.scalars.spec} (f : A ⟶ B) :
    let H := (exactCopyingCoefficient T R).val.reading.inverse
    ∃! g : H.obj A ⟶ H.obj B, ∀ (s : T.signature.SortType) (U : (Over R.scalars.spec)ᵒᵖ)
        (x : (A.obj.carrier s).val.obj U) (y : (B.obj.carrier s).val.obj U),
      (f.hom.val s).val.graph U x y ↔ (g.hom.val s).val.app U x = y := by
  intro H
  refine ⟨H.map f, fun s U x y => SheafGraph.mem_iff (f.hom.val s) U x y, fun g h => ?_⟩
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  funext s
  apply Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  ext x : 1
  exact (h s U x _).mp ((SheafGraph.mem_iff (f.hom.val s) U x _).mpr rfl)

end PublicCopying

end SHIGURE.Reconstruction.Relative.Modes
