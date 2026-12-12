import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCommaTransport

/-! # Theorem 7.6 for a fixed quotient-compatible copying interpretation

## Implementation notes

Use the entire shared native structure and its actual fixed arrows. The
quotient triangle suffices for the restricted pullback, even if the chosen
representative does not preserve the shared syntax literally. The strict
fiber is taken over both original endpoints of the resulting comma core.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

open AlgebraicGeometry CategoryTheory

variable {S T : Theory.{u}} {K : Signature.{u}} {X : Scheme.{u}}
  {i : Interpretation S T} {left : Subsignature K S.signature}
  {right : Subsignature K T.signature}
  (kept : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right)
  (data : SheafStructure K (Scheme.zariskiTopology.over X))

/-- Construction 7.5 retains the fixed sorts by the quotient triangle. -/
private theorem shared_sorts
    (triangle : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right) :
    i.onSort ∘ left.val.onSort = right.val.onSort := by
  have eq : left.val.ambientHom ≫ Theory.ofInterpretation i = right.val.ambientHom := triangle
  have sorts := congrArg Theory.sortMap eq
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap, SignatureNames.ambientHom_sortMap] at sorts
  exact sorts

/-- Theorem 7.6 uses pullback on every fixed native map, with no choice of proof tree. -/
def quotientPullback :
    FixedCopyingModel (S := T) right data ⥤ FixedCopyingModel (S := S) left data where
  obj B := fixedQuotientEndpoint kept B
  map {A B} f := FixedCopyingModel.Hom.mk ((pullback i X).map (FixedCopyingModel.Hom.modelHom f))
    ((HasSharedIdentity.iff_fixes (fixedQuotientEndpoint kept A) (fixedQuotientEndpoint kept B) _).mp
      (HasSharedIdentity.interpretation (i := i) (shared_sorts kept)
        ((HasSharedIdentity.iff_fixes A B _).mpr (FixedCopyingModel.Hom.fixes f))))
  map_id A := FixedCopyingModel.Hom.ext ((pullback i X).map_id A.model)
  map_comp f g := FixedCopyingModel.Hom.ext ((pullback i X).map_comp
    (FixedCopyingModel.Hom.modelHom f) (FixedCopyingModel.Hom.modelHom g))

/-- All sheaf maps fulfilling the primitive equations and the shared identity. -/
abbrev readFixed (A : FixedCopyingModel (S := S) left data)
    (B : FixedCopyingModel (S := T) right data) :
    FixedPrimitiveModelMap i left data A B.model (fixedQuotientEndpoint kept B).fixed ≃
      (A ⟶ (quotientPullback kept data).obj B) :=
  fixedPrimitiveHomEquiv i left data A B.model (fixedQuotientEndpoint kept B).fixed

local notation "readH" => readFixed kept data
local notation "mixed" => FixedPrimitiveChange.ComparisonGroupoid readH

/-- Theorem 7.6 with the original shared structure fixed at both independent endpoints. -/
def comparisonEquivalence :
    mixed ≌ Core (Comma (𝟭 (FixedCopyingModel (S := S) left data)) (quotientPullback kept data)) :=
  FixedPrimitiveChange.comparisonEquivalence readH

/-- The actual carrier squares classify all fixed comparisons of Construction 7.5. -/
def comparisonHomEquiv (P Q : mixed) :
    FixedPrimitiveChange.Comparison (X := P) (Y := Q) (fun a b =>
      ∀ s, (FixedCopyingModel.Hom.modelHom a.hom).hom.onSort s ≫ Q.state.val.val s =
        P.state.val.val s ≫ (FixedCopyingModel.Hom.modelHom b.hom).hom.onSort (i.onSort s)) ≃
      (P ⟶ Q) := by
  apply FixedPrimitiveChange.Comparison.homEquiv readH
  intro a b
  constructor
  · intro sq
    apply FixedCopyingModel.Hom.ext
    apply ObjectProperty.hom_ext
    apply SheafStructure.Hom.ext
    funext s
    exact sq s
  · intro sq s
    exact congrArg (fun f : P.source ⟶ (quotientPullback kept data).obj Q.target =>
      (FixedCopyingModel.Hom.modelHom f).hom.onSort s) sq

/-- Theorem 7.6 at literal endpoints recovers all native fixed morphisms. -/
def strictEndpointEquivalence (A : FixedCopyingModel (S := S) left data)
    (B : FixedCopyingModel (S := T) right data) :
    FixedPrimitiveChange.StrictEndpointFiber readH A B ≌
      Discrete (A ⟶ (quotientPullback kept data).obj B) :=
  FixedPrimitiveChange.strictEndpointEquivalence readH A B

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory SharedPrimitiveChange

variable {J : Type j} [Category.{h} J] {D : ChosenInterpretations.{u} J}
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  {names : SharedNames D U K} {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}

/-- Strict recovery on an original mixed change agrees with its actual total state map. -/
theorem FixedRawChange.strictEndpoint_state (P : FixedRawChange D names data) :
    let i := (U.property.representative P.theoryArrow).restrictedInterpretation
    let read := readFixed (i := i) P.shared data
    let E := strictEndpointEquivalence (i := i) P.shared data P.sourceModel P.targetModel
    FixedCopyingModel.Hom.modelHom
      (E.functor.obj (FixedPrimitiveChange.strictEndpointState read P.comparison)).as =
        P.totalHom.fiber :=
  congrArg FixedCopyingModel.Hom.modelHom
    (FixedPrimitiveChange.strictEndpointHom_ofState
      (readFixed (i := (U.property.representative P.theoryArrow).restrictedInterpretation)
        P.shared data) P.comparison)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

open AlgebraicGeometry CategoryTheory SetTheory DeclarationContext

variable {S T : Theory.{u}} {K : Signature.{u}} {X Y : Scheme.{u}}
  {i : Interpretation S T} {left : Subsignature K S.signature}
  {right : Subsignature K T.signature}
  (kept : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right)
  (data : SheafStructure K (Scheme.zariskiTopology.over X))

/-- Reflect the two functor squares in Theorem 7.6 by forgetting to the original models. -/
private theorem reflect_square {C : Type*} [Category* C]
    {L M : C ⥤ FixedCopyingModel (S := S) left data}
    (eq : L ⋙ FixedCopyingModel.forget = M ⋙ FixedCopyingModel.forget) : L = M := by
  refine CategoryTheory.Functor.ext (fun A => FixedCopyingModel.eq_of_model_eq (Functor.congr_obj eq A)) ?_
  intro A B f
  apply (FixedCopyingModel.forget (S := S) (names := left) (data := data)).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom eq f

/-- The original χ restricts to all independently specified fixed endpoints. -/
theorem coefficient_square_fixed (b : Y ⟶ X) :
    quotientPullback kept data ⋙ FixedCopyingModel.coefficient b =
      FixedCopyingModel.coefficient b ⋙ quotientPullback kept (Copying.restrictStructure b data) := by
  apply reflect_square _
  exact congrArg (fun F => FixedCopyingModel.forget (S := T) (names := right) (data := data) ⋙ F)
    (CopyingTheory.coefficient_square i b)

/-- The retained translation syntax supplies the context square for one interpretation,
without completing the two contexts to a whole family. -/
theorem context_square_fixed {P Q : PrimitivePresentation.{u}}
    {w : Interpretation P.theory Q.theory}
    {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (hU : U' ≤ U) (hV : V' ≤ V)
    (small : RepresentativeSupported w U' V') (large : RepresentativeSupported w U V)
    {l : Subsignature K (Selected.theory U).signature}
    {r : Subsignature K (Selected.theory V).signature}
    {l' : Subsignature K (Selected.theory U').signature}
    {r' : Subsignature K (Selected.theory V').signature}
    (upper : PreservesSharedTheoryTriangle (Theory.ofInterpretation large.restrictedInterpretation) l r)
    (lower : PreservesSharedTheoryTriangle (Theory.ofInterpretation small.restrictedInterpretation) l' r')
    (source : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation hU)) l' l)
    (target : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation hV)) r' r) :
    quotientPullback upper data ⋙ quotientPullback source data =
      quotientPullback target data ⋙ quotientPullback lower data := by
  have native := CopyingTheory.context_square (B := X) hU hV large.restrictedInterpretation
    small.restrictedInterpretation (small.nested_sort_square large hU hV)
    (small.nested_formula_square large hU hV)
  rw [← contextInterpretation_copying hU X, ← contextInterpretation_copying hV X] at native
  apply reflect_square _
  exact congrArg (fun F => FixedCopyingModel.forget (S := Selected.theory V)
    (names := r) (data := data) ⋙ F) native

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

namespace SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange

open AlgebraicGeometry CategoryTheory SetTheory DeclarationContext

variable {S T : Theory.{u}} {K : Signature.{u}} {X Y : Scheme.{u}}
  {i : Interpretation S T} {left : Subsignature K S.signature}
  {right : Subsignature K T.signature}
  (kept : PreservesSharedTheoryTriangle (Theory.ofInterpretation i) left right)
  (data : SheafStructure K (Scheme.zariskiTopology.over X))

/-- Consume the native coefficient comparison on both fixed endpoints and every raw comparison. -/
def coefficientEvaluation (b : Y ⟶ X) :=
  FixedPrimitiveChange.transportEvaluation (readFixed kept data)
    (readFixed kept (Copying.restrictStructure b data))
    (FixedCopyingModel.coefficient b) (FixedCopyingModel.coefficient b)
    (eqToIso (coefficient_square_fixed kept data b))

/-- The actual sheaf coefficient restriction and the original χ evaluate at strict endpoints. -/
theorem coefficientStrictRead (b : Y ⟶ X) {A : FixedCopyingModel (S := S) left data}
    {B : FixedCopyingModel (S := T) right data}
    (P : FixedPrimitiveChange.StrictEndpointFiber (readFixed kept data) A B) :
    FixedPrimitiveChange.strictEndpointHom (readFixed kept (Copying.restrictStructure b data))
      (FixedPrimitiveChange.strictTransport (readFixed kept data)
        (readFixed kept (Copying.restrictStructure b data))
        (FixedCopyingModel.coefficient b) (FixedCopyingModel.coefficient b)
        (eqToIso (coefficient_square_fixed kept data b)) P) =
      (FixedCopyingModel.coefficient b).map (FixedPrimitiveChange.strictEndpointHom (readFixed kept data) P) ≫
        (eqToIso (coefficient_square_fixed kept data b)).hom.app B :=
  FixedPrimitiveChange.strictTransport_read (readFixed kept data)
    (readFixed kept (Copying.restrictStructure b data))
    (FixedCopyingModel.coefficient b) (FixedCopyingModel.coefficient b)
    (eqToIso (coefficient_square_fixed kept data b)) P

/-- Consume the supported two-context restriction on all comparisons of the fixed interpretation. -/
def contextEvaluation {P Q : PrimitivePresentation.{u}}
    {w : Interpretation P.theory Q.theory}
    {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (hU : U' ≤ U) (hV : V' ≤ V)
    (small : RepresentativeSupported w U' V') (large : RepresentativeSupported w U V)
    {l : Subsignature K (Selected.theory U).signature}
    {r : Subsignature K (Selected.theory V).signature}
    {l' : Subsignature K (Selected.theory U').signature}
    {r' : Subsignature K (Selected.theory V').signature}
    (upper : PreservesSharedTheoryTriangle (Theory.ofInterpretation large.restrictedInterpretation) l r)
    (lower : PreservesSharedTheoryTriangle (Theory.ofInterpretation small.restrictedInterpretation) l' r')
    (source : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation hU)) l' l)
    (target : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation hV)) r' r) :=
  FixedPrimitiveChange.transportEvaluation (readFixed upper data) (readFixed lower data)
    (quotientPullback source data) (quotientPullback target data)
    (eqToIso (context_square_fixed data hU hV small large upper lower source target))

end SHIGURE.SemanticChanges.CopyingTheory.SharedPrimitiveChange
