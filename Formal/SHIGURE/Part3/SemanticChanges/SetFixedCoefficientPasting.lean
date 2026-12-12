import Formal.SHIGURE.Part3.SemanticChanges.SetFixedPairPasting
import Formal.SHIGURE.Part3.SemanticChanges.FixedPrimitiveCoefficientPasting
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryTransportReadout

/-! # The constant coefficient action on the literal Set comparison groupoid

## Implementation notes

The identity index functor makes every original fixed translation
available. Applying the existing nominal coefficient family to this
index retains the literal model equivalence in Theorem 7.6.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.NativeSetFixedTheory
open CategoryTheory LiteralMixed FixedPrimitiveChange

variable {K : Signature.{u}} {B : Type*} [Category* B] (D : Structure K)
  {P Q : ClosedFixedTheory K} (f : P ⟶ Q) {R S T : B}

local notation "fam" => coefficientFamily (𝟭 (ClosedFixedTheory K)) D B

/-- Theorem 7.6. Every coefficient arrow acts by the actual identity
changes on the two fixed Set models and their pullback. -/
theorem fixedNominalAction (b : R ⟶ S) :
    (fam).fixedChange f b = nativeTransport (𝟭 _) (𝟭 _)
      (F := ClosedFixedTheory.pullback D f) (G := ClosedFixedTheory.pullback D f)
      (eqToIso (rfl : ClosedFixedTheory.pullback D f ⋙ 𝟭 _ = 𝟭 _ ⋙ ClosedFixedTheory.pullback D f)) := by
  unfold CoefficientTheoryFamily.fixedChange
  have h : (fam).interchange b f =
      eqToIso (rfl : ClosedFixedTheory.pullback D f ⋙ 𝟭 _ = 𝟭 _ ⋙ ClosedFixedTheory.pullback D f) := by
    apply Iso.ext
    apply NatTrans.ext
    funext A
    simp [CoefficientTheoryFamily.interchange, coefficientFamily, constantCoefficientFamily]
    rfl
  rw [h]
  rfl

/-- Theorem 7.6. Recover the coefficient unit through the original literal equivalence. -/
def fixedNominalUnit (R : B) :=
  (fam).fixedPresentationUnit f (fun _ => comparisonCoreEquivalence f D) R

/-- Theorem 7.6. The coefficient tower lifts to the actual literal comparison groupoid. -/
def fixedNominalComposition (b : R ⟶ S) (c : S ⟶ T) :=
  (fam).fixedPresentationComposition f (fun _ => comparisonCoreEquivalence f D) b c

/-- Theorem 7.6. Either order of the actual constant coefficient
action and a supported model square gives the same comparison after evaluation. -/
def fixedNominalMixed {P' Q' : ClosedFixedTheory K} (g : P' ⟶ Q')
    {L : P.fixedModels D ⥤ P'.fixedModels D} {M : Q.fixedModels D ⥤ Q'.fixedModels D}
    (square : ClosedFixedTheory.pullback D f ⋙ L = M ⋙ ClosedFixedTheory.pullback D g)
    (b : R ⟶ S) :=
  presentMixed (comparisonCoreEquivalence f D) (comparisonCoreEquivalence g D)
    (comparisonCoreEquivalence f D) (comparisonCoreEquivalence g D)
    (show nativeTransport L M (eqToIso square) ⋙ (fam).fixedChange g b ≅
        (fam).fixedChange f b ⋙ nativeTransport L M (eqToIso square) from by
      rw [fixedNominalAction D f b, fixedNominalAction D g b]
      exact nativeTransportMixedOfEq
        (F := ClosedFixedTheory.pullback D f) (G := ClosedFixedTheory.pullback D g)
        (G₁ := ClosedFixedTheory.pullback D f) (H := ClosedFixedTheory.pullback D g)
        (L := L) (R := M) (M := 𝟭 _) (S := 𝟭 _)
        (L₁ := 𝟭 _) (R₁ := 𝟭 _) (M₁ := L) (S₁ := M)
        square rfl rfl square rfl rfl)

end SHIGURE.SemanticChanges.NativeSetFixedTheory

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair
open CategoryTheory SetTheory DeclarationContext NativeSetTotalConsumers LiteralMixed FixedPrimitiveChange

variable {K : Signature.{u}} {P Q : PrimitivePresentation.{u}}
  {U V : DeclarationContext P} {X Y : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory} (D : Structure K)
  {a : Subsignature K (Selected.signature U)} {b : Subsignature K (Selected.signature V)}
  {x : Subsignature K (Selected.signature X)}
  {y : Subsignature K (Selected.signature Y)}
  {s : RepresentativeSupported I U X} {t : RepresentativeSupported I V Y}
  (small : a.val.ambientHom ≫ Theory.ofInterpretation s.restrictedInterpretation = x.val.ambientHom)
  (middle : b.val.ambientHom ≫ Theory.ofInterpretation t.restrictedInterpretation = y.val.ambientHom)

/-- Theorem 7.6. Apply the mixed comparison to the single supported
translation with arbitrary independent named inclusions. -/
def pairCoefficientContext {B : Type*} [Category* B] {R S : B}
    (h : U ≤ V) (k : X ≤ Y) (p : retainedContextNames h a = b) (q : retainedContextNames k x = y)
    (v : R ⟶ S) :=
  fixedNominalMixed D (arrowOfPair b y t middle) (arrowOfPair a x s small)
    (namedPairSquare D small middle h k p q) v

end SHIGURE.SemanticChanges.NativeSetFixedTheory.ContextPair
