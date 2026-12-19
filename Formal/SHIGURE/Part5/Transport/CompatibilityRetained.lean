import Formal.SHIGURE.Part5.Transport.CompatibilityNames

/-!
# 構成14.10c　異なる表示で保持した頂点の照合

## Implementation notes

同じ原始表示と宣言、同じ頂点モデルに由来する保持点の包含は、表示の等式に沿う移送と可換になる。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
variable {P Q : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- 原始表示を明記した全圏の頂点。 -/
def ambient (P : PrimitivePresentation.{u}) [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    (A : NaturalModels R P.theory) : TotalCategory (polynomialTotalSemantics R) :=
  ⟨⟨P.theory, inferInstance, inferInstance⟩, A⟩

/-- 各頂点での直接の制限。 -/
def retained (U : DeclarationContext P) (A : NaturalModels R P.theory) :
    TotalCategory (polynomialTotalSemantics R) :=
  ⟨⟨Selected.theory U, inferInstance, inferInstance⟩, ⟨_, ambientModelSelect A.2 U⟩⟩

/-- 元の頂点を明記して保持点を読む。 -/
def inc (U : DeclarationContext P) (A : NaturalModels R P.theory) (L : Type u) :
    Points L (retained U A) → Points L (ambient P A)
  | ⟨s,x⟩ => ⟨s.val,x⟩

/-- 元の表示と宣言が同じとき、保持頂点と包含を比較できる。 -/
theorem retained_match {U : DeclarationContext P} {V : DeclarationContext Q}
    {A : NaturalModels R P.theory} {B : NaturalModels R Q.theory}
    (p : P = Q) (q : HEq U V) (e : ambient P A = ambient Q B) :
    ∃ m : retained U A = retained V B, ∀ (L : Type u) [CommRing L] [Algebra R L] x,
      inc V B L (PolynomialIndexedPoints.map L (eqToHom m) x) =
        PolynomialIndexedPoints.map L (eqToHom e) (inc U A L x) := by
  subst Q
  have v := eq_of_heq q
  subst V
  have a : A = B := by
    unfold ambient at e
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.mk.inj e).2
  subst B
  refine ⟨rfl,?_⟩
  intro L _ _ x
  simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]

end SHIGURE.Transport.Constraint.Compatibility.Supported
