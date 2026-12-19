import Formal.SHIGURE.Part5.Transport.CompatibilityRetained

/-!
# 構成14.10c　保持した法則と第8章の選択方程式

## Implementation notes

同じ法則族の二つの書き方を全圏の対象の等式に移す。点は法則の証明に依存しない。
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
/-- 同じ記号と階数の下で法則を書き換えても全ての点で同一の移送となる。 -/
theorem laws {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial] {N : Type u}
    {a c : N → Law σ} {n : σ.SortType → ℕ}
    {A : NaturalModel R ⟨σ,N,a⟩ n} {B : NaturalModel R ⟨σ,N,c⟩ n}
    (e : a = c) (p : A.val = B.val) :
    ∃ h : (⟨⟨⟨σ,N,a⟩,inferInstance,inferInstance⟩,⟨n,A⟩⟩ :
      TotalCategory (polynomialTotalSemantics R)) = ⟨⟨⟨σ,N,c⟩,inferInstance,inferInstance⟩,⟨n,B⟩⟩,
      ∀ (L : Type u) [CommRing L] [Algebra R L] x,
        PolynomialIndexedPoints.map L (eqToHom h) x = x := by
  subst c
  have t : A = B := Subtype.ext p
  subst B
  refine ⟨rfl,?_⟩
  intro L _ _ x
  exact congrFun (PolynomialIndexedPoints.map_id L _) x

variable {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
  {v : P.shape.Vertex}

/-- 記号の制限から直接作る頂点は、第8章の方程式による頂点である。 -/
theorem written (U : DeclarationContext (diagramPresentation P v)) (x : SemanticDiagram P R) :
    ∃ h : retained U (R := R) ⟨_,diagramAmbientModel x v⟩ = contextSelectedTotalModel x U,
      ∀ (L : Type u) [CommRing L] [Algebra R L] p,
        PolynomialIndexedPoints.map L (eqToHom h) p = p := by
  exact laws (σ := Selected.signature U)
    (A := ambientModelSelect (diagramAmbientModel x v) U)
    (B := selectedEquationModel U (ambientModelSelect (diagramAmbientModel x v) U))
    (funext fun l => (selectedEquation_toLaw U l).symm) rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
