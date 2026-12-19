import Formal.SHIGURE.Part5.Transport.CompatibilityMarks
import Formal.SHIGURE.Part5.Transport.CompatibilityRowArrow
import Formal.SHIGURE.Part5.Transport.CompatibilityMeaning
import Formal.SHIGURE.Part5.Transport.ConstraintSelect

/-!
# 構成14.10c　生成辺の貼り合わせと実際の端点比較

## Implementation notes

制限の交換は図式上で証明済みである。生成辺での比較が既存の許容記録で指定した端点比較そのものであることを、
変更亜群から射の圏に戻して示す。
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
variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S] (P : Input k)

/-- 生成辺を実行圏で読む。 -/
def letter (e : P.shape.Edge) : Arrow P.shape.Execution :=
  Arrow.mk ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.2.2.toPath)

/-- 許容記録の意味射は実行図式で生成辺を読んだものと一致する。 -/
theorem letter_obj (e : P.shape.Edge) (x : Admitted P R) :
    ((Constraint.all P R).obj x).mapArrow.obj (letter P e) =
      ((meaning P R e).obj x).of := by
  let y := (realize P R).obj ((forget P R).obj x)
  exact congrArg Arrow.mk (run_generator (P.spec y.1) P.shape (P.same y.1) y.2 e)

/-- 等式による比較は同じ終点の標準比較に一致する。 -/
theorem read_standard {A : Type*} [Category A] {F G : J ⥤ A}
    {x y : Core (Arrow A)} {a : x ≅ y} (p : ∃ h : x = y, a = eqToIso h)
    (e : Arrow J) (q : F = G) (t : y.of = F.mapArrow.obj e) :
    HEq a.hom.iso (Arrow.isoOfNatIso (eqToIso q).symm e) := by
  obtain ⟨rfl,rfl⟩ := p
  subst G
  have u : (eqToIso (rfl : x = x)).hom.iso = Iso.refl x.of := rfl
  have v : Arrow.isoOfNatIso (eqToIso (rfl : F = F)).symm e =
      Iso.refl (F.mapArrow.obj e) := rfl
  rw [u,v,t]

/-- 構成14.10c で、等式から作った制限図式の交換比較は、生成辺で許容記録の端点比較になる。 -/
theorem endpoint_row (e : P.shape.Edge) (x : Admitted P R) (b : R →ₐ[k] S)
    {Y : P.shape.Execution ⥤ TotalCategory (polynomialTotalSemantics R)}
    {G : P.shape.Execution ⥤ TotalCategory (polynomialTotalSemantics S)}
    (m : Y = (Constraint.all P R).obj x) (n : Y ⋙ totalFunctor b.toRingHom = G) :
    HEq ((endpoints P e b).hom.app x).iso (Arrow.isoOfNatIso (eqToIso n).symm (letter P e)) := by
  subst Y
  exact read_standard (component (meaning_eq P e b) x) (letter P e) n
    (congrArg (totalFunctor b.toRingHom).mapArrow.obj (letter_obj P e x).symm)

end SHIGURE.Transport.Constraint.Compatibility.Supported
