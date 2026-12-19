import Formal.SHIGURE.Part5.Transport.CompatibilityNames

/-!
# 構成14.10c　任意の固定部分上の理論代表と導出族の存在

## Implementation notes

固定先の延長や共通の理論射がなくても、商の射を個別に持ち上げられる。ここでは代表の存在を示す。
小さい文脈への制限に使うときは、指定した代表と選んだ導出そのものの支持を検査する。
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
/-- 商で等しい代表から実際の相互導出を選ぶ。 -/
def trees {P Q : PrimitivePresentation.{u}} {a b : Interpretation P.theory Q.theory}
    (h : Theory.ofInterpretation a = Theory.ofInterpretation b) :
    ComparisonWitness (P := P) (Q := Q) a b :=
  let e := (Theory.ofInterpretation_eq_iff a b).1 h
  { sorts := e.onSort_eq
    operation o := ⟨Classical.choice (e.translation_equivalent.1 o).1,
      Classical.choice (e.translation_equivalent.1 o).2⟩
    relation r := ⟨Classical.choice (e.translation_equivalent.2.1 r).1,
      Classical.choice (e.translation_equivalent.2.1 r).2⟩
    partialDomain p := ⟨Classical.choice (e.translation_equivalent.2.2 p).1,
      Classical.choice (e.translation_equivalent.2.2 p).2⟩ }

variable (X : J ⥤ TotalCategory (polynomialTotalSemantics R))

/-- 法則名を揃えた後の理論図式。 -/
def theory : J ⥤ PolynomialTheory.{u} :=
  (X ⋙ byName R) ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)

/-- 各辺および各同定の成分の実際の代表。 -/
def pick {i j : J} (f : i ⟶ j) :
    Interpretation (presentation (X.obj i).base).theory (presentation (X.obj j).base).theory :=
  Quotient.out ((theory X).map f).hom

/-- 選んだ代表の商は与えられた翻訳。 -/
theorem pick_eq {i j : J} (f : i ⟶ j) :
    Theory.ofInterpretation (pick X f) = ((theory X).map f).hom :=
  Quotient.out_eq _

/-- 成分ごとの翻訳と構成7.5の単位・合成の導出。 -/
def choices : SetTheory.ChosenInterpretations.{u,v,w,0} J where
  presentation j := presentation (X.obj j).base
  rep f := pick X f
  unit i := trees (P := presentation (X.obj i).base) (Q := presentation (X.obj i).base)
    ((pick_eq X (𝟙 i)).trans (congrArg (fun a => a.hom) ((theory X).map_id i)))
  composition {i j l} f g := trees (P := presentation (X.obj i).base)
    (Q := presentation (X.obj l).base) (by
      refine (pick_eq X (f ≫ g)).trans ?_
      rw [CategoryTheory.Functor.map_comp]
      exact congrArg₂ (fun a b => a ≫ b) (pick_eq X f).symm (pick_eq X g).symm)
  identificationIndex := Empty
  identificationSource e := nomatch e
  identificationTarget e := nomatch e
  identificationLeft e := nomatch e
  identificationRight e := nomatch e
  identification e := nomatch e

/-- 必須名の付与後も関係は空。 -/
instance choicesRel (j : J) : IsEmpty ((choices X).presentation j).signature.Rel :=
  (X.obj j).base.property.1

/-- 必須名の付与後も部分演算は空。 -/
instance choicesPartial (j : J) : IsEmpty ((choices X).presentation j).signature.Partial :=
  (X.obj j).base.property.2

/-- 任意の固定同定を含む図式で、代表の表示条件は実現できる。 -/
theorem choices_eq : theory X = original (choices X) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ObjectProperty.hom_ext _ (pick_eq X f).symm

end SHIGURE.Transport.Constraint.Compatibility.Supported
