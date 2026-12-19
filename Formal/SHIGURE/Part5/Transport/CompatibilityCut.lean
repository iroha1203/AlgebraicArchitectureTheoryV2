import Formal.SHIGURE.Part5.Transport.CompatibilityLift

/-!
# 構成14.10c　固定部分上だけで行う宣言制限

## Implementation notes

各射の代表の支持から自然線形写像を制限する。理論の等式には元の導出木を保持する閉性を使う。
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
variable (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
/-- 原始表示の各理論と指定された代表の商による多項式理論図式。 -/
def original : J ⥤ PolynomialTheory.{u} where
  obj i := ⟨(D.presentation i).theory, inferInstance, inferInstance⟩
  map f := ObjectProperty.homMk (Theory.ofInterpretation (D.rep f))
  map_id i := ObjectProperty.hom_ext _ (D.theoryFunctor.map_id i)
  map_comp f g := ObjectProperty.hom_ext _ (D.theoryFunctor.map_comp f g)

variable (C : D.ClosedContextFamily) (X : Row R (original D))

/-- 各頂点の保持モデル。 -/
def cutModel (j : J) : NaturalModels R ((chosenTheory D C).obj j).obj :=
  ⟨(fun s => (X.model j).1 s.val), (ambientModelSelect (X.model j).2 (C.val j))⟩

/-- 保持点を元の点として読む。 -/
def cutPoint (j : J) (L : Type u) :
    Points L (R := R) ⟨(chosenTheory D C).obj j, cutModel D C X j⟩ →
      Points L ((diagram X).obj j)
  | ⟨s,x⟩ => ⟨s.val,x⟩

/-- 保持点のラベルと座標を回収できる。 -/
theorem cutPoint_injective (j : J) (L : Type u) :
    Function.Injective (cutPoint D C X j L) := by
  intro ⟨s,x⟩ ⟨t,y⟩ same
  have sorts : s = t := Subtype.ext (congrArg Sigma.fst same)
  cases sorts
  exact congrArg (fun z => (⟨s,z⟩ : Points L (R := R)
    ⟨(chosenTheory D C).obj j, cutModel D C X j⟩)) (eq_of_heq (Sigma.mk.inj same).2)

/-- 保持した代表上で実際の状態写像を制限する。 -/
def cutAct {i j : J} (f : i ⟶ j) :
    (⟨(chosenTheory D C).obj i, cutModel D C X i⟩ :
      TotalCategory (polynomialTotalSemantics R)) ⟶
    ⟨(chosenTheory D C).obj j, cutModel D C X j⟩ :=
  ⟨(chosenTheory D C).map f,
    naturalChangeHomEquiv (C.property.representative f).restrictedInterpretation _ _
      (ambientSelectedChange (C.property.representative f)
        (readChange (T := (original D).obj i) (U := (original D).obj j)
          (D.rep f) (X.act f) (X.over f)))⟩

/-- 全ての代数で各射のラベルとベクトルがそのまま残る。 -/
theorem cut_points {i j : J} (f : i ⟶ j) (L : Type u) [CommRing L] [Algebra R L] s x :
    PolynomialIndexedPoints.map L (cutAct D C X f) ⟨s,x⟩ =
      ⟨(C.property.representative f).restrictedInterpretation.onSort s,
        (readChange (T := (original D).obj i) (U := (original D).obj j)
          (D.rep f) (X.act f) (X.over f)).val.app L s.val x⟩ := rfl

/-- 支持を持つ図式の宣言制限。 -/
def cut : Row R (chosenTheory D C) :=
  assemble X (cutModel D C X) (cutPoint D C X) (cutPoint_injective D C X)
    (cutAct D C X) (fun _ => rfl) (by
      intro i j f L _ _ p
      rcases p with ⟨s,x⟩
      exact (readChange_points (T := (original D).obj i) (U := (original D).obj j)
        (D.rep f) (X.act f) (X.over f) L s.val x).symm)

end SHIGURE.Transport.Constraint.Compatibility.Supported
