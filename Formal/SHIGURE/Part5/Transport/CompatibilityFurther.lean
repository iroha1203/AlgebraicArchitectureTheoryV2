import Formal.SHIGURE.Part5.Transport.CompatibilityLift

/-!
# 構成14.10c　同一の代表族に沿う再制限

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
variable {C E : D.ClosedContextFamily} (h : C ≤ E) (X : Row R (chosenTheory D E))

/-- 各頂点の保持モデル。 -/
def furtherModel (j : J) : NaturalModels R ((chosenTheory D C).obj j).obj :=
  ⟨(fun s => (X.model j).1 ((Selected.namesOfLE (h j)).onSort s)), ((X.model j).2.contextRestrict (h j))⟩

/-- 保持点を元の点として読む。 -/
def furtherPoint (j : J) (L : Type u) :
    Points L (R := R) ⟨(chosenTheory D C).obj j, furtherModel D h X j⟩ →
      Points L ((diagram X).obj j)
  | ⟨s,x⟩ => ⟨((Selected.namesOfLE (h j)).onSort s),x⟩

/-- 保持点のラベルと座標を回収できる。 -/
theorem furtherPoint_injective (j : J) (L : Type u) :
    Function.Injective (furtherPoint D h X j L) := by
  intro ⟨s,x⟩ ⟨t,y⟩ same
  have sorts : s = t := Subtype.ext (congrArg (fun z : Selected.SortName (E.val j) => z.val) (congrArg Sigma.fst same))
  cases sorts
  exact congrArg (fun z => (⟨s,z⟩ : Points L (R := R)
    ⟨(chosenTheory D C).obj j, furtherModel D h X j⟩)) (eq_of_heq (Sigma.mk.inj same).2)

/-- 保持した代表上で実際の状態写像を制限する。 -/
def furtherAct {i j : J} (f : i ⟶ j) :
    (⟨(chosenTheory D C).obj i, furtherModel D h X i⟩ :
      TotalCategory (polynomialTotalSemantics R)) ⟶
    ⟨(chosenTheory D C).obj j, furtherModel D h X j⟩ :=
  ⟨(chosenTheory D C).map f,
    naturalChangeHomEquiv (C.property.representative f).restrictedInterpretation _ _
      (NaturalLinearPrimitiveChange.contextRestrict (C.property.representative f)
        (E.property.representative f) (h i) (h j)
        (readChange (T := (chosenTheory D E).obj i) (U := (chosenTheory D E).obj j)
          (E.property.representative f).restrictedInterpretation (X.act f) (X.over f)))⟩

/-- 全ての代数で各射のラベルとベクトルがそのまま残る。 -/
theorem further_points {i j : J} (f : i ⟶ j) (L : Type u) [CommRing L] [Algebra R L] s x :
    PolynomialIndexedPoints.map L (furtherAct D h X f) ⟨s,x⟩ =
      ⟨(C.property.representative f).restrictedInterpretation.onSort s,
        (readChange (T := (chosenTheory D E).obj i) (U := (chosenTheory D E).obj j)
          (E.property.representative f).restrictedInterpretation (X.act f) (X.over f)).val.app L ((Selected.namesOfLE (h i)).onSort s) x⟩ := rfl

/-- 支持を持つ図式の宣言制限。 -/
def further : Row R (chosenTheory D C) :=
  assemble X (furtherModel D h X) (furtherPoint D h X) (furtherPoint_injective D h X)
    (furtherAct D h X) (fun _ => rfl) (by
      intro i j f L _ _ p
      rcases p with ⟨s,x⟩
      exact (readChange_points (T := (chosenTheory D E).obj i) (U := (chosenTheory D E).obj j)
        (E.property.representative f).restrictedInterpretation (X.act f) (X.over f) L ((Selected.namesOfLE (h i)).onSort s) x).symm)

end SHIGURE.Transport.Constraint.Compatibility.Supported
