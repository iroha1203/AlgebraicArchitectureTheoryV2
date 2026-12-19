import Formal.SHIGURE.Part5.Transport.ConstraintNormalLabel
import Formal.SHIGURE.Part5.Transport.ConstraintRawReading
import Formal.SHIGURE.Part5.Transport.ConstraintMeaning

/-!
# 構成14.10c　生記録の許容部分への制限と正規形の作用

## Implementation notes

許容記録と正規形は全座標の一致で、比較は翻訳同型と全比較行列の一致で照合する。
比較の照合にはもとの係数環のラベルだけを使う。像の比較の一致も一意性も導出する。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]

variable [Algebra k R] [Algebra k S] (D : Input k) (E : Equations D)
  (h : Closed D E R) (h' : Closed D E S)
  (b : R →ₐ[k] S)

/-- 生記録の規則で構成した全比較上の関手は、行列に係数を作用させた関手に一致する。 -/
theorem rawReading_raw :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h'
    (rawReading D E h h' b).raw = rawFunctor D E h h' b := rfl

/-- 生記録の許容部分から正規形への移行と係数変更を行う二通りの手順。 -/
theorem admitted_normal :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h'
    ∀ x : AdmissibleGroupoid (rawData D R) (rawQ D R),
      normal D S ⟨((rawReading D E h h' b).admitted.obj x).obj,
        ((rawReading D E h h' b).admitted.obj x).property⟩ =
      (send D b).obj (normal D R ⟨x.obj,x.property⟩) := fun _ => rfl

/-- 同じ比較を生記録の許容部分と正規形とで運んだとき、全行列成分が一致し、
正規形の像の比較はこれらの成分から一意に定まる。 -/
theorem admitted_normal_map :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h'
    ∀ {x y : AdmissibleGroupoid (rawData D R) (rawQ D R)} (f : x ⟶ y)
      (g : normal D R ⟨x.obj,x.property⟩ ⟶ normal D R ⟨y.obj,y.property⟩),
      normalLabel D g = f.hom.val →
      ∀ q : (send D b).obj (normal D R ⟨x.obj,x.property⟩) ⟶
          (send D b).obj (normal D R ⟨y.obj,y.property⟩),
      normalLabel D q = ((rawReading D E h h' b).admitted.map f).hom.val ↔
        q = (send D b).map g := by
  intro x y f g eq q
  have e := normalLabel_change D b g
  rw [eq] at e
  exact ⟨fun hq => normalLabel_injective D (hq.trans e.symm), fun hq => hq.symm ▸ e⟩


/-- 許容生記録間の各比較は第8章の唯一の比較を表す。 -/
theorem admitted_unique :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    ∀ {x y : AdmissibleGroupoid (rawData D R) (rawQ D R)} (f : x ⟶ y),
    ∃! g : normal D R ⟨x.obj,x.property⟩ ⟶ normal D R ⟨y.obj,y.property⟩,
      normalLabel D g = f.hom.val := by
  letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h
  intro x y f
  obtain ⟨g,e⟩ := (tested_iff D E (x := x.obj) (y := y.obj)
    x.property y.property f.hom.val).1 f.hom.property
  exact ⟨g,e,fun _ he => normalLabel_injective D (he.trans e.symm)⟩

/-- 正規形の全比較を許容生記録の比較に移す。一意な逆は admitted_unique で与えられる。 -/
def expand :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    Record D R ⥤ AdmissibleGroupoid (rawData D R) (rawQ D R) := by
  letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h
  exact {
    obj x := ⟨((normal D R).symm x).val,((normal D R).symm x).property⟩
    map g := ObjectProperty.homMk ⟨normalLabel D g,tested_normal D E g⟩
    map_id x := by
      apply ObjectProperty.hom_ext
      exact Subtype.ext (normalLabel_id D x)
    map_comp f g := by
      apply ObjectProperty.hom_ext
      exact Subtype.ext (normalLabel_comp D f g) }

/-- 成分の対応は関手としての等式を与える。 -/
theorem expand_change :
    letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h
    letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
      rawGroupoid D E h'
    expand D E h ⋙ (rawReading D E h h' b).admitted =
      send D b ⋙ expand D E h' := by
  letI : Groupoid.{u} ((rawData D R).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h
  letI : Groupoid.{u} ((rawData D S).Data (indexedDiagramRuleShape D.spec).outputType) :=
    rawGroupoid D E h'
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y f
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  exact Subtype.ext (normalLabel_change D b f).symm

end SHIGURE.Transport.Constraint
