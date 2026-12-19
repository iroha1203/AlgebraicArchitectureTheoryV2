import Formal.SHIGURE.Part5.Transport.CompleteReading

/-!
# 系14.10a　原始記録の座標と意味射の比較

## Implementation notes

各許容記録で逆の名前対応を施した後、構成14.4 の意味関手を適用する。
順方向の記録の像では両端の同定が全ての比較に自然に定まる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates
variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A) (F : A ⥤ B)

/-- 目標の許容記録を元の座標で読む。 -/
def undo : AdmissibleGroupoid C.target (C.rules H Q hQ).Q ⥤ AdmissibleGroupoid R H.Q :=
  admissibleTransport _ _ C.restore (fun x => (C.restore_accepts H Q hQ x).mp)

/-- 許容記録に制限した往復比較。 -/
def undoIso : (C.reading H Q hQ).admitted ⋙ C.undo H Q hQ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _ (C.returnIso.app x.obj)) (by
    intro x y f
    apply ObjectProperty.hom_ext
    exact C.returnIso.hom.naturality f.hom)

/-- 目標で対応する意味射。順方向の意味関手は記録から独立に構成する。 -/
def meaning : AdmissibleGroupoid C.target (C.rules H Q hQ).Q ⥤ ChangeGroupoid B :=
  C.undo H Q hQ ⋙ Φ ⋙ mapChanges F

/-- 両端を同時に比較する設定14.9(2) の自然同型。 -/
def square :
    (C.reading H Q hQ).admitted ⋙ C.meaning H Q hQ Φ F ≅ Φ ⋙ mapChanges F :=
  Functor.isoWhiskerRight (C.undoIso H Q hQ) (Φ ⋙ mapChanges F)

/-- 評価を課す前に固定同定を運ぶ関手。 -/
abbrev marked (p : EndpointChoice) (a : ModelGroupoid A) :=
  (C.reading H Q hQ).marked F (C.square H Q hQ Φ F) p a

/-- 端点を固定しても、原始記録の比較の同値が残る。 -/
theorem marked_equivalence [F.IsEquivalence] (p : EndpointChoice) (a : ModelGroupoid A) :
    (C.marked H Q hQ Φ F p a).IsEquivalence := by
  letI := C.admitted_equivalence H Q hQ
  letI : F.core.IsEquivalence := (inferInstance : F.asEquivalence.core.functor.IsEquivalence)
  exact MarkedDescent.isEquivalence
    ((C.reading H Q hQ).endpoint F (C.square H Q hQ Φ F) p) (Iso.refl (F.core.obj a))

end Coordinates
end SHIGURE.Transport.Solution.Complete
