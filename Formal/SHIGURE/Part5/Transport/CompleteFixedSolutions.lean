import Formal.SHIGURE.Part5.Transport.CompleteEquivalence
import Formal.SHIGURE.Part5.Transport.CompleteFixed
import Formal.SHIGURE.Part5.Transport.SolutionFixedReading

/-!
# 系14.10a　解族の同値と固定図式

## Implementation notes

任意の端点と評価式を選んだ解族の関手に、元の記録の同定だけを指定する。
目標での同定と固定図式の比較は原始記録の輸送から得る。
部分図式への制限は添字関手との前合成で表し、頂点だけを取り出す場合に加え、
残る射も含めて同定と比較の像を計算する。
-/

open CategoryTheory CategoryTheory.Functor SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m b h b' h'
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R)
    {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {A : Type i} [Category.{k} A] {B : Type i'} [Category.{k'} B]
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A) (F : A ≌ B)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type m} (t : Formula (RecordEndpointFiber Φ p a) E)
    (l : Evaluation.Layout.{_,_,m,m} t) (j : E ≃ E') (V : Test E)
    {K : Type b} [Category.{h} K] (X : AdmissibleGroupoid R H.Q ⥤ (K ⥤ A))
    (d : K ⥤ A) (α : X ≅ (Functor.const _).obj d)

/-- 系14.10a の解族の同値は両端で定理14.10 の固定同定を与える。 -/
theorem solutions_fixed (x : Fiber t V.holds) :
    (C.identification H Q hQ F.functor X d α).app
      ((C.solutions H Q hQ Φ F p a t l j V).obj x).fst.fst =
    (fixedIdentification (C.reading H Q hQ).admitted F.functor
      (C.diagramIso H Q hQ F.functor X) d α).app x.fst.fst :=
  (C.reading H Q hQ).solutions_fixed F.functor (C.square H Q hQ Φ F.functor) p a
    (Evaluation.respects (C.markedEquivalence H Q hQ Φ F p a) t l j)
    (V := V.holds) (V' := (V.move j).holds) (fun {x} => (V.move_iff j x).mpr)
    (C.diagramIso H Q hQ F.functor X) d α (C.identification H Q hQ F.functor X d α)
    (C.fixed H Q hQ F.functor X d α) x

/-- 系14.10a で解の間の比較射の像が保つ同定を各頂点で計算する。 -/
theorem solutions_fixed_map {x y : Fiber t V.holds} (f : x ⟶ y) (s : K) :
    ((C.diagram H Q hQ F.functor X).map
      ((C.solutions H Q hQ Φ F p a t l j V).map f).fst.fst).app s ≫
      ((C.identification H Q hQ F.functor X d α).hom.app
        ((C.solutions H Q hQ Φ F p a t l j V).obj y).fst.fst).app s =
    ((C.diagramIso H Q hQ F.functor X).hom.app x.fst.fst).app s ≫
      F.functor.map ((α.hom.app x.fst.fst).app s) :=
  (C.reading H Q hQ).solutions_fixed_map F.functor (C.square H Q hQ Φ F.functor) p a
    (Evaluation.respects (C.markedEquivalence H Q hQ Φ F p a) t l j)
    (V := V.holds) (V' := (V.move j).holds) (fun {x} => (V.move_iff j x).mpr)
    (C.diagramIso H Q hQ F.functor X) d α (C.identification H Q hQ F.functor X d α)
    (C.fixed H Q hQ F.functor X d α) f s

variable {J : Type b'} [Category.{h'} J] (ι : J ⥤ K)

/-- 系14.10a。部分図式へ射影した同定は制限した比較と元の同定の制限の像の合成。 -/
theorem solutions_fixed_restrict (x : Fiber t V.holds) :
    isoWhiskerLeft ι ((C.identification H Q hQ F.functor X d α).app
      ((C.solutions H Q hQ Φ F p a t l j V).obj x).fst.fst) =
    isoWhiskerLeft ι ((C.diagramIso H Q hQ F.functor X).app x.fst.fst) ≪≫
      isoWhiskerRight (isoWhiskerLeft ι (α.app x.fst.fst)) F.functor := by
  rw [C.solutions_fixed H Q hQ Φ F p a t l j V X d α x]
  apply Iso.ext
  apply NatTrans.ext
  funext s
  exact fixedIdentification_hom_app (C.reading H Q hQ).admitted F.functor
    (C.diagramIso H Q hQ F.functor X) d α x.fst.fst (ι.obj s)

/-- 系14.10a。比較射の像に沿う固定同定の式も部分図式への制限と可換する。 -/
theorem solutions_fixed_map_restrict {x y : Fiber t V.holds} (f : x ⟶ y) :
    whiskerLeft ι ((C.diagram H Q hQ F.functor X).map
      ((C.solutions H Q hQ Φ F p a t l j V).map f).fst.fst) ≫
      whiskerLeft ι ((C.identification H Q hQ F.functor X d α).hom.app
        ((C.solutions H Q hQ Φ F p a t l j V).obj y).fst.fst) =
    whiskerLeft ι ((C.diagramIso H Q hQ F.functor X).hom.app x.fst.fst) ≫
      whiskerRight (whiskerLeft ι (α.hom.app x.fst.fst)) F.functor := by
  apply NatTrans.ext
  funext s
  exact C.solutions_fixed_map H Q hQ Φ F p a t l j V X d α f (ι.obj s)

end SHIGURE.Transport.Solution.Complete.Coordinates
