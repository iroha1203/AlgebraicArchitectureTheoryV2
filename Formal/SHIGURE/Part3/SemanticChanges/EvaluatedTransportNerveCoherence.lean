import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveComparisonLawsOfTargetEq
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedTransportCoherenceOfTargetEq

/-! # Reflect all native coefficient comparisons through raw path evaluation

## Implementation notes

The original model equations determine nerve coherence at every vertex.
Reflect the equations through the same fully faithful evaluation used for
path transport, with both presentations of the composite connected by the
original base equality. The abstract proof avoids reducing concrete total
categories to compare the two routes.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable (n : ℕ)

local notation "nerve[" F "]" => changeNerveMap F n
local notation "induced[" c "]" => changeNerveMapIso c n

section Composition
variable {V W X Y A B C D : Type*}
  [Category* V] [Category* W] [Category* X] [Category* Y]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {E : V ⥤ ChangeNerveGroupoid A n} {E₁ : W ⥤ ChangeNerveGroupoid B n}
  {E₂ : X ⥤ ChangeNerveGroupoid C n} {E₃ : Y ⥤ ChangeNerveGroupoid D n}
  {L : V ⥤ W} {M : W ⥤ X} {N : X ⥤ Y} {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D}
  {LM : V ⥤ X} {MN : W ⥤ Y} {FG : A ⥤ C} {GH : B ⥤ D}
  {T T' : V ⥤ Y} {D₁ D₂ : A ⥤ D}

/-- The original three-stage equation on models gives the equation of their
actual raw path comparators. -/
theorem lift_nerve_composition_coherence
    (mid : E₂.FullyFaithful) (last : E₃.FullyFaithful)
    (left : L ⋙ E₁ ≅ E ⋙ nerve[F]) (middle : M ⋙ E₂ ≅ E₁ ⋙ nerve[G]) (right : N ⋙ E₃ ≅ E₂ ⋙ nerve[H])
    (leftPair : LM ⋙ E₂ ≅ E ⋙ nerve[FG]) (rightPair : MN ⋙ E₃ ≅ E₁ ⋙ nerve[GH])
    (direct : T ⋙ E₃ ≅ E ⋙ nerve[D₁]) (direct' : T' ⋙ E₃ ≅ E ⋙ nerve[D₂])
    (rawSame : T = T') (nativeSame : D₁ = D₂) (evaluationSame : HEq direct direct')
    (pairLeft : F ⋙ G ≅ FG) (pairRight : G ⋙ H ≅ GH)
    (finishLeft : FG ⋙ H ≅ D₁) (finishRight : F ⋙ GH ≅ D₂)
    (assoc : ∀ A₀, H.map (pairLeft.hom.app A₀) ≫ finishLeft.hom.app A₀ ≫
        eqToHom (Functor.congr_obj nativeSame A₀) =
      pairRight.hom.app (F.obj A₀) ≫ finishRight.hom.app A₀) :
    (Functor.isoWhiskerRight (lift mid (paste left middle) leftPair induced[pairLeft]) N ≪≫
        lift last (paste leftPair right) direct induced[finishLeft]) ≪≫ eqToIso rawSame =
      Functor.associator L M N ≪≫
        (Functor.isoWhiskerLeft L (lift last (paste middle right) rightPair induced[pairRight]) ≪≫
          lift last (paste left rightPair) direct' induced[finishRight]) :=
  lift_composition_coherence_of_target_eq mid last left middle right leftPair rightPair direct direct'
    rawSame (congrArg (fun a => nerve[a]) nativeSame) evaluationSame
    induced[pairLeft] induced[pairRight] induced[finishLeft] induced[finishRight]
    (changeNerveMap_comparison_assoc_of_target_eq nativeSame pairLeft finishLeft pairRight finishRight assoc n)

end Composition

section Units
variable {A B X Y : Type*} [Category* A] [Category* B] [Category* X] [Category* Y]
  {E : X ⥤ ChangeNerveGroupoid A n} {E' : Y ⥤ ChangeNerveGroupoid B n}
  {L L' : X ⥤ Y} {F F' : A ⥤ B}

/-- The original source unit equation gives the left triangle of the actual raw paths. -/
theorem lift_nerve_left_unit_coherence
    {I : X ⥤ X} {J : A ⥤ A}
    (source : E.FullyFaithful) (target : E'.FullyFaithful)
    (unitSquare : I ⋙ E ≅ E ⋙ nerve[J]) (square : L ⋙ E' ≅ E ⋙ nerve[F])
    (direct : L' ⋙ E' ≅ E ⋙ nerve[F'])
    (rawSame : L' = L) (nativeSame : F' = F) (evaluationSame : HEq direct square)
    (nativeUnit : J ≅ 𝟭 A) (nativeTower : J ⋙ F ≅ F')
    (left : ∀ A₀, nativeTower.hom.app A₀ ≫ eqToHom (Functor.congr_obj nativeSame A₀) =
      F.map (nativeUnit.hom.app A₀)) :
    lift target (paste unitSquare square) direct induced[nativeTower] ≪≫ eqToIso rawSame =
      Functor.isoWhiskerRight (lift source unitSquare (unit E) induced[nativeUnit]) L ≪≫
        Functor.leftUnitor L :=
  lift_left_unit_coherence_of_target_eq source target unitSquare square direct rawSame
    (congrArg (fun a => nerve[a]) nativeSame) evaluationSame induced[nativeUnit] induced[nativeTower]
    (changeNerveMap_comparison_left_unit_of_target_eq nativeSame nativeUnit nativeTower left n)

/-- The original target unit equation gives the right triangle of the actual raw paths. -/
theorem lift_nerve_right_unit_coherence
    {I : Y ⥤ Y} {J : B ⥤ B}
    (target : E'.FullyFaithful)
    (square : L ⋙ E' ≅ E ⋙ nerve[F]) (unitSquare : I ⋙ E' ≅ E' ⋙ nerve[J])
    (direct : L' ⋙ E' ≅ E ⋙ nerve[F'])
    (rawSame : L' = L) (nativeSame : F' = F) (evaluationSame : HEq direct square)
    (nativeUnit : J ≅ 𝟭 B) (nativeTower : F ⋙ J ≅ F')
    (right : ∀ A₀, nativeTower.hom.app A₀ ≫ eqToHom (Functor.congr_obj nativeSame A₀) =
      nativeUnit.hom.app (F.obj A₀)) :
    lift target (paste square unitSquare) direct induced[nativeTower] ≪≫ eqToIso rawSame =
      Functor.isoWhiskerLeft L (lift target unitSquare (unit E') induced[nativeUnit]) ≪≫
        Functor.rightUnitor L :=
  lift_right_unit_coherence_of_target_eq target square unitSquare direct rawSame
    (congrArg (fun a => nerve[a]) nativeSame) evaluationSame induced[nativeUnit] induced[nativeTower]
    (changeNerveMap_comparison_right_unit_of_target_eq nativeSame nativeUnit nativeTower right n)

end Units
end SHIGURE.SemanticChanges.EvaluatedTransport
