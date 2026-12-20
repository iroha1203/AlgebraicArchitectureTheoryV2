import Formal.SHIGURE.Part5.Spectral.TestTransfer

/-!
# 定理D.8・16.32　商の標準アトラスに沿う試験射の引き戻し

## Implementation notes

第6章の実現のアトラスで構成済みの普遍フレームを、定理6.7 の充満忠実な
フレーム関手で商へ移す。両脚の同型で比較射を運び、任意の試験スキームで
可逆な比較射全体を保ち、引き戻しと可換することを確認する。
これにより商の 2-ファイバー積そのものを表す。単に同型類に移ると比較射を失う。
生成する simp 補題は表示から全空間・第1射影をそれぞれ torsor・同変射へ簡約する。
滑らかさを判定する射影先はアトラスであり、試験スキームへの射影は別途記す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {T : Scheme.{u}} (Q : QuotientObject (basedAction P rank) T)

/-- 定理D.8 の補助。定理6.7 の逆関手で得る実現の係数基底も含む対象。 -/
private def fromTest : Core (allSchemeRealizations P rank T) :=
  ((quotientToRealization P rank).app (.mk (op T))).toFunctor.obj Q

/-- 定理D.8 の補助。定理6.7 による試験対象上の実現。 -/
private def testFamily : SchemeRealization P rank (fromTest P rank Q).of.obj.1.as :=
  ⟨(fromTest P rank Q).of.obj.2, (fromTest P rank Q).of.property⟩

/-- 定理D.8 の補助。定理6.7 の余単位は元の商の対象への同型を与える。 -/
private def testIso :
    ((realizationToQuotient P rank).app (.mk (op T))).toFunctor.obj
      (realizationFiberObject P rank (testFamily P rank Q)) ≅ Q := by
  let g : (realizationFrameFunctor P rank T).obj (fromTest P rank Q) ⟶ Q :=
    ((realizationQuotientEquivalence P rank).counit.hom.as.app (.mk (op T))).toNatTrans.app Q
  exact asIso (C := QuotientObject (basedAction P rank) T) g

/-- 定理D.8 の補助。定理6.7 の余単位の逆から元の torsor とフレームの同型を得る。 -/
private def toFrames :
    Q ≅ (⟨(fromTest P rank Q).of.obj.1.as, frameTorsor P rank (testFamily P rank Q),
      frameCoefficientMap P rank (testFamily P rank Q),
      frameCoefficientMap_equivariant P rank (testFamily P rank Q)⟩ :
        QuotientObject (basedAction P rank) T) :=
  (testIso P rank Q).symm ≪≫ realizationToQuotient_obj P rank (testFamily P rank Q) ≪≫
    eqToIso (quotientObjectOfRealization_eq P rank (testFamily P rank Q))

/-- 定理D.8 の補助。試験スキームへの射影と係数射を保つ全空間の同型。 -/
private def frameTotalIso :
    Q.torsor.total.left ≅ (frameScheme P rank (testFamily P rank Q)).left :=
  (Over.forget _).mapIso (toFrames P rank Q).hom.iso.iso

/-- 定理D.8 の補助。第6章の普遍基底付き実現は標準アトラスの正則軌道を与える。 -/
private def standardIso :
    ((realizationToQuotient P rank).app (.mk (op (basedScheme P rank)))).toFunctor.obj
      (realizationFiberObject P rank (basedUniversal P rank)) ≅
    regularQuotientObject (basedAction P rank) (𝟙 _) :=
  realizationToQuotient_obj P rank (basedUniversal P rank) ≪≫
    basedFrameQuotientIso P rank (universalBasedRealization P rank) ≪≫
    eqToIso (congrArg (regularQuotientObject (basedAction P rank))
      (universalBasedRealization_point P rank))

/-- 定理D.8 の補助。第6章の普遍フレームの引き戻しは全ての比較射を一意に復元する。 -/
private theorem frame_bijective {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (U : Scheme.{u}) :
    Function.Bijective (fun f : U ⟶ (frameScheme P rank E).left =>
      ((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj (basedAtlasUniversalPoint P rank E)) := by
  have h (f : U ⟶ (frameScheme P rank E).left) :
      atlasFiberPoint P rank E (((basedAtlasFiber P rank E).map f.op.toLoc).toFunctor.obj
        (basedAtlasUniversalPoint P rank E)) = f :=
    atlasFrameToFiber_point P rank E ⟨⟨f⟩⟩
  exact ⟨fun f g he => (h f).symm.trans
    ((congrArg (atlasFiberPoint P rank E) he).trans (h g)),
    fun z => ⟨atlasFiberPoint P rank E z, atlasFiberPoint_injective P rank E (h _)⟩⟩

/-- 定理D.8 の標準アトラスへの基底変更で得る 2-ファイバー積の普遍点。
定理6.7 の両脚の同型でフレーム表示を移す。 -/
def atlasTestPoint : Fiber (twoFiberProduct (quotientAtlas (basedAction P rank))
    (schemePoint (quotientPseudofunctor (basedAction P rank)) Q)) Q.torsor.total.left :=
  universalTransfer (realizationToQuotient P rank) (standardIso P rank) (testIso P rank Q)
    (basedAtlasUniversalPoint P rank (testFamily P rank Q)) (frameTotalIso P rank Q)

/-- 定理D.8 の普遍点の API。第6章の商の射が同変射を保つため第1射影は係数射になる。 -/
theorem atlasTestPoint_left :
    (atlasTestPoint P rank Q).obj.left.down.as = Q.map.left :=
  congrArg (fun f => f.left) (toFrames P rank Q).hom.preservesMap

/-- 定理D.8 の普遍点の API。第6章の商の射が試験基底を保つため第2射影は torsor 射影。 -/
theorem atlasTestPoint_right :
    (atlasTestPoint P rank Q).obj.right.down.as = Q.torsor.total.hom :=
  (toFrames P rank Q).hom.overTest

/-- 定理D.8・16.32 の標準アトラスに沿う試験射の引き戻し。
第6章の定理6.7 により任意の商の試験で全空間が実際の 2-ファイバー積を表す。 -/
@[simps! total projection]
def atlasTestRepresentation :
    SchemeRepresentationOver (twoFiberProduct (quotientAtlas (basedAction P rank))
      (schemePoint (quotientPseudofunctor (basedAction P rank)) Q))
      (twoFiberProjection₁ (quotientAtlas (basedAction P rank))
        (schemePoint (quotientPseudofunctor (basedAction P rank)) Q)) :=
  representFiber (atlasTestPoint P rank Q) Q.map.left (atlasTestPoint_left P rank Q)
    (fun U => universalTransfer_bijective (realizationToQuotient P rank) (standardIso P rank)
      (testIso P rank Q) (basedAtlasUniversalPoint P rank (testFamily P rank Q))
      (frameTotalIso P rank Q)
      (Functor.FullyFaithful.ofFullyFaithful (realizationFrameFunctor P rank U))
      (frame_bijective P rank (testFamily P rank Q) U))


/-- 定理D.8 の表示の API。第2射影は任意のスキーム値点で元の torsor の射影を与える。 -/
theorem atlasTestRepresentation_right {U : Scheme.{u}} (f : U ⟶ Q.torsor.total.left) :
    (((atlasTestRepresentation P rank Q).equivalence.hom.app (.mk (op U))).toFunctor.obj
      ⟨⟨f⟩⟩).obj.right.down.as = f ≫ Q.torsor.total.hom :=
  congrArg (fun g => f ≫ g) (atlasTestPoint_right P rank Q)

/-- 定理D.8 の補助。第6章の表示の一意性と同型による滑らかさの保存を使う。 -/
private theorem smooth_projection_iff {X : Scheme.{u}} {F : SchemePF.{u}}
    {q : F.StrongTrans (representedScheme X)} (r s : SchemeRepresentationOver F q) :
    Smooth r.projection ↔ Smooth s.projection := by
  have step (a b : SchemeRepresentationOver F q) (h : Smooth a.projection) :
      Smooth b.projection := by
    let e := b.iso a
    haveI : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget X).map e.hom))
    have hw : e.hom.left ≫ a.projection = b.projection := Over.w e.hom
    rw [← hw]
    infer_instance
  exact ⟨step r s, step s r⟩

/-- 定理D.8・16.32 の試験条件。第6章の商の任意の試験について、標準アトラスに
沿った 2-ファイバー積の第1射影の滑らかさと同値で、表示の選択に依存しない。 -/
theorem smooth_iff_atlas_projection (Y : All (basedAction P rank))
    (r : SchemeRepresentationOver
      (twoFiberProduct (quotientAtlas (basedAction P rank))
        (schemePoint (quotientPseudofunctor (basedAction P rank)) Y.fiber))
      (twoFiberProjection₁ (quotientAtlas (basedAction P rank))
        (schemePoint (quotientPseudofunctor (basedAction P rank)) Y.fiber))) :
    smooth (basedAction P rank) Y ↔ Smooth r.projection :=
  smooth_projection_iff (atlasTestRepresentation P rank Y.fiber) r

/-- 定理D.8・16.32 の滑らかな試験 site の判定。
第6章の全ての商の試験に対して標準アトラス上の滑らかな表示の存在と同値。 -/
theorem smooth_iff_atlas (Y : All (basedAction P rank)) :
    smooth (basedAction P rank) Y ↔
      ∃ r : SchemeRepresentationOver
        (twoFiberProduct (quotientAtlas (basedAction P rank))
          (schemePoint (quotientPseudofunctor (basedAction P rank)) Y.fiber))
        (twoFiberProjection₁ (quotientAtlas (basedAction P rank))
          (schemePoint (quotientPseudofunctor (basedAction P rank)) Y.fiber)), Smooth r.projection :=
  ⟨fun h => ⟨atlasTestRepresentation P rank Y.fiber, h⟩,
    fun ⟨r, h⟩ => (smooth_iff_atlas_projection P rank Y r).mpr h⟩


end SHIGURE.Diagnostic.Tests
