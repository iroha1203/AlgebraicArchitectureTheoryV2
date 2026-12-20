import Formal.SHIGURE.Part5.Spectral.TestSmooth
import Formal.SHIGURE.Part2.Quotient.RealizationAlgebraicStack

/-!
# 定理D.8・16.32　商の標準アトラスに沿う試験射の引き戻し

## Implementation notes

第6章の実現のアトラスで構成済みの普遍フレームを、定理6.7 の充満忠実な
フレーム関手で商へ移す。両脚の同型で比較射を運び、任意の試験スキームで
可逆な比較射全体を保ち、引き戻しと可換することを確認する。
これにより商の 2-ファイバー積そのものを表す。単に同型類に移ると比較射を失う。
滑らかさを判定する射影先はアトラスであり、試験スキームへの射影は別途記す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

section Change

variable {F H : SchemePF.{u}} (J : F.StrongTrans H)
  {X T U V : Scheme.{u}} {x : Fiber F X} {y : Fiber H X}
  {t : Fiber F T} {s : Fiber H T}
  (ex : (J.app (.mk (op X))).toFunctor.obj x ≅ y)
  (et : (J.app (.mk (op T))).toFunctor.obj t ≅ s)

/-- 定理D.8 の補助。定理6.7 の脚の同型を任意の試験射に沿って移す。 -/
private def legIso (p : U ⟶ X) :
    (J.app (.mk (op U))).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj x) ≅
      (H.map p.op.toLoc).toFunctor.obj y :=
  (Cat.Hom.toNatIso (J.naturality p.op.toLoc)).app x ≪≫
    (H.map p.op.toLoc).toFunctor.mapIso ex

/-- 定理D.8 の脚の比較の API。強変換の合成則から引き戻しとの可換性が従う。 -/
private theorem legIso_comp (p : U ⟶ X) (f : V ⟶ U) :
    (legIso J ex (f ≫ p)).hom ≫ (H.mapComp p.op.toLoc f.op.toLoc).hom.toNatTrans.app y =
      (J.app (.mk (op V))).toFunctor.map ((F.mapComp p.op.toLoc f.op.toLoc).hom.toNatTrans.app x) ≫
      (J.naturality f.op.toLoc).hom.toNatTrans.app ((F.map p.op.toLoc).toFunctor.obj x) ≫
      (H.map f.op.toLoc).toFunctor.map (legIso J ex p).hom := by
  have h := CategoryTheory.congr_app (congrArg Cat.Hom₂.toNatTrans
    (J.naturality_comp_hom p.op.toLoc f.op.toLoc)) x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp] at h
  change ((J.naturality (p.op.toLoc ≫ f.op.toLoc)).hom.toNatTrans.app x ≫
    (H.map (p.op.toLoc ≫ f.op.toLoc)).toFunctor.map ex.hom) ≫ _ =
      _ ≫ _ ≫ (H.map f.op.toLoc).toFunctor.map
        ((J.naturality p.op.toLoc).hom.toNatTrans.app x ≫ (H.map p.op.toLoc).toFunctor.map ex.hom)
  rw [h, Category.assoc, (H.mapComp p.op.toLoc f.op.toLoc).hom.toNatTrans.naturality ex.hom]
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc, Functor.map_comp]
  rfl

/-- 定理D.8 の補助。任意の試験点の比較射に強変換を適用し両脚を同型で取り替える。 -/
private def transfer {U : Scheme.{u}}
    (z : Fiber (twoFiberProduct (schemePoint F x) (schemePoint F t)) U) :
    Fiber (twoFiberProduct (schemePoint H y) (schemePoint H s)) U := by
  letI : IsIso z.obj.hom := z.property
  let e := (legIso J ex z.obj.left.down.as).symm ≪≫
    (J.app (.mk (op U))).toFunctor.mapIso (asIso z.obj.hom) ≪≫ legIso J et z.obj.right.down.as
  exact ⟨⟨z.obj.left, z.obj.right, e.hom⟩, e.isIso_hom⟩


/-- 定理D.8 の補助。比較射を両側から移した二つの式を、各脚の可換性で照合する。 -/
private theorem transfer_square {C : Type*} [Category C] {a b c d i j k l : C}
    (u : a ≅ b) (v : c ≅ d) (p : a ⟶ i) (q : c ≅ j) (r : b ⟶ k) (s : d ≅ l)
    (m : i ⟶ k) (n : j ⟶ l) (w : i ⟶ j) (g : a ⟶ c) (h : k ⟶ l)
    (hu : u.hom ≫ r = p ≫ m) (hv : v.hom ≫ s.hom = q.hom ≫ n)
    (hg : g ≫ q.hom = p ≫ w) (hw : w ≫ n = m ≫ h) :
    u.inv ≫ g ≫ v.hom = r ≫ h ≫ s.inv := by
  apply (cancel_epi u.hom).mp
  apply (cancel_mono s.hom).mp
  simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hv]
  rw [← Category.assoc, hg, Category.assoc, hw, ← Category.assoc, ← hu, Category.assoc]

/-- 定理D.8 の補助。定理6.7 の強自然性は 2-ファイバー積の制限射も保つ。 -/
private theorem transfer_pullback
    (z : Fiber (twoFiberProduct (schemePoint F x) (schemePoint F t)) U) (f : V ⟶ U) :
    transfer J ex et (((twoFiberProduct (schemePoint F x) (schemePoint F t)).map
      f.op.toLoc).toFunctor.obj z) =
    ((twoFiberProduct (schemePoint H y) (schemePoint H s)).map f.op.toLoc).toFunctor.obj
      (transfer J ex et z) := by
  let p := z.obj.left.down.as
  let q := z.obj.right.down.as
  let K := (J.app (.mk (op V))).toFunctor
  let L := (H.map f.op.toLoc).toFunctor
  let N := (J.naturality f.op.toLoc).hom.toNatTrans
  let a := (Cat.Hom.toNatIso (F.mapComp p.op.toLoc f.op.toLoc)).app x
  let b := (Cat.Hom.toNatIso (F.mapComp q.op.toLoc f.op.toLoc)).app t
  let c := (Cat.Hom.toNatIso (H.mapComp p.op.toLoc f.op.toLoc)).app y
  let d := (Cat.Hom.toNatIso (H.mapComp q.op.toLoc f.op.toLoc)).app s
  let w := (F.map f.op.toLoc).toFunctor.map z.obj.hom
  let h := (J.app (.mk (op U))).toFunctor.map z.obj.hom
  have he := transfer_square (legIso J ex (f ≫ p)) (legIso J et (f ≫ q))
    (K.map a.hom) (K.mapIso b) c.hom d
    (N.app _ ≫ L.map (legIso J ex p).hom) (N.app _ ≫ L.map (legIso J et q).hom)
    (K.map w) (K.map (a.hom ≫ w ≫ b.inv))
    (L.map ((legIso J ex p).inv ≫ h ≫ (legIso J et q).hom))
    (legIso_comp J ex p f) (legIso_comp J et q f) (by
      change _ ≫ K.map b.hom = _
      rw [← Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Functor.map_comp]) (by
      have hn : K.map w ≫ N.app ((F.map q.op.toLoc).toFunctor.obj t) =
          N.app ((F.map p.op.toLoc).toFunctor.obj x) ≫ L.map h := N.naturality z.obj.hom
      simp only [Functor.map_comp, Category.assoc]
      rw [← Category.assoc, hn, Category.assoc, ← Category.assoc (L.map (legIso J ex p).hom),
        ← L.map_comp (legIso J ex p).hom, Iso.hom_inv_id, L.map_id, Category.id_comp])
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg (fun m => Comma.mk
    ((representedScheme X).map f.op.toLoc |>.toFunctor.obj z.obj.left)
    ((representedScheme T).map f.op.toLoc |>.toFunctor.obj z.obj.right) m) he

/-- 定理D.8 の補助。比較射を逆向きに持ち上げるには定理6.7 の充満忠実性で足りる。 -/
private theorem transfer_bijective
    (hJ : (J.app (.mk (op U))).toFunctor.FullyFaithful) :
    Function.Bijective (transfer J ex et (U := U)) := by
  let K := (J.app (.mk (op U))).toFunctor
  let back : Fiber (twoFiberProduct (schemePoint H y) (schemePoint H s)) U →
      Fiber (twoFiberProduct (schemePoint F x) (schemePoint F t)) U := fun z => by
    letI : IsIso z.obj.hom := z.property
    let e := hJ.preimageIso (legIso J ex z.obj.left.down.as ≪≫ asIso z.obj.hom ≪≫
      (legIso J et z.obj.right.down.as).symm)
    exact ⟨⟨z.obj.left, z.obj.right, e.hom⟩, e.isIso_hom⟩
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨back, ?_, ?_⟩
  · rintro ⟨⟨p,q,g⟩,hg⟩
    apply ObjectProperty.FullSubcategory.ext
    refine congrArg (fun m => Comma.mk p q m) ?_
    apply hJ.map_injective
    change K.map (hJ.preimage ((legIso J ex p.down.as).hom ≫
      ((legIso J ex p.down.as).inv ≫ K.map g ≫ (legIso J et q.down.as).hom) ≫
      (legIso J et q.down.as).inv)) = K.map g
    simp only [K, hJ.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]
  · rintro ⟨⟨p,q,g⟩,hg⟩
    apply ObjectProperty.FullSubcategory.ext
    refine congrArg (fun m => Comma.mk p q m) ?_
    change (legIso J ex p.down.as).inv ≫ K.map (hJ.preimage
      ((legIso J ex p.down.as).hom ≫ g ≫ (legIso J et q.down.as).inv)) ≫
      (legIso J et q.down.as).hom = g
    simp only [K, hJ.map_preimage, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]


/-- 定理D.8 の補助。スキームの点の圏は宇宙を持ち上げても離散である。 -/
private instance representedDiscrete (A : Scheme.{u}) (i : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    IsDiscrete ((representedScheme A).obj i) where
  subsingleton x y := inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  eq_of_hom f := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f))

/-- 定理D.8 の補助。両脚がスキームから来れば比較射を含む 2-ファイバーは離散である。 -/
private instance fiberDiscrete (A B : Scheme.{u}) (L : (representedScheme A).StrongTrans F)
    (R : (representedScheme B).StrongTrans F) (u : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    IsDiscrete ((twoFiberProduct L R).obj u) where
  subsingleton x y := ⟨fun f g => by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> exact Subsingleton.elim _ _⟩
  eq_of_hom := by
    rintro ⟨⟨a,b,i⟩,hi⟩ ⟨⟨c,d,j⟩,hj⟩ f
    have ha : a = c := obj_ext_of_isDiscrete f.hom.left
    have hb : b = d := obj_ext_of_isDiscrete f.hom.right
    subst c d
    have hl : f.hom.left = 𝟙 a := Subsingleton.elim _ _
    have hr : f.hom.right = 𝟙 b := Subsingleton.elim _ _
    have h : j = i := by
      have h := f.hom.w
      rw [hl, hr, (L.app u).toFunctor.map_id, (R.app u).toFunctor.map_id,
        Category.id_comp, Category.comp_id] at h
      exact h
    cases h
    rfl

variable {W Z : Scheme.{u}}
  (z : Fiber (twoFiberProduct (schemePoint F x) (schemePoint F t)) W) (e : Z ≅ W)

/-- 定理D.8 の補助。定理6.7 の比較で普遍点を移し、全空間の同型で引き戻す。 -/
private def universalTransfer :
    Fiber (twoFiberProduct (schemePoint H y) (schemePoint H s)) Z :=
  ((twoFiberProduct (schemePoint H y) (schemePoint H s)).map
    e.hom.op.toLoc).toFunctor.obj (transfer J ex et z)

/-- 定理D.8 の普遍点の API。定理6.7 の充満忠実性と元の表示による全単射を使う。 -/
private theorem universalTransfer_bijective
    (hJ : (J.app (.mk (op U))).toFunctor.FullyFaithful)
    (hz : Function.Bijective (fun f : U ⟶ W =>
      ((twoFiberProduct (schemePoint F x) (schemePoint F t)).map f.op.toLoc).toFunctor.obj z)) :
    Function.Bijective ((schemePoint _ (universalTransfer J ex et z e)).app
      (.mk (op U))).toFunctor.obj := by
  let D := twoFiberProduct (schemePoint H y) (schemePoint H s)
  let r : Fiber (representedScheme Z) U ≃ (U ⟶ Z) :=
    ⟨fun a => a.down.as, fun f => ⟨⟨f⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have hr := (transfer_bijective J ex et hJ).comp
    (hz.comp ((e.homToEquiv (Z := U)).bijective.comp r.bijective))
  refine Eq.mp (congrArg Function.Bijective ?_) hr
  funext a
  rcases a with ⟨⟨f⟩⟩
  change transfer J ex et (((twoFiberProduct (schemePoint F x) (schemePoint F t)).map
    (f ≫ e.hom).op.toLoc).toFunctor.obj z) = _
  rw [transfer_pullback]
  exact obj_ext_of_isDiscrete
    ((D.mapComp e.hom.op.toLoc f.op.toLoc).hom.toNatTrans.app (transfer J ex et z))

/-- 定理D.8 の補助。離散圏間の関手の対象全単射から圏同値を得る。 -/
private def discreteEquiv {C D : Type*} [Category C] [Category D]
    [IsDiscrete C] [IsDiscrete D] (K : C ⥤ D) (h : Function.Bijective K.obj) : C ≌ D := by
  letI : K.Faithful := ⟨fun {_ _} {_ _} _ => Subsingleton.elim _ _⟩
  letI : K.Full := ⟨fun {_ _} f => ⟨eqToHom (h.1 (obj_ext_of_isDiscrete f)),
    Subsingleton.elim _ _⟩⟩
  letI : K.EssSurj := K.essSurj_of_surj h.2
  letI : K.IsEquivalence := {}
  exact K.asEquivalence

/-- 定理D.8 の補助。射影先のファイバーの射は離散性により一意。 -/
private theorem representedExt (X : Scheme.{u}) (a : LocallyDiscrete (Scheme.{u})ᵒᵖ)
    {x y : (representedScheme X).obj a} (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim (x.down ⟶ y.down) inferInstance f g

/-- 定理D.8 の補助。普遍点による表示の第1射影を点ごとの等式から復元する。 -/
private def representFiber
    (z' : Fiber (twoFiberProduct (schemePoint H y) (schemePoint H s)) Z)
    (p : Z ⟶ X) (hp : z'.obj.left.down.as = p)
    (hz : ∀ U : Scheme.{u}, Function.Bijective
      ((schemePoint _ z').app (.mk (op U))).toFunctor.obj) :
    SchemeRepresentationOver (twoFiberProduct (schemePoint H y) (schemePoint H s))
      (twoFiberProjection₁ (schemePoint H y) (schemePoint H s)) where
  total := Z
  projection := p
  equivalence := SchemeDescent.PseudofunctorEquivalenceOfFibers.equivalence (schemePoint _ z')
    (fun a => discreteEquiv _ (hz a.as.unop)) (fun _ => Iso.refl _)
  over := by
    apply Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
      (NatIso.ofComponents (fun f => eqToIso (by
        apply ULift.ext
        apply Discrete.ext
        change f.down.as ≫ z'.obj.left.down.as = f.down.as ≫ p
        rw [hp])) (by intros; exact representedExt X a _ _))) ?_
    intro a b k
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext f
    exact representedExt X b _ _

end Change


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
