import Formal.SHIGURE.Part5.Spectral.TestSmooth
import Formal.SHIGURE.Part2.Quotient.RealizationAlgebraicStack

/-!
# 定理D.8・16.32　充満忠実な擬自然変換に沿う普遍点の輸送

## Implementation notes

第6章の実現のアトラスで構成済みの普遍フレームを、定理6.7 の充満忠実な
フレーム関手で商へ移す。両脚の同型で比較射を運び、任意の試験スキームで
可逆な比較射全体を保ち、引き戻しと可換することを確認する。
これにより商の 2-ファイバー積そのものを表す。単に同型類に移ると比較射を失う。
表示の第1射影は普遍点の左成分と一致する射を選ぶ。表示を展開したまま
同型の可換性を調べるとカーネル検査が重いため、表現可能な擬関手間の比較へ分離する。
生成する simp 補題は表示の全空間と射影を引数のスキームと射へ簡約する。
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
def universalTransfer :
    Fiber (twoFiberProduct (schemePoint H y) (schemePoint H s)) Z :=
  ((twoFiberProduct (schemePoint H y) (schemePoint H s)).map
    e.hom.op.toLoc).toFunctor.obj (transfer J ex et z)

/-- 定理D.8 の普遍点の第1射影。全空間の同型で元の射影を引き戻す。 -/
theorem universalTransfer_left :
    (universalTransfer J ex et z e).obj.left.down.as = e.hom ≫ z.obj.left.down.as := rfl

/-- 定理D.8 の普遍点の第2射影。全空間の同型で元の射影を引き戻す。 -/
theorem universalTransfer_right :
    (universalTransfer J ex et z e).obj.right.down.as = e.hom ≫ z.obj.right.down.as := rfl

/-- 定理D.8 の普遍点の API。定理6.7 の充満忠実性と元の表示による全単射を使う。 -/
theorem universalTransfer_bijective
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

/-- 定理D.8 の補助。表現可能な擬関手間の同型を点ごとに与える。
射の可換性は値の圏の離散性で従う。 -/
private def representedIso
    (L R : (representedScheme Z).StrongTrans (representedScheme X))
    (h : ∀ a f, (L.app a).toFunctor.obj f = (R.app a).toFunctor.obj f) :
    TransIso L R := by
  apply Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk
    (NatIso.ofComponents (fun f => eqToIso (h a f)) (by intros; exact representedExt X a _ _))) ?_
  intro a b k
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext f
  exact representedExt X b _ _

/-- 定理D.8 の補助。普遍点による表示の第1射影を点ごとの等式から復元する。 -/
@[simps! total projection]
def representFiber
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
  over := representedIso _ _ (by
    intro a f
    apply ULift.ext
    apply Discrete.ext
    change f.down.as ≫ z'.obj.left.down.as = f.down.as ≫ p
    rw [hp])

end Change

end SHIGURE.Diagnostic.Tests
