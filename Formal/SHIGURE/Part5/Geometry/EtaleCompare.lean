import Formal.SHIGURE.Part5.Geometry.EtaleFiber
import Formal.SHIGURE.Part5.Geometry.EtaleInverse

/-!
# 補題D.1　直像の基底変更射と幾何ファイバーへの制限

## Implementation notes

本文の標準比較射を、近傍上の局所定数関数の引き戻しから随伴によって作る。
茎の抽象的な同型だけから層射を選ぶと、切断の引き戻しとの整合性が分からない。
ファイバーへの制限との可換性までを任意の射で扱い、有限性は茎の評価が
同型になることを示す段階で使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale

attribute [local instance] hasSheafifyModule

variable {Z Z' B B' : Scheme.{u}} {i : Z' ⟶ Z} {q : Z' ⟶ B'} {p : Z ⟶ B} {g : B' ⟶ B}
  (h : IsPullback i q p g)

/-- 補題D.1 の基底変更正方形から、各 étale 近傍上のスキームの間の射を得る。 -/
def compareAbove (U : B.Etale) : above q ((change g).obj U) ⟶ above p U :=
  (change_isPullback p U).lift (changeFst q ((change g).obj U) ≫ changeFst g U)
    ((overBase ((change q).obj ((change g).obj U))).hom ≫ i) (by
      rw [Category.assoc, (change_isPullback g U).w, ← Category.assoc,
        (change_isPullback q ((change g).obj U)).w, Category.assoc, Category.assoc, h.w])

/-- 補題D.1 の近傍上の比較を元の近傍に射影した式。 -/
theorem compareAbove_fst (U : B.Etale) :
    compareAbove h U ≫ changeFst p U = changeFst q ((change g).obj U) ≫ changeFst g U :=
  (change_isPullback p U).lift_fst _ _ _

/-- 補題D.1 の近傍上の比較を元の根スキームに射影した式。 -/
theorem compareAbove_snd (U : B.Etale) :
    compareAbove h U ≫ (overBase ((change p).obj U)).hom =
      (overBase ((change q).obj ((change g).obj U))).hom ≫ i :=
  (change_isPullback p U).lift_snd _ _ _

/-- 補題D.1 の近傍上の比較射は任意の近傍の細分と可換。 -/
theorem compareAbove_map {U V : B.Etale} (f : U ⟶ V) :
    compareAbove h U ≫ ((Scheme.Etale.forget Z).map ((change p).map f)).left =
      ((Scheme.Etale.forget Z').map ((change q).map ((change g).map f))).left ≫
        compareAbove h V := by
  apply (change_isPullback p V).hom_ext
  · rw [Category.assoc, ← (change_map_isPullback p f).w, ← Category.assoc, compareAbove_fst,
      Category.assoc, (change_map_isPullback g f).w, ← Category.assoc,
      (change_map_isPullback q ((change g).map f)).w, Category.assoc, Category.assoc,
      compareAbove_fst]
  · rw [Category.assoc, Over.w, compareAbove_snd, Category.assoc, compareAbove_snd,
      ← Category.assoc, Over.w]

variable (Λ : Type u) [Ring Λ]

/-- 補題D.1 の任意の診断係数環に対し、近傍上での局所定数関数の引き戻しを
順像への層射にまとめる。 -/
def compareAdj : direct p Λ ⟶ ((change g).sheafPushforwardContinuous (ModuleCat.{u+1} Λ)
    B.smallEtaleTopology B'.smallEtaleTopology).obj (direct q Λ) where
  val :=
    { app := fun U ↦ ModuleCat.ofHom (LocallyConstant.comapₗ Λ
        ⟨compareAbove h U.unop, (compareAbove h U.unop).continuous⟩)
      naturality := by
        intro V U f
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun s ↦ LocallyConstant.ext fun z ↦ ?_
        let t : LocallyConstant (above p V.unop) (ULift.{u+1} Λ) := s
        exact congrArg (fun a ↦ t a)
          (congrArg (fun k : above q ((change g).obj U.unop) ⟶ above p V.unop ↦ k z)
            (compareAbove_map h f.unop)) }

/-- 補題D.1 の任意の基底変更に対する標準比較射。逆像の存在は
`hasSheafifyModule` と左 Kan 拡張の存在から従う。 -/
def compare :
    ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).obj (direct p Λ) ⟶ direct q Λ :=
  (((change g).sheafAdjunctionContinuous (ModuleCat.{u+1} Λ)
    B.smallEtaleTopology B'.smallEtaleTopology).homEquiv _ _).symm (compareAdj h Λ)

/-- 補題D.1 の比較射を随伴で戻すと局所定数関数の引き戻しを復元する。 -/
theorem homEquiv_compare :
    ((change g).sheafAdjunctionContinuous (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).homEquiv _ _ (compare h Λ) = compareAdj h Λ :=
  Equiv.apply_symm_apply _ _

variable {Ω : Type u} [Field Ω] (x' : Spec (.of Ω) ⟶ B')

/-- 補題D.1 で指定した幾何点の上のファイバーは基底変更で保たれる。
二つの引き戻し正方形を縦に合成した普遍性による。 -/
def compareFiber : pullback x' q ≅ pullback (x' ≫ g) p :=
  ((IsPullback.of_hasPullback x' q).paste_vert h.flip).isoPullback

/-- 補題D.1 のファイバーの同型は幾何点上の射。 -/
theorem compareFiber_fst :
    (compareFiber h x').hom ≫ pullback.fst (x' ≫ g) p = pullback.fst x' q :=
  ((IsPullback.of_hasPullback x' q).paste_vert h.flip).isoPullback_hom_fst

/-- 補題D.1 のファイバーの同型を根スキームに射影した式。 -/
theorem compareFiber_snd :
    (compareFiber h x').hom ≫ pullback.snd (x' ≫ g) p = pullback.snd x' q ≫ i :=
  ((IsPullback.of_hasPullback x' q).paste_vert h.flip).isoPullback_hom_snd

/-- 補題D.1 のファイバーの同型と近傍上の比較は、持ち上げの対応と可換。 -/
theorem fiberTo_compareAbove {U : B.Etale} (y : (lifts (x' ≫ g)).obj U) :
    fiberTo x' q ((changeLifts g x').inv.app U y) ≫ compareAbove h U =
      (compareFiber h x').hom ≫ fiberTo (x' ≫ g) p y := by
  apply (change_isPullback p U).hom_ext
  · rw [Category.assoc, compareAbove_fst, ← Category.assoc, fiberTo_fst, Category.assoc,
      arrow_changeLifts_inv, IsPullback.lift_fst, Category.assoc, fiberTo_fst,
      ← Category.assoc, compareFiber_fst]
  · rw [Category.assoc, compareAbove_snd, ← Category.assoc, fiberTo_snd, Category.assoc,
      fiberTo_snd, compareFiber_snd]

/-- 補題D.1 のファイバーの同型に沿う局所定数関数の引き戻しは可逆。
逆方向は逆同相に沿う引き戻しである。 -/
theorem isIso_comap_compareFiber :
    IsIso (ModuleCat.ofHom (LocallyConstant.comapₗ (Z := ULift.{u+1} Λ) Λ
      ⟨(compareFiber h x').hom, (compareFiber h x').hom.continuous⟩)) :=
  (LocallyConstant.congrLeftₗ (Z := ULift.{u+1} Λ) Λ
    (compareFiber h x').hom.homeomorph.symm).toModuleIso.isIso_hom

variable [IsSepClosed Ω]

/-- 補題D.1 の標準比較射を各近傍の切断の芽に適用した式。
逆像の茎の同型を通じて、切断を引き戻した後の芽に一致する。 -/
theorem germ_compare {U : B.Etale} (y : (lifts (x' ≫ g)).obj U) :
    germ (x' ≫ g) (direct p Λ).val U y ≫ (inverseFiberIso g x').hom.app (direct p Λ) ≫
      (point x').sheafFiber.map (compare h Λ) =
    ModuleCat.ofHom (LocallyConstant.comapₗ Λ
      ⟨compareAbove h U, (compareAbove h U).continuous⟩) ≫
      germ x' (direct q Λ).val ((change g).obj U) ((changeLifts g x').inv.app U y) := by
  rw [inverseFiberIso_hom_app_comp, homEquiv_compare]
  let c := changePresheafFiber g x' (Λ := Λ)
  refine ((point (x' ≫ g)).toPresheafFiber_naturality_assoc (compareAdj h Λ).val
    U y (c.app (direct q Λ).val)).trans ?_
  exact congrArg ((compareAdj h Λ).val.app (op U) ≫ ·)
    (germ_changePresheafFiber g x' (direct q Λ).val U y)

/-- 補題D.1 の比較射を幾何ファイバー上で読むと、ファイバーの標準同型に沿う
関数の引き戻しとなる。有限性は可換性には不要。 -/
theorem compare_readFiber :
    (inverseFiberIso g x').hom.app (direct p Λ) ≫ (point x').sheafFiber.map (compare h Λ) ≫
      readFiber x' q Λ =
    readFiber (x' ≫ g) p Λ ≫ ModuleCat.ofHom (LocallyConstant.comapₗ Λ
      ⟨(compareFiber h x').hom, (compareFiber h x').hom.continuous⟩) := by
  apply (point (x' ≫ g)).presheafFiber_hom_ext (P := (direct p Λ).val)
  intro U y
  change germ (x' ≫ g) (direct p Λ).val U y ≫ _ = germ (x' ≫ g) (direct p Λ).val U y ≫ _
  rw [← Category.assoc ((inverseFiberIso g x').hom.app (direct p Λ)),
    ← Category.assoc, germ_compare, Category.assoc, germ_readFiber, ← Category.assoc, germ_readFiber]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s ↦ LocallyConstant.ext fun z ↦ ?_
  let t : LocallyConstant (above p U) (ULift.{u+1} Λ) := s
  exact congrArg (fun a ↦ t a)
    (congrArg (fun k : pullback x' q ⟶ above p U ↦ k z) (fiberTo_compareAbove h x' y))

/-- 補題D.1 の基底変更の茎での判定。元の射と引き戻した射について、
ファイバーへの評価が同型なら標準比較射はこの点の茎で同型になる。
二つの評価の可逆性は有限根スキームの茎の計算で解消する。 -/
theorem isIso_stalk_compare [IsIso (readFiber (x' ≫ g) p Λ)] [IsIso (readFiber x' q Λ)] :
    IsIso ((point x').presheafFiber.map (compare h Λ).val) := by
  haveI := isIso_comap_compareFiber h Λ x'
  change IsIso ((point x').sheafFiber.map (compare h Λ))
  apply (isIso_comp_right_iff _ (readFiber x' q Λ)).mp
  apply (isIso_comp_left_iff ((inverseFiberIso g x').hom.app (direct p Λ)) _).mp
  rw [compare_readFiber]
  infer_instance

end SHIGURE.SmallEtale
