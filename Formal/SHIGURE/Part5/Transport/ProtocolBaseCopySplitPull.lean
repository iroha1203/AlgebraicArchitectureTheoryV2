import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplit
import Formal.SHIGURE.Part5.Transport.ProtocolBaseState

/-!
# 構成14.10b　分裂表示の係数変更

## Implementation notes

底の可換正方形による二つの引き戻しの標準比較を状態・観測の双方に用いる。
引き戻した被覆上で同じ native 図式が表示を与える。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {I : Type v} [Category.{w} I]
    {O : I ⥤ ZariskiSheaf X}

variable {B : Scheme.{u}} {f : Y ⟶ X} {k : Z ⟶ X} {g : B ⟶ Y} {p : B ⟶ Z}

/-- 可換正方形の両辺に沿う逆像の自然同型。 -/
def pullIso (e : g ≫ f = p ≫ k) : pull f ⋙ pull g ≅ pull k ⋙ pull p :=
  Scheme.zariskiTopology.overMapPullbackComp (Type u) g f ≪≫
    eqToIso (congrArg pull e) ≪≫
    (Scheme.zariskiTopology.overMapPullbackComp (Type u) p k).symm

/-- 片の表示を可換正方形に沿って引き戻す。 -/
def onPiece (e : g ≫ f = p ≫ k) {D : I ⥤ ZariskiSheaf X} {N : I ⥤ Type u}
    (s : D ⋙ pull k ≅ N ⋙ labels Z) : (D ⋙ pull f) ⋙ pull g ≅ N ⋙ labels B :=
  ((Functor.whiskeringLeft _ _ _).obj D).mapIso (pullIso e) ≪≫
    ((Functor.whiskeringRight _ _ _).obj (pull p)).mapIso s

/-- 表示の各成分は標準比較と元の表示の逆像の合成。 -/
theorem onPiece_app (e : g ≫ f = p ≫ k) {D : I ⥤ ZariskiSheaf X} {N : I ⥤ Type u}
    (s : D ⋙ pull k ≅ N ⋙ labels Z) (a : I) :
    (onPiece e s).hom.app a = (pullIso e).hom.app (D.obj a) ≫ (pull p).map (s.hom.app a) :=
  rfl

/-- 二つの正方形を水平に合成する。 -/
theorem pasting {C D E : Type*} [Category C] [Category D] [Category E]
    {R : C ⥤ E} {S : C ⥤ D} {T : D ⥤ E} (δ : R ≅ S ⋙ T)
    {a b : C} {c d : D} (m : a ⟶ b) (x : S.obj a ⟶ c) (y : S.obj b ⟶ d) (n : c ⟶ d)
    (h : S.map m ≫ y = x ≫ n) :
    R.map m ≫ δ.hom.app b ≫ T.map y = (δ.hom.app a ≫ T.map x) ≫ T.map n := by
  rw [← Category.assoc,δ.hom.naturality,Category.assoc,Category.assoc,
    Functor.comp_map,← T.map_comp,h,T.map_comp]

/-- 定数層の写像は逆像で不変。 -/
theorem pull_labels (p : B ⟶ Z) {a b : Type u} (m : a ⟶ b) :
    (labels B).map m = (pull p).map ((labels Z).map m) := rfl

/-- 頂点での係数変更後の観測。 -/
theorem pull_observation (f : Y ⟶ X) (g : B ⟶ Y) (A : Over O) (a : I) :
    (pull g).map (((models (pull f) O).obj A).hom.app a) =
      (pull f ⋙ pull g).map (A.hom.app a) := rfl

/-- 状態と値を同時に引き戻すときの観測の正方形。 -/
def Chart.change (e : g ≫ f = p ≫ k) {A : Over O} (s : Chart A k) :
    Chart ((models (pull f) O).obj A) g where
  values := s.values
  native := s.native
  state := onPiece e s.state
  value := onPiece e s.value
  square a := by
    rw [onPiece_app,onPiece_app,pull_observation,pull_labels p]
    exact pasting (R := pull f ⋙ pull g) (a := A.left.obj a) (b := O.obj a)
      (c := (labels Z).obj (s.native.left.obj a)) (d := (labels Z).obj (s.values.obj a))
      (S := pull k) (T := pull p) (pullIso e) (A.hom.app a)
      (s.state.hom.app a) (s.value.hom.app a) ((labels Z).map (s.native.hom.app a)) (s.square a)

/-- 状態と固定値の操作・観測は引き戻した被覆の各片で同時に分裂する。 -/
theorem split_pull (f : Y ⟶ X) {A : Over O} (h : split O A) :
    split (O ⋙ pull f) ((models (pull f) O).obj A) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C.pullback₁ f,fun i => ?_⟩
  obtain ⟨s⟩ := hC i
  exact ⟨s.change (C.pullbackHom_map f i).symm⟩

end SHIGURE.Transport.Execution.Marked.Change.Copy
