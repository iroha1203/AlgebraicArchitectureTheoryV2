import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootProductChange

/-!
# 構成16.8・D.7　重なりにおける各チャートの標準比較

## Implementation notes

重なりに写る任意の試験スキームを取ると、二重・三重の重なりを同じ形で扱える。
大域切断に引き戻した読み出しが一致する限り、各チャートからの比較には同じ多項式を使う。
重なりそのものをアフィンとする必要はない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar

open RootFamily
attribute [local instance] hasSheafifyModule
variable {T : Scheme.{u}} {L S : Type u} {R : CommRingCat.{u}} (g : T ⟶ Spec R)

/-- 付録D.2 の重なりにおいて、アフィンチャートの座標を大域関数に引き戻す射。 -/
abbrev overlapMap : R →+* Γ(T, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ g.appTop).hom

/-- 付録D.2 の係数射は、試験スキームからチャートへの元の射を復元する。 -/
theorem overlapMap_spec :
    T.toSpecΓ ≫ Spec.map (ofHom (overlapMap g)) = g ≫ 𝟙 _ := by
  change T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = _
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv]

variable [Finite S] (a : L → S → R) (c : L → S → Γ(T, ⊤))
  (e : ∀ l s, overlapMap g (a l s) = c l s) (Λ : Type u) [Ring Λ]

/-- 付録D.2 の重なりへの逆像。 -/
abbrev inverse (g : T ⟶ Spec R) (Λ : Type u) [Ring Λ] :=
  (change g).sheafPullback (ModuleCat.{u+1} Λ)
    (Spec R).smallEtaleTopology T.smallEtaleTopology

/-- 付録D.2 の各チャートの根の層を重なりでの共通の読み出しに移す同型。
支持の制限について自然で、係数写像はチャート射から構成したものを使う。 -/
def overlapSystem (l : L) :
    system (𝟙 (Spec R)) (product (linear a)) (product_dvd (linear a)) Λ l ⋙ inverse g Λ ≅
    system T.toSpecΓ (product (linear c)) (product_dvd (linear c)) Λ l :=
  changeSystemIso _ _ _ _ (overlapMap g) g (overlapMap_spec g)
    (linear_map _ e) (product_monic (linear_monic a)) Λ l

/-- 付録D.2 の各チャートからの射を各支持で読むと、補題D.1 の標準比較射になる。 -/
theorem overlapSystem_hom (l : L) (V : Set S) :
    (overlapSystem g a c e Λ l).hom.app (op V) =
      compare (transition_isPullback _ _ (overlapMap_spec g) (linear_map _ e l V)) Λ := rfl

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 付録D.2 の各チャートから引き戻した複体を重なりでの共通の複体に移す同型。 -/
def overlapComplex :
    ((inverse g Λ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (scalarComplex (𝟙 (Spec R)) a Λ U h) ≅ scalarComplex T.toSpecΓ c Λ U h :=
  changeComplexIso _ _ _ _ (overlapMap g) g (overlapMap_spec g)
    (linear_map _ e) (product_monic (linear_monic a)) Λ U h

end SHIGURE.Diagnostic.Scalar
