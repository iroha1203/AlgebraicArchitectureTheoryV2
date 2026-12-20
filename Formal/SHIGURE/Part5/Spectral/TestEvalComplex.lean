import Formal.SHIGURE.Part5.Spectral.TestSystem

/-!
# 定理D.8・16.32　試験圏の層複体を各小 étale site に制限した複体

## Implementation notes

各支持での順像との同型だけでは、構成D.7 の微分との可換性が得られない。
根スキームの埋め込みに沿う制限を各近傍で比較し、支持についての自然同型にまとめる。
これにより、各次数の直和の同型と微分との可換性には `CellSheaf.complexIso` を使える。
試験対象の étale 制限への閉性 `stable` は滑らかな試験では `smooth_restrict` が与える。
-/

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

open scoped RootFamily

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}

/-- 定理D.8 の `globalIso` は構成D.7 の面の制限と可換。試験射に対する係数の
自然性 `hp`, `hq` と支持の包含による整除 `d` を各 étale 近傍で使う。 -/
theorem globalIso_face
    (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
    (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
    (q : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
    (hq : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (q Y).map f.hom.base.appTop.hom = q X)
    (d : ∀ Y, q Y ∣ p Y)
    (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
      P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
    (Λ : Type u) [Ring Λ] (Y : P.FullSubcategory) :
    (evaluation stable Y Λ).map
        (⟨face p hp q hq d Λ⟩ : global p hp stable Λ ⟶ global q hq stable Λ) ≫
      (globalIso q hq stable Λ Y).hom =
    (globalIso p hp stable Λ Y).hom ≫ restriction (display p Y) (display q Y) Λ
      (RootFamily.embed Y.obj.base.toSpecΓ (d Y)) (RootFamily.embed_display _ (d Y)) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant ((roots p hp).obj (restrict stable Y U.unop)) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : above (display q Y) U.unop ⟶
    (roots p hp).obj (restrict stable Y U.unop) => t (k z))
    (aboveIso_inv_embed p hp q hq d stable Y U.unop)

variable {L S : Type u}
  (p : ∀ Y : P.FullSubcategory, L → Set S → Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y) l V,
    (p Y l V).map f.hom.base.appTop.hom = p X l V)
  (d : ∀ Y l, ∀ {V W : Set S}, V ⊆ W → p Y l V ∣ p Y l W)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Λ : Type u) [Ring Λ] (Y : P.FullSubcategory)

/-- 定理D.8 の試験対象での比較を支持について自然にしたもの。
構成D.7 の多項式の基底変更則 `hp` と整除 `d` から各面での自然性を得る。 -/
def systemIso (l : L) :
    system p hp d stable Λ l ⋙ evaluation stable Y Λ ≅
      RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ l :=
  NatIso.ofComponents (fun V =>
    globalIso (fun X => p X l V.unop) (fun f => hp f l V.unop) stable Λ Y) (by
      intro V W f
      exact globalIso_face (fun X => p X l V.unop) (fun g => hp g l V.unop)
        (fun X => p X l W.unop) (fun g => hp g l W.unop)
        (fun X => d X l (leOfHom f.unop)) stable Λ Y)

/-- 定理D.8 の `systemIso` は各支持で、構成D.7 の係数変更則から得た
順像への比較を成分とする。 -/
theorem systemIso_hom_app (l : L) (V : Set S) :
    (systemIso p hp d stable Λ Y l).hom.app (op V) =
      (globalIso (fun X => p X l V) (fun f => hp f l V) stable Λ Y).hom := rfl

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 定理D.8・16.32 の試験対象への引き戻し一致。構成D.7 の係数変更則と整除、
構成16.31 の有限個の読み出しと面単調な支持の下で、補題D.6 の任意の係数環について
試験圏の層複体の制限をその試験スキームの根の層複体と同定する。 -/
def complexIso :
    ((evaluation stable Y Λ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complex p hp d stable Λ U h) ≅ RootFamily.complex Y.obj.base.toSpecΓ (p Y) (d Y) Λ U h :=
  CellSheaf.complexIso (system p hp d stable Λ)
    (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ)
    (evaluation stable Y Λ) (systemIso p hp d stable Λ Y) U h

/-- 定理D.8 の `complexIso` の頂点成分。構成16.31 の有限直和の射影を介して
各頂点の支持での `globalIso` を得る。 -/
theorem complexIso_zero (i : K.V) (l : L) :
    (complexIso p hp d stable Λ Y U h).hom.f 0 ≫
      CellSheaf.proj (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ) U.v i l =
    (evaluation stable Y Λ).map (CellSheaf.proj (system p hp d stable Λ) U.v i l) ≫
      (globalIso (fun X => p X l (U.v i)) (fun f => hp f l (U.v i)) stable Λ Y).hom :=
  CellSheaf.complexIso_hom_f_zero_proj (system p hp d stable Λ)
    (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ)
    (evaluation stable Y Λ) (systemIso p hp d stable Λ Y) U h i l

/-- 定理D.8 の `complexIso` の辺成分。構成16.31 の有限直和の射影を介して
各辺の支持での `globalIso` を得る。 -/
theorem complexIso_one (i : K.E) (l : L) :
    (complexIso p hp d stable Λ Y U h).hom.f 1 ≫
      CellSheaf.proj (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ) U.e i l =
    (evaluation stable Y Λ).map (CellSheaf.proj (system p hp d stable Λ) U.e i l) ≫
      (globalIso (fun X => p X l (U.e i)) (fun f => hp f l (U.e i)) stable Λ Y).hom :=
  CellSheaf.complexIso_hom_f_one_proj (system p hp d stable Λ)
    (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ)
    (evaluation stable Y Λ) (systemIso p hp d stable Λ Y) U h i l

/-- 定理D.8 の `complexIso` の面成分。構成16.31 の有限直和の射影を介して
各面の支持での `globalIso` を得る。 -/
theorem complexIso_two (i : K.F) (l : L) :
    (complexIso p hp d stable Λ Y U h).hom.f 2 ≫
      CellSheaf.proj (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ) U.f i l =
    (evaluation stable Y Λ).map (CellSheaf.proj (system p hp d stable Λ) U.f i l) ≫
      (globalIso (fun X => p X l (U.f i)) (fun f => hp f l (U.f i)) stable Λ Y).hom :=
  CellSheaf.complexIso_hom_f_two_proj (system p hp d stable Λ)
    (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ)
    (evaluation stable Y Λ) (systemIso p hp d stable Λ Y) U h i l

end SHIGURE.Diagnostic.Tests
