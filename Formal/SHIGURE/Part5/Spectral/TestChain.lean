import Formal.SHIGURE.Part5.Spectral.TestEvalComplex
import Formal.SHIGURE.Part5.Spectral.TestGlobalCompare
import Formal.SHIGURE.Part5.Geometry.RootCompositionIso

/-!
# 定理D.8・16.32　試験射に沿う降下複体の制限と基底変更

## Implementation notes

試験圏の層全体で `evaluationChange` は自然変換である。全ての層で可逆性を仮定すると
補題D.6 を適用する前に余分な条件が要る。そこで各支持での比較を有限直和の射影で
複体に移し、二つの関手を合成する段階だけで `CellSheaf.complexIso_comp` を使う。
これにより根の層複体上で試験射による制限を補題D.6 の基底変更同型と同定する。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry
open SHIGURE.StackGeometry SHIGURE.SmallEtale
universe u v w v' w' v'' w''
namespace SHIGURE.Diagnostic

namespace CellSheaf

variable {S L : Type u} [Finite L]
  {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type v'} [Category.{w'} D] [Preadditive D] [HasFiniteBiproducts D]
  {E : Type v''} [Category.{w''} E] [Preadditive E] [HasFiniteBiproducts E]
  (F : L → (Set S)ᵒᵖ ⥤ C) (G : L → (Set S)ᵒᵖ ⥤ D) (H : L → (Set S)ᵒᵖ ⥤ E)

section

variable (T T' : C ⥤ E) [T.Additive] [T'.Additive] (j : T ⟶ T')
  (e : ∀ l, F l ⋙ T ≅ H l) (e' : ∀ l, F l ⋙ T' ≅ H l)
  (hc : ∀ l V, j.app ((F l).obj V) ≫ (e' l).hom.app V = (e l).hom.app V)

include hc

/-- 定理D.8 の比較に使う `termIso` の自然性。構成D.7 の有限直和への射影で
各支持の等式 `hc` を使う。試験射では `globalIso_compare` がこの等式を与える。 -/
theorem termIso_naturality {I : Type*} [Finite I] (a : I → Set S) :
    j.app (term F a) ≫ (termIso F H T' e' a).hom = (termIso F H T e a).hom := by
  apply ext
  intro i l
  rw [Category.assoc, termIso_hom_proj, ← j.naturality_assoc, hc, termIso_hom_proj]

/-- 定理D.8 に使う `complexIso` の自然性。構成16.31 の面単調な支持の下で
各支持の等式 `hc` を複体の射に移す。 -/
theorem complexIso_naturality {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (NatTrans.mapHomologicalComplex j (ComplexShape.up ℤ)).app (complex F U h) ≫
      (complexIso F H T' e' U h).hom = (complexIso F H T e U h).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | 0 => exact termIso_naturality F H T T' j e e' hc U.v
  | 1 => exact termIso_naturality F H T T' j e e' hc U.e
  | 2 => exact termIso_naturality F H T T' j e e' hc U.f
  | .ofNat (_n + 3) => exact (isZero_zero E).eq_of_tgt _ _
  | .negSucc _n => exact (isZero_zero E).eq_of_tgt _ _

end

/-- 定理D.8 の `complexIso_comp` を自然変換に沿う比較へ拡張する。
加法性は試験への制限と逆像から、各支持での可換性は `globalIso_compare` から得る。 -/
theorem complexIso_comp_natTrans
    (T : C ⥤ D) (T' : D ⥤ E) (T'' : C ⥤ E) [T.Additive] [T'.Additive] [T''.Additive]
    (j : T ⋙ T' ⟶ T'')
    (e : ∀ l, F l ⋙ T ≅ G l) (e' : ∀ l, G l ⋙ T' ≅ H l) (e'' : ∀ l, F l ⋙ T'' ≅ H l)
    (hc : ∀ l V, j.app ((F l).obj V) ≫ (e'' l).hom.app V =
      T'.map ((e l).hom.app V) ≫ (e' l).hom.app V)
    {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (NatTrans.mapHomologicalComplex j (ComplexShape.up ℤ)).app (complex F U h) ≫
      (complexIso F H T'' e'' U h).hom =
    (T'.mapHomologicalComplex (ComplexShape.up ℤ)).map (complexIso F G T e U h).hom ≫
      (complexIso G H T' e' U h).hom := by
  let c (l : L) : F l ⋙ T ⋙ T' ≅ H l :=
    (Functor.associator (F l) T T').symm ≪≫ Functor.isoWhiskerRight (e l) T' ≪≫ e' l
  have hc' (l : L) (V : (Set S)ᵒᵖ) :
      (c l).hom.app V = T'.map ((e l).hom.app V) ≫ (e' l).hom.app V :=
    Category.id_comp _
  refine (complexIso_naturality F H (T ⋙ T') T'' j c e''
    (fun l V => (hc l V).trans (hc' l V).symm) U h).trans ?_
  have a := complexIso_comp F G H T T' (T ⋙ T') (Iso.refl _) e e' c
    (fun l V => ((Category.id_comp _).trans (hc' l V)).symm) U h
  exact ((Category.id_comp _).symm.trans a.symm)

end CellSheaf

namespace Tests

open scoped RootFamily
attribute [local instance] hasSheafifyModule

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)} {L S : Type u}
  (p : ∀ Y : P.FullSubcategory, L → Set S → Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y) l V,
    (p Y l V).map f.hom.base.appTop.hom = p X l V)
  (d : ∀ Y l, ∀ {V W : Set S}, V ⊆ W → p Y l V ∣ p Y l W)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Λ : Type u) [Ring Λ] {X Y : P.FullSubcategory} (f : X ⟶ Y)
  (hm : ∀ l V, (p Y l V).Monic)

/-- 定理D.8 の `systemIso` は任意の試験射に沿う制限を補題D.6 の比較射に移す。
構成D.7 の多項式の基底変更則 `hp`、整除性 `d`、モニック性 `hm` を用いる。
商の滑らかな試験での閉性 `stable` は `smooth_restrict` による。 -/
theorem systemIso_compare (l : L) (V : (Set S)ᵒᵖ) :
    (evaluationChange stable Λ f).app ((system p hp d stable Λ l).obj V) ≫
      (systemIso p hp d stable Λ X l).hom.app V =
    (backward f.hom.base Λ).map ((systemIso p hp d stable Λ Y l).hom.app V) ≫
      (RootFamily.changeSystemIso (p Y) (p X) (d Y) (d X) f.hom.base.appTop.hom f.hom.base
        (Scheme.toSpecΓ_naturality f.hom.base).symm (hp f) hm Λ l).hom.app V :=
  globalIso_compare (fun Z => p Z l V.unop) (fun g => hp g l V.unop) stable Λ f

/-- 定理D.8・16.32 の降下複体の比較。構成D.7 の係数変更則、整除性、モニック性、
構成16.31 の有限な添字と面単調な支持の下で、任意の試験射に沿う切断の制限から
得た複体の射は、各試験での同定を介して補題D.6 の基底変更同型と一致する。 -/
theorem complexIso_compare [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (NatTrans.mapHomologicalComplex (evaluationChange stable Λ f) (ComplexShape.up ℤ)).app
      (complex p hp d stable Λ U h) ≫ (complexIso p hp d stable Λ X U h).hom =
    ((backward f.hom.base Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (complexIso p hp d stable Λ Y U h).hom ≫
        (RootFamily.changeComplexIso (p Y) (p X) (d Y) (d X) f.hom.base.appTop.hom f.hom.base
          (Scheme.toSpecΓ_naturality f.hom.base).symm (hp f) hm Λ U h).hom :=
  CellSheaf.complexIso_comp_natTrans (system p hp d stable Λ)
    (RootFamily.system Y.obj.base.toSpecΓ (p Y) (d Y) Λ)
    (RootFamily.system X.obj.base.toSpecΓ (p X) (d X) Λ)
    (evaluation stable Y Λ) (backward f.hom.base Λ) (evaluation stable X Λ)
    (evaluationChange stable Λ f) (systemIso p hp d stable Λ Y)
    (RootFamily.changeSystemIso (p Y) (p X) (d Y) (d X) f.hom.base.appTop.hom f.hom.base
      (Scheme.toSpecΓ_naturality f.hom.base).symm (hp f) hm Λ)
    (systemIso p hp d stable Λ X) (systemIso_compare p hp d stable Λ f hm) U h

end Tests
end SHIGURE.Diagnostic
