import Formal.SHIGURE.Part5.Spectral.TestGlobal
import Formal.SHIGURE.Part5.Spectral.TestFace
import Formal.SHIGURE.Part5.Geometry.RootComplexChange

/-!
# 定理D.8・16.32　試験圏上の根の層複体

## Implementation notes

試験射による係数変更則と、支持の包含による整除を別々に指定する。
これにより特性多項式の積と不変スカラーの積を同じ構成で扱える。
有限直和は試験圏上の層の有限積から得る。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)} {L S : Type u}
  (p : ∀ Y : P.FullSubcategory, L → Set S → Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y) l V,
    (p Y l V).map f.hom.base.appTop.hom = p X l V)
  (d : ∀ Y l, ∀ {V W : Set S}, V ⊆ W → p Y l V ∣ p Y l W)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Λ : Type u) [Ring Λ]

/-- 定理D.8 の支持に関する反変関手。微分の各成分で使う射を整除で与える。 -/
def system (l : L) : (Set S)ᵒᵖ ⥤ Sheaf (topology stable) (ModuleCat.{u+1} Λ) where
  obj V := global (fun Y => p Y l V.unop) (fun f => hp f l V.unop) stable Λ
  map {V W} f := ⟨face (fun Y => p Y l V.unop) (fun g => hp g l V.unop)
    (fun Y => p Y l W.unop) (fun g => hp g l W.unop) (fun Y => d Y l (leOfHom f.unop)) Λ⟩
  map_id V := by
    apply (sheafToPresheaf _ _).map_injective
    exact face_id (fun Y => p Y l V.unop) (fun g => hp g l V.unop) Λ
  map_comp {V W T} f g := by
    apply (sheafToPresheaf _ _).map_injective
    exact (face_comp (fun Y => p Y l V.unop) (fun k => hp k l V.unop)
      (fun Y => p Y l W.unop) (fun k => hp k l W.unop) (fun Y => d Y l (leOfHom f.unop))
      (fun Y => p Y l T.unop) (fun k => hp k l T.unop) (fun Y => d Y l (leOfHom g.unop)) Λ).symm

/-- 定理D.8 の層の有限直和。試験圏の位相と係数環を固定する。 -/
scoped instance finiteBiproducts :
    HasFiniteBiproducts (Sheaf (topology stable) (ModuleCat.{u+1} Λ)) := by
  letI : HasFiniteProducts (ModuleCat.{u+1} Λ) := ⟨fun _ => ModuleCat.hasLimitsOfShape⟩
  apply HasFiniteBiproducts.of_hasFiniteProducts

/-- 定理D.8 の試験圏上に降下した層複体。有限セル、ラベル、支持は構成16.31 による。 -/
abbrev complex [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    CochainComplex (Sheaf (topology stable) (ModuleCat.{u+1} Λ)) ℤ :=
  CellSheaf.complex (system p hp d stable Λ) U h

end SHIGURE.Diagnostic.Tests
