import Formal.SHIGURE.Part5.Spectral.TestEval
import Formal.SHIGURE.Part5.Spectral.TestContinuous
import Formal.SHIGURE.Part5.Spectral.TestSheaf

/-!
# 定理D.8・16.32　試験圏上の根の層と各小 site への制限

## Implementation notes

補題D.6 の順像への自然同型から局所の層条件を得て、試験圏全体に移す。
この前層自体が層であるため、層化による切断の変更を経ずに比較ができる。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Λ : Type u) [Ring Λ]

/-- 定理D.8 の試験圏上の層。大域切断の多項式の引き戻し則から層条件を得る。 -/
def global : Sheaf (topology stable) (ModuleCat.{u+1} Λ) :=
  ⟨sections p hp Λ, isSheaf_of_localSite stable _ fun Y =>
    (Presheaf.isSheaf_of_iso_iff (evalIso p hp stable Y Λ)).mpr (direct (display p Y) Λ).2⟩

/-- 定理D.8 の層を各試験スキームの小 site に制限すると補題D.6 の順像を得る。 -/
def globalIso (Y : P.FullSubcategory) :
    (evaluation stable Y Λ).obj (global p hp stable Λ) ≅ direct (display p Y) Λ :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (evalIso p hp stable Y Λ)

/-- 定理D.8 の制限同型の前層での表示。 -/
theorem globalIso_val (Y : P.FullSubcategory) :
    (globalIso p hp stable Λ Y).hom.val = (evalIso p hp stable Y Λ).hom := rfl

end SHIGURE.Diagnostic.Tests
