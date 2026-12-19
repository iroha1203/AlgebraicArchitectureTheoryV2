import Formal.SHIGURE.Part5.Diagnostics.TransIso

/-!
# 定理16.6　局所条件からの十分性

## Implementation notes

粗セル上の条件により係数の持ち上げは同型になる。適合空間の消滅には各粗頂点の一次コホモロジーの消滅だけを使う。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の各局所ファイバーの一次コホモロジーが消えれば R は零。 -/
theorem R_zero (h : ∀ c, IsZero (CΦ m hm c)) : Subsingleton (R m hm) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  apply (coordinates (fun c => ↥(CΦ m hm c))).injective
  funext c
  exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero (h c)) _ _

/-- 定理16.6 末尾の十分条件。Φ と Γ が非空連結、Ψ が一点で、
各 Φ の一次コホモロジーが消えれば原始比較は一次の同型を誘導する。 -/
theorem T_bijective
    (hφ : ∀ c, Nonempty (Component (phi m hm c)) ∧ Subsingleton (Component (phi m hm c)))
    (hγ : ∀ e, Nonempty (Component (gamma m hm e)) ∧ Subsingleton (Component (gamma m hm e)))
    (hψ : ∀ f, Nonempty (Psi m f) ∧ Subsingleton (Psi m f))
    (h : ∀ c, IsZero (CΦ m hm c)) :
    Function.Bijective (T m hm) := by
  haveI := eta_iso m hm hφ hγ hψ
  refine (T_bijective_iff m hm).mpr ⟨?_,fun _ _ _ => (R_zero m hm h).elim _ _⟩
  exact (ConcreteCategory.isIso_iff_bijective
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) 1).map
      (eta m hm))).mp inferInstance

end SHIGURE.Diagnostic.Image
