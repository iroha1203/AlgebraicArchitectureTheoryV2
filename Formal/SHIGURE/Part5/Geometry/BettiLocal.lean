import Mathlib.AlgebraicGeometry.Restrict
import Formal.SHIGURE.Part5.Geometry.BettiStalk
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# 補題D.4　上に有界な有限階数自由局所代表

## Implementation notes

開集合上で各項が有限自由な複体を選ぶ。制限との比較には導来圏の同型を使い、
元の複体への一方向の準同型を要求しない。各点に近傍が存在すればよく、全体で
共通の上限や、負の次数での有界性を擬連接性に含めない。
-/

open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X Y : Scheme.{u}}

open Scheme.Modules

/-- 補題D.4 の近傍への制限は各切断の写像の和を保つ。 -/
instance restrict_additive (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).Additive where
  map_add := by intros; rfl

/-- 補題D.4 の開集合に制限した元の加群層複体。 -/
abbrev onOpen (E : CochainComplex X.Modules ℤ) (U : X.Opens) :=
  ((restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- 補題D.4 の開集合上の有限自由な各項。階数 0 も許す。 -/
abbrev standard (X : Scheme.{u}) (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))

/-- 補題D.4 の擬連接性。局所代表は各項が有限階数自由で、上に有界である。 -/
def PseudoCoherent (E : CochainComplex X.Modules ℤ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ (P : CochainComplex U.toScheme.Modules ℤ) (b : ℤ), P.IsStrictlyLE b ∧
      (∀ i, ∃ n, Nonempty (P.X i ≅ standard U.toScheme n)) ∧
      (letI := HasDerivedCategory.standard U.toScheme.Modules
       Nonempty (DerivedCategory.Q.obj (onOpen E U) ≅ DerivedCategory.Q.obj P))

/-- 命題D.5 の完全複体。局所代表の各項が有限階数自由で上下とも有界である。 -/
def Perfect (E : CochainComplex X.Modules ℤ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ (P : CochainComplex U.toScheme.Modules ℤ) (a b : ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ i, ∃ n, Nonempty (P.X i ≅ standard U.toScheme n)) ∧
      (letI := HasDerivedCategory.standard U.toScheme.Modules
       Nonempty (DerivedCategory.Q.obj (onOpen E U) ≅ DerivedCategory.Q.obj P))

/-- 命題D.5 で下の有界性を忘れると補題D.4 の仮定を満たす。 -/
theorem Perfect.pseudoCoherent {E : CochainComplex X.Modules ℤ} (h : Perfect E) :
    PseudoCoherent E := by
  intro x
  obtain ⟨U, hx, P, _, b, _, hb, hP, e⟩ := h x
  exact ⟨U, hx, P, b, hb, hP, e⟩

end SHIGURE.Diagnostic.Betti
