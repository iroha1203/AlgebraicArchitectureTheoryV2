import Formal.SHIGURE.Part5.Geometry.BettiStalk
import Formal.SHIGURE.Part5.Geometry.BettiSpecialize
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# 補題D.4　構造層の単位の芽での検査

## Implementation notes

同じ構造層の茎で恒等射と零射を識別する。切断上の等式から
局所環の非自明性に帰着させる。複体には、この関手を施してから剰余体に移す。
-/

open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}} (x : X)

local notation "F" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)

/-- 補題D.4 の一次の自由加群の例。構造層の単位を零にするかどうかで二つの射を区別する。 -/
theorem unit_test :
    let g := (Scheme.Modules.presheaf F).germ ⊤ x trivial (1 : Γ(X, ⊤))
    ((moduleStalk x).map (0 : F ⟶ F)) g = 0 ∧ ¬ ((moduleStalk x).map (𝟙 F)) g = 0 := by
  intro g
  constructor
  · rw [Functor.map_zero]
    rfl
  · rw [CategoryTheory.Functor.map_id]
    change g ≠ 0
    intro he
    obtain ⟨W, hw, i, j, eq⟩ := (Scheme.Modules.presheaf F).germ_eq x (U := ⊤) (V := ⊤)
      trivial trivial (1 : Γ(X, ⊤)) 0 (he.trans (map_zero _).symm)
    change X.presheaf.map i.op 1 = X.presheaf.map j.op 0 at eq
    have t := congrArg (X.presheaf.germ W x hw) eq
    simp only [map_one, map_zero, one_ne_zero] at t

open scoped SHIGURE.Diagnostic.Input

/-- 補題D.4 の自由複体に施す二つの関手。各項を剰余体に移してから一次を読む。 -/
example (P : CochainComplex X.Modules ℤ) :
    ModuleCat.{u} (X.residueField x) :=
  (((ModuleCat.extendScalars (X.residue x).hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((moduleStalk x).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).homology 1

end SHIGURE.Diagnostic.Betti
