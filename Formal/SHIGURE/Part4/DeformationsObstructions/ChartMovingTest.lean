import Formal.SHIGURE.Part4.DeformationsObstructions.ChartFillMap
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest

/-! # Fixing one of two parallel loops in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
namespace Test
namespace MovingChart

/-- Prescribe only the translation loop, leaving the signed loop free. -/
def layout : Layout (compareWith backward) where
  P := {
    vertices := Set.univ
    edges := {e | e.2.2 = false}
    faces := ∅
    triples := ∅
    edge := fun _ _ => ⟨trivial,trivial⟩
    face := fun _ h => h.elim
    triple := fun _ h => h.elim
  }
  candidates := ∅
  outside _ h := h.elim

/-- Prescribe translation by one on the fixed loop. -/
def fixed : signs.Constants (compareWith backward) layout ℤ :=
  ⟨fun _ => (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ),0⟩

/-- The concrete maps contain the required translation on that loop. -/
def given : fixed.Extensions ℤ := by
  refine ⟨maps,fun i => ?_⟩
  have h : i.val.2.2 = false := i.property
  rw [Core.values,maps,realize_zero,if_neg (by rw [h];decide)]
  rfl

/-- The named loops form a finite set. -/
local instance loopsFinite : Finite (Edge Unit) := by
  change Finite (Σ _ : Unit, Σ _ : Unit, Bool)
  infer_instance

/-- Vertex of rank one. -/
local instance free : ∀ x, Module.Free ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Free ℤ ℤ)

/-- The original vertex is finitely generated. -/
local instance finite : ∀ x, Module.Finite ℤ (signs.A x) :=
  fun _ => inferInstanceAs (Module.Finite ℤ ℤ)

/-- A relative polynomial point recovers both actual operations. -/
theorem recovered : (fixed.ambientEquiv ℤ (fixed.atFamily ℤ given)).val = maps :=
  congrArg Subtype.val ((fixed.ambientEquiv ℤ).apply_symm_apply given)

/-- No polynomial point can erase the fixed translation. -/
theorem cannot_erase (g : fixed.Extensions ℤ) :
    signs.values ℤ g.val ⟨(),(),false⟩ ≠ 0 := by
  intro e
  have h := g.property ⟨⟨(),(),false⟩,rfl⟩
  have a : (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ) = 0 := h.symm.trans e
  have b := congrArg (TensorProduct.lid ℤ ℤ) a
  rw [lid_tmul,one_smul,map_zero] at b
  exact one_ne_zero b

end MovingChart
end Test

end SHIGURE.AffineReduction
