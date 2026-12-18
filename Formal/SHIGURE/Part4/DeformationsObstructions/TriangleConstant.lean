import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleEtaSections

/-! # The constant conormal sections in the basis η (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite

/-- The section of the line with constant coefficient a. -/
def constant (A : Opens Point) : ZMod 2 →+ (normal eta).obj (op A) :=
  (line A).toAddMonoidHom.comp (const A).toAddMonoidHom

/-- These sections restrict with identity coefficients. -/
theorem constant_map {A B : Opens Point} (i : B ⟶ A) (a : ZMod 2) :
    (normal eta).map i.op (constant A a) = constant B a :=
  line_map i (const A a)

/-- The basis element maps to the original global residual restricted to this open. -/
theorem constant_one (A : Opens Point) :
    (includeNormal eta).app (op A) (constant A 1) =
      ((((law eta).generated J).square J).project J).app (op A) (const A eta) :=
  send_apply eta (multiples A (const A 1))

/-- On connected opens the constant coefficients are unique and exhaustive. -/
theorem constant_bijective {A : Opens Point} (h : _root_.IsConnected (A : Set Point)) :
    Function.Bijective (constant A) := by
  obtain ⟨x,hx⟩ := h.1
  exact (line A).bijective.comp
    (onConnected (R := ZMod 2) h.2 ⟨x,hx⟩).symm.bijective

/-- The global coefficient group on the six-point space. -/
def globalLine : ZMod 2 ≃+ (normal eta).obj (op W) :=
  AddEquiv.ofBijective (constant W) (constant_bijective whole)

end SHIGURE.Triangle
