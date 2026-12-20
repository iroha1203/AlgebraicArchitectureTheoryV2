import Mathlib.CategoryTheory.Action
import Mathlib.Algebra.Module.LinearMap.Basic

/-! # The action on the solutions of (21.1)

## Implementation notes

Use mathlib's action category for the actual solution subtype. The
multiplicative tag expresses addition of vertex labels in the convention
of that category. Passing to the image of the vertex differential would
lose automorphisms. The identity verifying preservation of the equation
comes from Lemma 11.3 for the native scoped maps.
-/

namespace SHIGURE.Ariadne.EquationAction
open CategoryTheory
universe u i j l
variable {k : Type u} [CommRing k] {B : Type i} {H : Type j} {Y : Type l}
  [AddCommGroup B] [Module k B] [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  (D : H →ₗ[k] Y) (d : B →ₗ[k] H) (hd : ∀ b, D (d b) = 0) (r : Y)

/-- Translation on the fiber over a given right hand side of (21.1). -/
def shifts : MulAction (Multiplicative B) {h : H // D h = r} where
  smul b h := ⟨h.val + d b.toAdd, by rw [map_add, h.property, hd, add_zero]⟩
  one_smul h := by
    apply Subtype.ext
    change h.val + d 0 = h.val
    rw [map_zero, add_zero]
  mul_smul b c h := by
    apply Subtype.ext
    change h.val + d (b.toAdd + c.toAdd) = h.val + d c.toAdd + d b.toAdd
    rw [map_add, add_assoc, add_comm (d b.toAdd)]

/-- The solution action groupoid in Proposition 21.2, including empty fibers. -/
abbrev Fiber :=
  @ActionCategory (Multiplicative B) inferInstance {h : H // D h = r} (shifts D d hd r)

/-- Its object set is the exact equation fiber, with no choice of origin. -/
def points : {h : H // D h = r} ≃ Fiber D d hd r :=
  @ActionCategory.objEquiv (Multiplicative B) _ _ (shifts D d hd r)

variable {D d hd r}

/-- The edge value carried by a solution object. -/
def value (x : Fiber D d hd r) : H := ((points D d hd r).symm x).val

/-- The value of the object built from a solution is the supplied correction. -/
theorem points_value (h : {h : H // D h = r}) :
    value (points D d hd r h) = h.val := rfl

/-- Every object satisfies the equation for the specified input. -/
theorem equation (x : Fiber D d hd r) : D (value x) = r := ((points D d hd r).symm x).property

/-- A solution object is determined by its edge vector alone. -/
theorem value_injective : Function.Injective (value (D := D) (d := d) (hd := hd) (r := r)) :=
  fun _ _ e => (points D d hd r).symm.injective (Subtype.ext e)

variable {x y z : Fiber D d hd r}

/-- Read the full vertex cochain, including elements of the stabilizer. -/
def label (f : x ⟶ y) : B := Multiplicative.toAdd f.val

/-- Proposition 21.2. The arrow condition gives the translation on coefficients. -/
theorem target (f : x ⟶ y) : value y = value x + d (label f) :=
  congrArg Subtype.val f.property.symm

/-- Build an arrow for any permitted label with the stated effect. -/
def move (x y : Fiber D d hd r) (b : B) (e : value y = value x + d b) : x ⟶ y :=
  ⟨Multiplicative.ofAdd b, Subtype.ext e.symm⟩

/-- Building a morphism retains its chosen vertex label exactly. -/
theorem label_move (b : B) (e : value y = value x + d b) :
    label (move x y b e) = b := rfl

/-- Parallel arrows agree if they have equal labels. -/
theorem hom_ext {f g : x ⟶ y} (e : label f = label g) : f = g :=
  Subtype.ext (congrArg Multiplicative.ofAdd e)

/-- The identity reidentification is labelled by zero. -/
theorem label_id (x : Fiber D d hd r) : label (𝟙 x) = 0 := rfl

/-- Composition adds labels in travel order, by commutativity of the kernel. -/
theorem label_comp (f : x ⟶ y) (g : y ⟶ z) :
    label (f ≫ g) = label f + label g := add_comm (label g) (label f)

/-- Transport along an equality contributes no extra label. -/
theorem label_eqToHom (e : x = y) : label (eqToHom e) = 0 := by
  cases e
  rfl

end SHIGURE.Ariadne.EquationAction
