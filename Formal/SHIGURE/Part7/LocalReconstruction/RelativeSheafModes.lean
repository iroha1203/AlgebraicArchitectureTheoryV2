import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.CopyingReconstruction

/-! # Sheaf and locally split copying inputs for Theorem 22.5

The sheaf condition and interpretation of the named Laws stay on the
original site. The copying model category also retains the simultaneous
local splitting condition. Neither row requires a global trivialization.

## Implementation notes

Apply Theorem 22.5 to the full subcategories singled out by the geometric conditions
in §22.2. Trivializing the sheaf globally would exclude some locally split objects and
require a choice of global coordinates.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Relative

open AlgebraicGeometry CategoryTheory ConstrainedChanges SemanticChanges SheafTables

namespace Modes

variable {C : Type v} [Category.{w} C] (T : Theory.{u}) (J : GrothendieckTopology C)

/-- Law models with local existential and disjunctive witnesses on covers. -/
def sheaf : Row (Diagram.semanticLaws T J).FullSubcategory :=
  Row.ofIso (Diagram.modelIso T J)

/-- On a fixed diagram, every arrow of its actual identification assembles
as the prescribed map of sheaf structures. -/
theorem sheaf_mark {a b : (Diagram.laws T J).FullSubcategory} (α : a ≅ b) :
    ((sheaf T J).reading.inverse.map α.hom).hom = Diagram.assembleHom α.hom.hom ∧
    ((sheaf T J).reading.inverse.map α.inv).hom = Diagram.assembleHom α.inv.hom :=
  ⟨rfl,rfl⟩

variable (X : Scheme.{u})

/-- The mode retaining the common local splitting over the whole scheme. -/
def copying : Row (Copying.zariskiCopyingProperty T X).FullSubcategory :=
  Row.ofIso (CopyingTables.iso T X)

/-- The original copying coefficient category, using its actual realization. -/
def copyingCoefficient {base : CoefficientRing.{u}} (R : CoefficientAlgebra base) :
    Row ((Copying.copyingMode base T).Models R) :=
  Row.ofEquivalence (CopyingTables.modeEquivalence T R)

/-- The fixed record still displays the original map of locally split models. -/
theorem copying_fixed (p : EndpointChoice)
    (a : ModelGroupoid (Copying.zariskiCopyingProperty T X).FullSubcategory)
    (x : EndpointFiber (p.functor _) a) :
    (((copying T X).fixed p a).functor.obj x).fst.of.hom =
      (CopyingTables.reading T X).map x.fst.of.hom := rfl

end Modes

end SHIGURE.Reconstruction.Relative
