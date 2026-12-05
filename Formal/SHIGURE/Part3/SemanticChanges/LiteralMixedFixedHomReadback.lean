import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomConstruction

/-! # Original carrier functions from every actual quotient FixedHom

Theorem 7.6 reads all original arrows, not only arrows built by completion.
The actual pullback carrier equality returns their values in the independently
supplied target carrier. Transport to the canonical representative retains
the same values and adds no representative data to the original arrow.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The original carrier family of any actual quotient FixedHom, read in the independent target carriers. -/
def fixedHomMaps (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    (s : P.theory.signature.SortType) → A.model.obj.carrier s →
      B.model.obj.carrier (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom f) s) :=
  fun s x => cast (ClosedFixedTheory.pullbackObj_carrier D f B s) (g.modelHom.hom.onSort s x)

/-- Carrier-family API: every value is exactly the original arrow component with the prescribed pullback cast. -/
theorem fixedHomMaps_apply (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B))
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    fixedHomMaps f D A B g s x =
      cast (ClosedFixedTheory.pullbackObj_carrier D f B s) (g.modelHom.hom.onSort s x) := rfl

/-- Read every original variable-sort map directly from an arbitrary actual FixedHom. -/
def fromFixedHomMaps (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) : VariableMaps f D A B :=
  fun s => fixedHomMaps f D A B g s.val

/-- Raw-map API: no original variable component changes when the full family is restricted. -/
theorem fromFixedHomMaps_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B))
    (s : VariableSort P) (x : A.model.obj.carrier s.val) :
    fromFixedHomMaps f D A B g s x = fixedHomMaps f D A B g s.val x := rfl

/-- Transport the whole original model arrow to the actual canonical representative's pullback. -/
def representativeModelHom (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B)) :
    A.model ⟶ (representative f).pullback.obj B.model :=
  g.modelHom ≫ eqToHom (representativePullbackModelEq f D B).symm

/-- Every representative-valued component retains the original arrow's quotient-indexed target value. -/
theorem representativeModelHom_apply (f : P ⟶ Q) (D : Structure K)
    (A : P.fixedModels D) (B : Q.fixedModels D)
    (g : FixedModel.Hom A ((ClosedFixedTheory.pullback D f).obj B))
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (congrArg B.model.obj.carrier (congrFun (representative_onSort f) s))
        ((representativeModelHom f D A B g).hom.onSort s x) = fixedHomMaps f D A B g s x := by
  simp only [representativeModelHom, fixedHomMaps, Model.comp_apply, Model.eqToHom_apply, cast_cast]

/-- The existing primitive conditions select all lawful raw families without introducing a new preservation predicate. -/
abbrev LawfulVariableMaps (f : P ⟶ Q) (D : Structure K) (A : P.fixedModels D) (B : Q.fixedModels D) :=
  {H : VariableMaps f D A B //
    PrimitivePreserves (representative f) A.model B.model (completeH f D A B H)}

end SHIGURE.SemanticChanges.LiteralMixed
