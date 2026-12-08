import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveStateMaps
import Mathlib.CategoryTheory.Products.Basic

/-! # Degree-free primitive comparison groupoid at a fixed interpretation -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels

open AlgebraicGeometry CategoryTheory

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Primitive comparison objects retain both independent models and the original sheaf maps. -/
structure PrimitiveSheafChange (X : Scheme.{u}) (i : Interpretation S T) where
  source : LocallyFreePolynomialModels X S
  target : LocallyFreePolynomialModels X T
  state : PrimitiveStateMap i source target

/-- The original fixed-interpretation category of all native changes. -/
abbrev InterpretationComma (X : Scheme.{u}) (i : Interpretation S T) :=
  Comma (𝟭 (LocallyFreePolynomialModels X S)) (interpretationPullbackFunctor (X := X) i)

namespace PrimitiveSheafChange

variable {X : Scheme.{u}} {i : Interpretation S T}

/-- The literal primitive state presents an actual comma object. -/
def toComma (M : PrimitiveSheafChange X i) : InterpretationComma X i :=
  ⟨M.source, M.target, M.state.toHom⟩

/-- Endpoint isomorphisms preserve the two original models and commute on every original carrier. -/
structure Comparison (M N : PrimitiveSheafChange X i) where
  sourceIso : M.source ≅ N.source
  targetIso : M.target ≅ N.target
  comm (s : S.signature.SortType) :
    sourceIso.hom.onSort s ≫ N.state.onSort s = M.state.onSort s ≫ targetIso.hom.onSort (i.onSort s)

namespace Comparison

variable {M N L : PrimitiveSheafChange X i}

/-- The whole raw comparison is determined by the two original model isomorphisms. -/
@[ext] theorem ext {f g : Comparison M N}
    (left : f.sourceIso = g.sourceIso) (right : f.targetIso = g.targetIso) : f = g := by
  cases f
  cases g
  cases left
  cases right
  rfl

/-- The primitive carrier square is equivalent to the native model-Hom square. -/
theorem comm_iff (a : M.source ≅ N.source) (b : M.target ≅ N.target) :
    (∀ s, a.hom.onSort s ≫ N.state.onSort s = M.state.onSort s ≫ b.hom.onSort (i.onSort s)) ↔
      a.hom ≫ N.state.toHom = M.state.toHom ≫ (interpretationPullbackFunctor i).map b.hom := by
  constructor
  · intro w
    apply Hom.ext
    funext s
    simpa only [comp_onSort, PrimitiveStateMap.toHom_onSort,
      interpretationPullbackFunctor_map_onSort] using w s
  · intro w s
    have atSort := congrArg (fun h : M.source ⟶ N.target.interpretationPullback i => h.onSort s) w
    simpa only [comp_onSort, PrimitiveStateMap.toHom_onSort,
      interpretationPullbackFunctor_map_onSort] using atSort

/-- Construct the whole native comparison from the primitive carrier square. -/
def toCommaIso (f : Comparison M N) : M.toComma ≅ N.toComma :=
  Comma.isoMk f.sourceIso f.targetIso ((comm_iff _ _).1 f.comm)

/-- Recover the original endpoint isomorphisms and carrier square from any native comparison. -/
def ofCommaIso (f : M.toComma ≅ N.toComma) : Comparison M N where
  sourceIso := Comma.leftIso f
  targetIso := Comma.rightIso f
  comm := (comm_iff _ _).2 f.hom.w

@[simp] theorem ofCommaIso_toCommaIso (f : Comparison M N) : ofCommaIso f.toCommaIso = f := by
  apply ext <;> apply Iso.ext <;> rfl

@[simp] theorem toCommaIso_ofCommaIso (f : M.toComma ≅ N.toComma) : (ofCommaIso f).toCommaIso = f := by
  apply Iso.ext
  apply Comma.hom_ext <;> rfl

/-- The primitive equations recover precisely all native comparison isomorphisms. -/
def commaIsoEquiv (M N : PrimitiveSheafChange X i) : Comparison M N ≃ (M.toComma ≅ N.toComma) where
  toFun := toCommaIso
  invFun := ofCommaIso
  left_inv := ofCommaIso_toCommaIso
  right_inv := toCommaIso_ofCommaIso

def refl (M : PrimitiveSheafChange X i) : Comparison M M := ofCommaIso (Iso.refl _)

def trans (f : Comparison M N) (g : Comparison N L) : Comparison M L :=
  ofCommaIso (f.toCommaIso ≪≫ g.toCommaIso)

def symm (f : Comparison M N) : Comparison N M := ofCommaIso f.toCommaIso.symm

end Comparison

/-- Morphisms are the raw endpoint isomorphisms with the original carrier square. -/
instance : Groupoid (PrimitiveSheafChange X i) where
  Hom := Comparison
  id := Comparison.refl
  comp := Comparison.trans
  id_comp f := by
    apply Comparison.ext <;> apply Iso.ext <;> exact Category.id_comp _
  comp_id f := by
    apply Comparison.ext <;> apply Iso.ext <;> exact Category.comp_id _
  assoc f g h := by
    apply Comparison.ext <;> apply Iso.ext <;> exact Category.assoc _ _ _
  inv := Comparison.symm
  inv_comp f := by
    apply Comparison.ext <;> apply Iso.ext
    · exact f.sourceIso.inv_hom_id
    · exact f.targetIso.inv_hom_id
  comp_inv f := by
    apply Comparison.ext <;> apply Iso.ext
    · exact f.sourceIso.hom_inv_id
    · exact f.targetIso.hom_inv_id

/-- Simultaneously read the independent original left and right models and comparisons. -/
def endpoints (X : Scheme.{u}) (i : Interpretation S T) :
    PrimitiveSheafChange X i ⥤ Core (LocallyFreePolynomialModels X S) × Core (LocallyFreePolynomialModels X T) where
  obj M := (⟨M.source⟩, ⟨M.target⟩)
  map f := (⟨f.sourceIso⟩, ⟨f.targetIso⟩)
  map_id M := by
    apply Prod.ext <;> apply Core.hom_ext <;> rfl
  map_comp f g := by
    apply Prod.ext <;> apply Core.hom_ext <;> rfl

end PrimitiveSheafChange

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
