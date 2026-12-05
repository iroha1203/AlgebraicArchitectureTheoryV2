import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCarriers

/-! # Original input tuples in the literal mixed carriers

Construction 7.5 retains input positions, including repeated sorts and empty
contexts. The original carrier equalities provide both directions of tuple
transport, without any injectivity or inhabitation requirement on the sort map.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

variable {S M : Type u} {X : S → Type u} {Y : M → Type u}

/-- Read every original input coordinate using its retained mixed position and carrier cast. -/
def readAssignment (sorts : S → M) (same : ∀ s, Y (sorts s) = X s)
    {Γ : List S} (xs : Assignment Y (Γ.map sorts)) : Assignment X Γ :=
  ⟨fun {s} v => cast (same s) (xs (v.mapSorts sorts))⟩

/-- Insert every original input coordinate into the mixed context, keeping its position. -/
def writeAssignment (sorts : S → M) (same : ∀ s, Y (sorts s) = X s)
    {Γ : List S} (xs : Assignment X Γ) : Assignment Y (Γ.map sorts) :=
  Assignment.mapSorts sorts ⟨fun {s} v => cast (same s).symm (xs v)⟩

/-- Every original coordinate survives input insertion and readback. -/
theorem readAssignment_writeAssignment (sorts : S → M) (same : ∀ s, Y (sorts s) = X s)
    {Γ : List S} (xs : Assignment X Γ) :
    readAssignment sorts same (writeAssignment sorts same xs) = xs := by
  apply Assignment.ext
  intro s v
  simp only [readAssignment, writeAssignment, Assignment.mapSorts_apply, cast_cast, cast_eq]

/-- Every mixed input tuple also survives whole readback and insertion. -/
theorem writeAssignment_readAssignment (sorts : S → M) (same : ∀ s, Y (sorts s) = X s)
    {Γ : List S} (xs : Assignment Y (Γ.map sorts)) :
    writeAssignment sorts same (readAssignment sorts same xs) = xs := by
  apply Assignment.ext_mapSorts sorts
  intro s v
  simp only [readAssignment, writeAssignment, Assignment.mapSorts_apply, cast_cast, cast_eq]

/-- The entire mixed input tuple space is the original input tuple space. -/
def assignmentEquiv (sorts : S → M) (same : ∀ s, Y (sorts s) = X s) (Γ : List S) :
    Assignment Y (Γ.map sorts) ≃ Assignment X Γ where
  toFun := readAssignment sorts same
  invFun := writeAssignment sorts same
  left_inv := writeAssignment_readAssignment sorts same
  right_inv := readAssignment_writeAssignment sorts same

/-- Readback acts at each original input position by exactly its carrier cast. -/
theorem readAssignment_apply (sorts : S → M) (same : ∀ s, Y (sorts s) = X s)
    {Γ : List S} (xs : Assignment Y (Γ.map sorts)) {s : S} (v : Var Γ s) :
    readAssignment sorts same xs v = cast (same s) (xs (v.mapSorts sorts)) := rfl

/-- Insertion retains each original coordinate after its inverse carrier cast. -/
theorem writeAssignment_apply (sorts : S → M) (same : ∀ s, Y (sorts s) = X s)
    {Γ : List S} (xs : Assignment X Γ) {s : S} (v : Var Γ s) :
    writeAssignment sorts same xs (v.mapSorts sorts) = cast (same s).symm (xs v) :=
  Assignment.mapSorts_apply _ _ _

end SHIGURE.SemanticChanges.LiteralMixed
