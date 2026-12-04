import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Core

/-! # Raw comparisons of primitive model changes

Construction 7.5 at a fixed actual interpretation. Objects retain independent
Part I models and the primitive carrier functions. Comparisons consist of
endpoint model isomorphisms and the pointwise square. The equivalence below
recovers every isomorphism in the actual comma category, without assuming an
equivalence or a commutative-square certificate in the raw object data.
-/

universe u

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}}

/-- A primitive change with both independently chosen endpoint models. -/
structure PrimitiveChange (u : Interpretation S T) where
  source : Model S
  target : Model T
  comparison : PrimitiveModelMap u source target

/-- The actual comma object presented by the primitive carrier equations. -/
noncomputable def PrimitiveChange.toComma {u : Interpretation S T}
    (X : PrimitiveChange u) : Comma (𝟭 (Model S)) u.pullback :=
  ⟨X.source, X.target, X.comparison.toModelHom⟩

/-- A raw comparison uses actual endpoint isomorphisms and the carrier square.
It imposes no invertibility on the primitive change itself. -/
structure PrimitiveComparison {u : Interpretation S T} (X Y : PrimitiveChange u) where
  sourceIso : X.source ≅ Y.source
  targetIso : X.target ≅ Y.target
  comm (s : S.signature.SortType) (x : X.source.obj.carrier s) :
    Y.comparison.onSort s (sourceIso.hom.hom.onSort s x) =
      targetIso.hom.hom.onSort (u.onSort s) (X.comparison.onSort s x)

namespace PrimitiveComparison

variable {u : Interpretation S T} {X Y : PrimitiveChange u}

/-- Endpoint isomorphisms determine a raw comparison when its square holds. -/
@[ext] theorem ext {f g : PrimitiveComparison X Y}
    (hs : f.sourceIso = g.sourceIso) (ht : f.targetIso = g.targetIso) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  rfl

/-- The pointwise equation is exactly the square in the actual model category. -/
theorem comm_iff (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    (∀ s x, Y.comparison.onSort s (a.hom.hom.onSort s x) =
      b.hom.hom.onSort (u.onSort s) (X.comparison.onSort s x)) ↔
    a.hom ≫ Y.comparison.toModelHom =
      X.comparison.toModelHom ≫ u.pullback.map b.hom := by
  constructor
  · intro h
    apply Model.hom_ext
    intro s x
    simpa only [Model.comp_apply, PrimitiveModelMap.toModelHom_apply,
      Interpretation.pullback_map_apply] using h s x
  · intro h s x
    have point := congrArg (fun f => f.hom.onSort s x) h
    simpa only [Model.comp_apply, PrimitiveModelMap.toModelHom_apply,
      Interpretation.pullback_map_apply] using point

/-- Construct the entire actual comma isomorphism from the raw comparison. -/
noncomputable def toCommaIso (f : PrimitiveComparison X Y) : X.toComma ≅ Y.toComma :=
  Comma.isoMk f.sourceIso f.targetIso ((comm_iff _ _).1 f.comm)

/-- Recover the raw comparison from any actual comma isomorphism. -/
noncomputable def ofCommaIso (f : X.toComma ≅ Y.toComma) : PrimitiveComparison X Y where
  sourceIso := Comma.leftIso f
  targetIso := Comma.rightIso f
  comm := (comm_iff _ _).2 f.hom.w

/-- Both raw endpoint isomorphisms are preserved exactly. -/
@[simp] theorem ofCommaIso_toCommaIso (f : PrimitiveComparison X Y) :
    ofCommaIso f.toCommaIso = f := by
  apply ext <;> apply Iso.ext <;> rfl

/-- Every actual comparison, including its complete square, is recovered. -/
@[simp] theorem toCommaIso_ofCommaIso (f : X.toComma ≅ Y.toComma) :
    (ofCommaIso f).toCommaIso = f := by
  apply Iso.ext
  apply Comma.hom_ext <;> rfl

/-- Raw pointwise comparisons present all actual comma isomorphisms. -/
noncomputable def commaIsoEquiv : PrimitiveComparison X Y ≃ (X.toComma ≅ Y.toComma) where
  toFun := toCommaIso
  invFun := ofCommaIso
  left_inv := ofCommaIso_toCommaIso
  right_inv := toCommaIso_ofCommaIso

end PrimitiveComparison

end SHIGURE.SemanticChanges
