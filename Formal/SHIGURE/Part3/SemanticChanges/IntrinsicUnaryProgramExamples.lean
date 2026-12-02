import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicIdentityPrograms
import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Two successive partial primitives on an ordered unary input

The original term applies a second partial primitive to the value of the
first. Each intermediate value must belong to the actual next guard. When
the two legs have a pullback, it presents precisely this computation.
-/

open CategoryTheory CategoryTheory.Limits

universe v w t h d

namespace SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic.UnaryPrograms

open ProgramTerm WrittenStage

/-- A single sort with two independent unary partial declarations. -/
def signature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Bool
  Quantity := Empty
  totalArity n := nomatch n
  relInputs n := nomatch n
  partialArity _ := ⟨[()], ()⟩
  quantityArity n := nomatch n

/-- The actual argument of the outer application is the first primitive on its named input. -/
private def innerArgument : Assignment (Term signature [()]) [()] :=
  .cons (Term.primitive (.partialOp false)) .empty

/-- The original application of the second partial declaration to the first. -/
def nested : Term signature [()] () :=
  .app (.partialOp true) (fun i => innerArgument i)

variable {C : Cat.{v,w}} {O : Type t}
variable (r : StructureRule.{0,v,w,t,h,d} signature C O) (B : O)

/-- Ordered unary reading uses neither tuple probes nor structural copying. -/
abbrev mode := Mode.ordered (ordered.{0,v,w,t,h,d,0,0} r B)

/-- The first partial value is retyped at the second primitive's actual unary input. -/
def first : AmbientPartial (Intrinsic.Input r B [()]) (Intrinsic.Input r B [()]) :=
  ⟨r.domain B false, r.partialValue B false ≫ (r.unaryIso ()).inv.app (r.carrier B)⟩

/-- The second declaration uses its own displayed domain and value. -/
def second : AmbientPartial (Intrinsic.Input r B [()]) (SortObject r B ()) :=
  ⟨r.domain B true, r.partialValue B true⟩

/-- The two primitive steps with the specified unary input coordinate between them. -/
def stages :=
  ((primitive r B (.partialOp false)).comp
    (StageValue.ofTotal ((r.unaryIso ()).inv.app (r.carrier B)))).comp (primitive r B (.partialOp true))

/-- Direct evaluation of the nested original syntax succeeds on the ordered mode. -/
theorem fold_nested : foldTerm (mode r B) nested (View.actual r B [()]) = some (stages r B) := by
  let M := mode r B
  let e := View.actual r B [()]
  have hc : collect (Operation.partialOp true : Operation signature).arity.inputs
      (fun i => placeTerm (innerArgument i) (fun j => some j)) = some innerArgument :=
    (collect_eq_some_iff _ innerArgument).mpr (fun i => placeTerm_id (innerArgument i))
  have hi : foldTerm M (Term.primitive (.partialOp false)) e = some (primitive r B (.partialOp false)) :=
    foldTerm_primitive M _
  unfold nested foldTerm
  rw [foldTermAt]
  rw [hc]
  change (((foldTerm M (Term.primitive (.partialOp false)) e).map
    (fun g => g.comp (StageValue.ofTotal ((r.unaryIso ()).inv.app (r.carrier B))))) <|> _).map _ = _
  rw [hi]
  rfl

/-- The intermediate input must pass each original domain with its computed value. -/
theorem stages_iff {Z : r.Ambient} (x : Z ⟶ Intrinsic.Input r B [()]) (y : Z ⟶ SortObject r B ()) :
    (stages r B).holds x y ↔ ∃ z, StageGraph (first r B).dom (first r B).val x z ∧
      StageGraph (second r B).dom (second r B).val z y := by
  constructor
  · rintro ⟨z, ⟨_, ⟨k, hk, rfl⟩, hz⟩, hy⟩
    exact ⟨z, ⟨k, hk, (Category.assoc _ _ _).symm.trans hz⟩, hy⟩
  · rintro ⟨z, ⟨k, hk, hv⟩, hy⟩
    exact ⟨z, ⟨k ≫ r.partialValue B false, ⟨k, hk, rfl⟩, (Category.assoc _ _ _).trans hv⟩, hy⟩

/-- The pullback of the participating legs displays the guarded meaning of the nested
original program on an arbitrary model of this signature. -/
theorem nested_guarded [HasPullback (first r B).val (second r B).dom.arrow] :
    Guarded (mode r B) nested ((first r B).comp (second r B)).dom ((first r B).comp (second r B)).val := by
  let p := (first r B).comp (second r B)
  have hg {Z : r.Ambient} (x : Z ⟶ Intrinsic.Input r B [()]) (y : Z ⟶ SortObject r B ()) :
      (stages r B).holds x y ↔ StageGraph p.dom p.val x y :=
    (stages_iff r B x y).trans (((first r B).stageGraph_comp_iff (second r B) x y).symm)
  refine ⟨stages r B, fold_nested r B, (hg _ _).mpr p.stageGraph_self, ?_⟩
  change ∀ ⦃Z : r.Ambient⦄ (x : Z ⟶ Intrinsic.Input r B [()]),
    (∃ y, (stages r B).holds x y) → ∃ k : Z ⟶ (p.dom : r.Ambient), k ≫ p.dom.arrow = x
  intro Z x hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨k, hk, _⟩ := (hg x y).mp hy
  exact ⟨k, hk⟩

end SHIGURE.SemanticChanges.CanonicalPrimitive.Intrinsic.UnaryPrograms
