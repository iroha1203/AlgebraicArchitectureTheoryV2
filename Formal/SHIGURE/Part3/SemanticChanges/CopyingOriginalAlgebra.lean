import Formal.SHIGURE.Part3.SemanticChanges.CopyingOriginalPredicates

/-!
# The original program algebra of the copying mode

An open term graph may be read at any renaming of its free variables and
output position. Its intermediate values are bound using the image logic
of the sheaf of assignments. Observing a closed graph checks functionality
on all section tests and then reads families at arbitrary sheaf stages.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms

open ProgramTerm OriginalProgram

variable {sig : Signature.{u}} {S : Scheme.{u}}
variable (A : SheafStructure sig (Scheme.zariskiTopology.over S))

/-- The sheaf predicate on assignments in the specified context. -/
abbrev Pred (Γ : List sig.SortType) := SheafPredicate (sheafTuple A.carrier Γ)

/-- A term graph with its original positions and one designated output position. -/
abbrev Value (Γ : List sig.SortType) (s : sig.SortType) :=
  ∀ {Δ : List sig.SortType}, Renaming Γ Δ → Var Δ s → Pred A Δ

/-- Bind the leading block of argument values using actual subsheaf images. -/
def existsBlock {Γ : List sig.SortType} : (Λ : List sig.SortType) → Pred A (Λ ++ Γ) → Pred A Γ
  | [], p => p
  | _ :: Λ, p => existsBlock Λ (SheafPredicate.existsAlong (sheafTupleRename A.carrier (fun i => .there i)) p)

/-- Conjoin the original ordered family of argument graphs. -/
def allArgs {Γ : List sig.SortType} : (Λ : List sig.SortType) →
    (∀ {s}, Var Λ s → Pred A Γ) → Pred A Γ
  | [], _ => SheafPredicate.truth
  | _ :: Λ, fs => (fs .here).conj (allArgs Λ (fun i => fs (.there i)))

/-- In an application all original children and the actual head span use one shared
assignment of the intermediate values, in order. -/
def applyHead {Γ} (op : Operation sig) (args : Assignment (Value A Γ) op.arity.inputs)
    (head : AmbientPartial (sheafTuple A.carrier op.arity.inputs) (A.carrier op.arity.output)) :
    Value A Γ op.arity.output := fun {Δ} ρ out =>
  existsBlock A op.arity.inputs ((allArgs A op.arity.inputs (fun i =>
    (args i) (fun v => (ρ v).shift op.arity.inputs) (i.inLeft Δ))).conj
    (testGraph (sheafTupleRename A.carrier (fun j => j.inLeft Δ))
      (sheafTupleProj A.carrier (out.shift op.arity.inputs)) head))

/-- Strict binding uses one locally witnessed initializer for both conjuncts. -/
def bindValue {Γ a s} (init : Value A Γ a) (body : Value A (a :: Γ) s) : Value A Γ s :=
  fun {_} ρ out =>
    SheafPredicate.existsAlong (sheafTupleRename A.carrier (fun j => .there j))
      ((init (fun i => .there (ρ i)) .here).conj (body (Renaming.lift (@ρ)) (.there out)))

/-- Place a candidate result beside the argument sections before testing its actual graph. -/
def SectionGraph {Γ s} (P : Pred A (s :: Γ)) (U : (Over S)ᵒᵖ)
    (a : (sheafTuple A.carrier Γ).val.obj U) (y : (A.carrier s).val.obj U) : Prop :=
  Assignment.cons (X := fun j => (A.carrier j).val.obj U) y a ∈ P.carrier.obj U

/-- A section graph has at most one value for each original input. -/
def Functional {Γ s} (P : Pred A (s :: Γ)) : Prop :=
  ∀ U a y z, SectionGraph A P U a y → SectionGraph A P U a z → y = z

/-- A functional subsheaf graph evaluates at every generalized input family. -/
def graphStages {Γ s} (P : Pred A (s :: Γ)) (hf : Functional A P)
    {X : Copying.ZariskiSheaf S} (coord : X ⟶ sheafTuple A.carrier Γ) :
    StageValue X (A.carrier s) where
  holds x y := ∀ U z, SectionGraph A P U ((x ≫ coord).val.app U z) (y.val.app U z)
  restrict h k U z := h U (k.val.app U z)
  functional {Z} {x y y'} h h' := by
    apply Sheaf.Hom.ext
    ext U z
    exact hf U _ _ _ (h U z) (h' U z)

/-- The interpretation reads a value only when its graph is functional. The
comparison with the original syntax supplies this check for every written term. -/
def observe {Γ s} {X : Copying.ZariskiSheaf S} (coord : X ⟶ sheafTuple A.carrier Γ)
    (v : Value A Γ s) : Option (StageValue X (A.carrier s)) := by
  classical
  let P := v (fun i => .there i) .here
  exact if hf : Functional A P then some (graphStages A P hf coord) else none

/-- Assemble the original sheaf semantics on the rule's actual ordered presentations. -/
def algebra : Algebra (Copying.copyingStructureRule sig S) A where
  Val := Value A
  Pred := Pred A
  HeadContext Γ Δ := Assignment (Value A Γ) Δ
  PositionContext Γ Δ := Assignment (Var Γ) Δ
  var i := fun {_} ρ out => SheafPredicate.equal (sheafTupleProj A.carrier (ρ i)) (sheafTupleProj A.carrier out)
  args vals := vals
  cut := applyHead A
  strictBind := bindValue A
  positions ρ := ⟨@ρ⟩
  equality i j := SheafPredicate.equal (sheafTupleProj A.carrier i) (sheafTupleProj A.carrier j)
  testMono _ ρ m := CopyingPrograms.testMono (sheafTupleRename A.carrier (fun j => ρ j)) m
  testGraph _ ρ out h := CopyingPrograms.testGraph (sheafTupleRename A.carrier (fun j => ρ j))
    (sheafTupleProj A.carrier out) h
  truth _ := SheafPredicate.truth
  falsehood _ := SheafPredicate.falsehood
  conjunction := SheafPredicate.conj
  disjunction := SheafPredicate.disj
  existsVar _ p := SheafPredicate.existsAlong (sheafTupleRename A.carrier (fun j => .there j)) p
  Context Γ X word _ := {c : X ⟶ sheafTuple A.carrier Γ //
    word ≫ c = orderedInputPresentation (Copying.copyingStructureRule sig S) Γ A.carrier}
  target _Γ := ⟨𝟙 _, Category.comp_id _⟩
  observeVal c v := observe A c.val v
  observePred c p := some ((sectionSieve p).pullback c.val)

end SHIGURE.SemanticChanges.CopyingPrograms
