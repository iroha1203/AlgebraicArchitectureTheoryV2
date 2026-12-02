import Formal.SHIGURE.Part3.SemanticChanges.WrittenStageOperations
import Formal.SHIGURE.Part3.SemanticChanges.TypedTensorOperandForests

/-!
# Actual input views for written variable positions

A view in Construction 7.5 records the original word presentation of the chosen
input. Descent through this epi tests only an already computed arrow. The mode
fixes its variable-routing convention independently of the translated program.
-/

open CategoryTheory

universe u v w t h d hp dp

namespace SHIGURE.SemanticChanges.WrittenStage

open CanonicalPrimitive ActualPrimitivePredicate ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {B : O}
variable {Γ Δ : List S.SortType} {X Y : r.Ambient}

/-- Select an available construction satisfying an explicit mathematical property. -/
noncomputable def chooseWhere {A : Type*} (p : A → Prop) : Option A := by
  classical
  exact if h : ∃ a, p a then some (Classical.choose h) else none

/-- A uniquely specified available construction is returned by the selector. -/
theorem chooseWhere_eq_some {A : Type*} {p : A → Prop} (a : A) (h : p a)
    (unique : ∀ b, p b → b = a) : chooseWhere p = some a := by
  classical
  simp only [chooseWhere, dif_pos (show ∃ b, p b from ⟨a, h⟩)]
  exact congrArg some (unique _ (Classical.choose_spec _))

/-- The word presentation of a particular actual input on which an original term is read. -/
structure View (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) (Γ : List S.SortType) (X : r.Ambient) where
  /-- The mode's actual map from the ordered variable word. -/
  word : Intrinsic.Word r B Γ ⟶ X
  /-- Values on this input are determined by their composites with its word presentation. -/
  epi : Epi word

attribute [instance] View.epi

/-- The original target model input, with its designated presentation. -/
def View.actual (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) (Γ : List S.SortType) :
    View r B Γ (Input r B Γ) := ⟨orderedInputPresentation r Γ (r.carrier B), inferInstance⟩

/-- Descend a particular computed word arrow to this input when possible. -/
noncomputable def View.descend (e : View r B Γ X) (f : Intrinsic.Word r B Γ ⟶ Y) : Option (X ⟶ Y) :=
  chooseWhere (fun g => e.word ≫ g = f)

/-- An actual factorization suffices, including for unequal source and target inputs. -/
theorem View.descend_eq_some (e : View r B Γ X) (f : Intrinsic.Word r B Γ ⟶ Y) (g : X ⟶ Y)
    (h : e.word ≫ g = f) : e.descend f = some g :=
  chooseWhere_eq_some g h (fun _ h' => (cancel_epi e.word).mp (h'.trans h.symm))

/-- A fixed structural convention may also use a coherent coordinate chart solely for
its variable morphisms. Term domains and formula subobjects are read at all stages. -/
structure Mode (r : StructureRule.{u,v,w,t,h,d} S C O) (B : O) where
  /-- The structural operations licensed on the model. -/
  structural : Intrinsic.Structure.{u,v,w,t,h,d,hp,dp} r B
  /-- Optional original tuple chart for structural variable maps. -/
  coordinates : Option (Σ tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r, Intrinsic.Coherent structural tests)

/-- A structural-only mode reads operand blocks through the monoidal word. -/
def Mode.ordered (F : Intrinsic.Structure.{u,v,w,t,h,d,hp,dp} r B) : Mode r B := ⟨F, none⟩

/-- A coordinate mode assembles operands by their literal readouts into the target input. -/
def Mode.ofCoordinates {F : Intrinsic.Structure.{u,v,w,t,h,d,hp,dp} r B}
    {tests : StructureInputPoints.{u,v,w,t,hp,dp,h,d} r} (chart : Intrinsic.Coherent F tests) :
    Mode r B := ⟨F, some ⟨tests, chart⟩⟩

variable (M : Mode.{u,v,w,t,h,d,hp,dp} r B)

/-- Compute the effect of this particular list of original variable positions on the word. -/
noncomputable def wordRoute (ρ : Renaming Δ Γ) : Option (Intrinsic.Word r B Γ ⟶ Input r B Δ) :=
  match M.coordinates with
  | none => (Intrinsic.routeWord M.structural (@ρ)).map (· ≫ (View.actual r B Δ).word)
  | some ⟨tests, _⟩ => (chooseWhere (Reindexes tests B (@ρ))).map ((View.actual r B Γ).word ≫ ·)

/-- The actual input is read unchanged by its complete ordered variable tuple. -/
theorem wordRoute_identity (Γ : List S.SortType) : wordRoute M (fun i : Var Γ _ => i) =
    some (View.actual r B Γ).word := by
  unfold wordRoute
  cases hM : M.coordinates with
  | none => rw [Intrinsic.routeWord_identity]; simp
  | some c =>
    obtain ⟨tests, chart⟩ := c
    have hi : Reindexes tests B (fun i : Var Γ _ => i) (𝟙 (Input r B Γ)) := by
      intro P xs
      simp only [Category.comp_id]
      rfl
    change (chooseWhere (Reindexes tests B (fun i : Var Γ _ => i))).map ((View.actual r B Γ).word ≫ ·) = _
    rw [chooseWhere_eq_some _ hi (fun _ hg => reindexes_unique tests B _ hg hi)]
    simp

/-- Read the original variable word in the given view. -/
noncomputable def wire (e : View r B Γ X) (ρ : Renaming Δ Γ) : Option (X ⟶ Input r B Δ) :=
  (wordRoute M (@ρ)).bind e.descend

/-- Literal identity at a target input is forced by its word presentation. -/
theorem wire_identity (Γ : List S.SortType) :
    wire M (View.actual r B Γ) (fun i : Var Γ _ => i) = some (𝟙 (Input r B Γ)) := by
  unfold wire
  rw [wordRoute_identity]
  exact View.descend_eq_some _ _ _ (Category.comp_id _)

/-- A singleton structural wire reads a variable through the designated unary isomorphism. -/
noncomputable def readPosition (e : View r B Γ X) {s : S.SortType} (i : Var Γ s) : Option (X ⟶ Carrier r B s) :=
  (wire M e (@Intrinsic.singletonPosition _ _ _ i)).map (· ≫ (r.unaryIso s).hom.app (r.carrier B))

/-- Reading the sole variable of the original unary profile always yields the specified coordinate. -/
theorem readPosition_here (s : S.SortType) :
    readPosition M (View.actual r B [s]) (.here : Var [s] s) = some ((r.unaryIso s).hom.app (r.carrier B)) := by
  have h : (@Intrinsic.singletonPosition _ _ _ (.here : Var [s] s)) = (fun {a} (i : Var [s] a) => i) := by
    funext a i
    cases i with
    | here => rfl
    | there j => exact nomatch j
  unfold readPosition
  rw [h, wire_identity]
  simp

end SHIGURE.SemanticChanges.WrittenStage
