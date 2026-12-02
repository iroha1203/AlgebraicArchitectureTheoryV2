import Formal.SHIGURE.Part3.SemanticChanges.CopyingOriginalAlgebra
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheorySemantics

/-!
# Original copying evaluations on locally split models

Constructor induction identifies the open term calculation with the subsheaf
of its written graph. A locally split model supplies the unique glued output
on each section of the definedness locus. The observation is therefore
available on each original context of the mode.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms

open OriginalProgram ProgramTerm

variable {sig : Signature.{u}} {S : Scheme.{u}} (A : SheafStructure sig (Scheme.zariskiTopology.over S))
variable {Γ : List sig.SortType}

/-- Interpreting the entire ordered conjunction uses each original operand predicate. -/
private theorem interpret_allArgs (Λ : List sig.SortType) (P : ∀ {a}, Var Λ a → Formula sig Γ) :
    A.interpretFormula (Formula.conjoin Λ P) = allArgs A Λ (fun i => A.interpretFormula (P i)) := by
  induction Λ with
  | nil => rfl
  | cons a Λ ih =>
    exact congrArg (SheafPredicate.conj (A.interpretFormula (P .here))) (ih (fun i => P (.there i)))

/-- Each bound variable of the original argument block uses an actual sheaf image. -/
private theorem interpret_existsBlock (Λ : List sig.SortType) (p : Formula sig (Λ ++ Γ)) :
    A.interpretFormula (Formula.existsMany Λ p) = existsBlock A Λ (A.interpretFormula p) := by
  induction Λ with
  | nil => rfl
  | cons a Λ ih => exact ih (.ex p)

/-- On every extension of the source context the original term computation produces
precisely the Part II sheaf interpretation of the Part I value graph. -/
theorem fold_graphAt {s} (t : Term sig Γ s) : ∀ {Δ} (ρ : Renaming Γ Δ) (out : Var Δ s),
    ((algebra A).foldTerm t) (@ρ) out = A.interpretFormula (t.graphAt (@ρ) out) := by
  induction t with
  | var i => intros; rfl
  | app op args ih =>
    intro Δ ρ out
    rw [Term.graphAt_app, interpret_existsBlock]
    change existsBlock A _ ((allArgs A _ _).conj _) =
      existsBlock A _ ((A.interpretFormula (Formula.conjoin _ _)).conj (A.interpretAtom (.graph _ _ _)))
    rw [interpret_allArgs]
    apply congrArg (existsBlock A _)
    apply congrArg₂ SheafPredicate.conj
    · apply congrArg (allArgs A _)
      funext a i
      exact ih i _ _
    · exact test_named_graph A op _ _
  | letBind init body hi hb =>
    intro Δ ρ out
    change SheafPredicate.existsAlong _ (SheafPredicate.conj _ _) =
      SheafPredicate.existsAlong _ (SheafPredicate.conj _ _)
    apply congrArg (SheafPredicate.existsAlong _)
    exact congrArg₂ SheafPredicate.conj (hi _ _) (hb _ _)

/-- Atomic interpretation tests the actually named mono or span of the model. -/
private theorem fold_atom (a : Atomic sig Γ) : (algebra A).foldAtom a = A.interpretAtom a := by
  cases a with
  | eq i j => rfl
  | rel j ρ => exact test_named_relation A j (@ρ)
  | domain j ρ => exact test_named_domain A j (@ρ)
  | graph op ρ out => exact test_named_graph A op (@ρ) out

/-- The entire original positive formula is evaluated in the local sheaf logic. -/
theorem fold_formula (p : Formula sig Γ) :
    (algebra A).foldFormula p = A.interpretFormula p := by
  induction p with
  | atom a => exact fold_atom A a
  | truth => rfl
  | falsehood => rfl
  | conj _ _ hp hq => exact congrArg₂ SheafPredicate.conj hp hq
  | disj _ _ hp hq => exact congrArg₂ SheafPredicate.disj hp hq
  | ex _ hp => exact congrArg (SheafPredicate.existsAlong _) hp

/-- Every structure-preserving sheaf morphism carries the folded predicate forward
on arbitrary generalized inputs. -/
theorem map_formula {D : SheafStructure sig (Scheme.zariskiTopology.over S)}
    (h : SheafStructure.Hom A D) (p : Formula sig Γ) {Z : Copying.ZariskiSheaf S}
    (x : Z ⟶ sheafTuple A.carrier Γ) (hx : sectionSieve ((algebra A).foldFormula p) x) :
    sectionSieve ((algebra D).foldFormula p) (x ≫ sheafTupleMap h.onSort Γ) := by
  rw [fold_formula] at hx ⊢
  exact fun U z => h.preservesFormula p U _ (hx U z)

variable {T : Theory.{u}} (B : CopyingTheory.Models T S)
variable {Δ : List T.signature.SortType} {s : T.signature.SortType}

/-- The locally split interpretation makes the folded value graph functional
on every section test, including when its internal witnesses exist locally. -/
theorem graph_functional (t : Term T.signature Δ s) : Functional B.obj (B.obj.interpretFormula t.graph) :=
  fun U a _ _ hy hz => CopyingTheory.term_graph_unique B t U a hy hz

/-- Every preserving map of admitted models carries the value of an original term
to the value on the transported input, at each sheaf stage. -/
theorem map_term {D : CopyingTheory.Models T S} (h : B ⟶ D) (t : Term T.signature Δ s)
    {Z : Copying.ZariskiSheaf S} (x : Z ⟶ sheafTuple B.obj.carrier Δ) (y : Z ⟶ B.obj.carrier s)
    (v : (graphStages B.obj (B.obj.interpretFormula t.graph) (graph_functional B t) (𝟙 _)).holds x y) :
    (graphStages D.obj (D.obj.interpretFormula t.graph) (graph_functional D t) (𝟙 _)).holds
      (x ≫ sheafTupleMap h.hom.onSort Δ) (y ≫ h.hom.onSort s) := by
  intro U z
  have hm := h.hom.preservesFormula t.graph U _ (v U z)
  change (Assignment.cons (X := fun a => (B.obj.carrier a).val.obj U) (y.val.app U z) (x.val.app U z)).map
      (fun a => (h.hom.onSort a).val.app U) ∈ _ at hm
  rw [Assignment.map_cons] at hm
  exact hm

/-- Graph membership restricts along a morphism of section tests and keeps its output. -/
private theorem restrict_sectionGraph {U V : (Over S)ᵒᵖ} (k : U ⟶ V)
    (P : Pred B.obj (s :: Δ)) {a : (sheafTuple B.obj.carrier Δ).val.obj U}
    {y : (B.obj.carrier s).val.obj U} (h : SectionGraph B.obj P U a y) :
    SectionGraph B.obj P V ((sheafTuple B.obj.carrier Δ).val.map k a) ((B.obj.carrier s).val.map k y) := by
  have hr := P.carrier.map k h
  have hc : (sheafTuple B.obj.carrier (s :: Δ)).val.map k
      (Assignment.cons (X := fun j => (B.obj.carrier j).val.obj U) y a) =
      Assignment.cons (X := fun j => (B.obj.carrier j).val.obj V) ((B.obj.carrier s).val.map k y)
        ((sheafTuple B.obj.carrier Δ).val.map k a) := by
    apply Assignment.ext
    intro j i
    cases i <;> rfl
  change (sheafTuple B.obj.carrier (s :: Δ)).val.map k
    (Assignment.cons (X := fun j => (B.obj.carrier j).val.obj U) y a) ∈ P.carrier.obj V at hr
  rw [hc] at hr
  exact hr

/-- The locally interpreted definedness predicate is the domain at every generalized
input. Unique glued values on section tests assemble into a single sheaf morphism. -/
theorem stages_domain_iff {X Z : Copying.ZariskiSheaf S} (c : X ⟶ sheafTuple B.obj.carrier Δ)
    (t : Term T.signature Δ s) (x : Z ⟶ X) :
    (graphStages B.obj (B.obj.interpretFormula t.graph) (graph_functional B t) c).domain x ↔
      (sectionSieve (B.obj.interpretFormula t.defined)).pullback c x := by
  constructor
  · rintro ⟨y, hy⟩ U z
    rw [t.defined_eq_ex_graph]
    apply (Subfunctor.le_sheafify (Scheme.zariskiTopology.over S) _) U
    exact ⟨⟨Assignment.cons (y.val.app U z) ((x ≫ c).val.app U z), hy U z⟩, rfl⟩
  · intro hx
    let h (U : (Over S)ᵒᵖ) (z : Z.val.obj U) :=
      CopyingTheory.term_graph_exists_unique B t U ((x ≫ c).val.app U z) (hx U z)
    let y (U : (Over S)ᵒᵖ) (z : Z.val.obj U) := (h U z).exists.choose
    have hy (U : (Over S)ᵒᵖ) (z : Z.val.obj U) :
        SectionGraph B.obj (B.obj.interpretFormula t.graph) U ((x ≫ c).val.app U z) (y U z) :=
      (h U z).exists.choose_spec
    refine ⟨⟨{ app := fun U => ↾fun z => y U z, naturality := ?_ }⟩, fun U z => hy U z⟩
    intro U V k
    ext z
    apply CopyingTheory.term_graph_unique B t V ((x ≫ c).val.app V (Z.val.map k z)) (hy _ _)
    rw [FunctorToTypes.naturality _ _ (x ≫ c).val k z]
    exact restrict_sectionGraph B k _ (hy U z)

/-- The all-stage readout of the original term uses its actual locally interpreted graph. -/
theorem read_term {X : Copying.ZariskiSheaf S} {word epi}
    (c : (algebra B.obj).Context Δ X word epi) (t : Term T.signature Δ s) :
    (algebra B.obj).readTerm c t =
      some (graphStages B.obj (B.obj.interpretFormula t.graph) (graph_functional B t) c.val) := by
  classical
  have hP : ((algebra B.obj).foldTerm t) (fun i => .there i) .here = B.obj.interpretFormula t.graph :=
    fold_graphAt B.obj t (Δ := s :: Δ) (fun i => .there i) .here
  let readGraph (P : Pred B.obj (s :: Δ)) : Option (StageValue X (B.obj.carrier s)) :=
    if hf : Functional B.obj P then some (graphStages B.obj P hf c.val) else none
  change readGraph (((algebra B.obj).foldTerm t) (fun i => .there i) .here) = _
  exact (congrArg readGraph hP).trans (dif_pos (graph_functional B t))

/-- The generalized inputs of a formula give the sieve of its actual original satisfaction subsheaf. -/
theorem read_formula {X : Copying.ZariskiSheaf S} {word epi}
    (c : (algebra B.obj).Context Δ X word epi) (p : Formula T.signature Δ) :
    (algebra B.obj).readFormula c p = some ((sectionSieve (B.obj.interpretFormula p)).pullback c.val) := by
  change some ((sectionSieve ((algebra B.obj).foldFormula p)).pullback c.val) = _
  rw [fold_formula]

end SHIGURE.SemanticChanges.CopyingPrograms
