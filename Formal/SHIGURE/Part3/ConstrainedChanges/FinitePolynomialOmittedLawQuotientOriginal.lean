import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointSupportedComparisons
import Formal.SHIGURE.Part1.NameOnlyBasicExamples
import Mathlib.CategoryTheory.SingleObj

/-! # Original quotient of a constant swap in a one-sort polynomial theory -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

/-- Reuse the one sort and two nullary constants with independent Bool values. -/
abbrev signature := NameOnlyBasicExamples.ambientSignature

/-- The omitted Law says that any two elements of the single sort coincide. -/
def equation : ActualPolynomialEquation signature where
  context := [(), ()]
  result := ()
  left := Term.var .here
  right := Term.var (.there .here)

/-- Only the collapse Law is imposed in the original theory. -/
abbrev original := equationTheory (fun _ : Unit => equation)

/-- The same nullary constant in any ambient variable context. -/
def constant (b : Bool) {Γ : List signature.SortType} : Term signature Γ () :=
  .app (.total b) (fun {_} i => nomatch i)

/-- The primitive graph of that nullary constant at a named output. -/
def constantGraph (b : Bool) {Γ : List signature.SortType} (x : Var Γ ()) :
    Formula signature Γ :=
  .atom (.graph (.total b) (Var.inLeft Γ) x)

/-- A nullary term graph only adds the empty conjunction to the primitive graph. -/
theorem constant_graphAt (b : Bool) {Γ Δ : List signature.SortType}
    (ρ : Renaming Γ Δ) (x : Var Δ ()) :
    (constant b).graphAt ρ x = Formula.truth.conj (constantGraph b x) := rfl

/-- There are no argument positions at which two nullary renamings can differ. -/
private theorem emptyInputs {Γ : List signature.SortType}
    (left right : Renaming ([] : List signature.SortType) Γ) : @left = @right := by
  funext s i
  exact nomatch i

/-- Renaming lemma for the quotient example of Construction 7.5. Empty input arity makes the output
variable the only argument affected by context renaming. -/
theorem constantGraph_rename (b : Bool) {Γ Δ : List signature.SortType}
    (ρ : Renaming Γ Δ) (x : Var Γ ()) :
    (constantGraph b x).rename ρ = constantGraph b (ρ x) := by
  rw [constantGraph, Formula.rename_atom, Atomic.rename_graph, constantGraph]
  exact congrArg (fun inputs : Renaming [] Δ =>
    Formula.atom (.graph (Operation.total (sig := signature) b) (fun {_} i => inputs i) (ρ x))) (emptyInputs _ _)

/-- The structural totality leaf uses the same graph as the nullary term. -/
theorem totality_conclusion (b : Bool) :
    (GraphAxiom.totality (sig := signature) b).toLaw.conclusion =
      (constantGraph b (.here : Var [()] ())).ex := by
  change (Formula.atom (.graph (Operation.total (sig := signature) b) _ (.here : Var [()] ()))).ex = _
  exact congrArg (fun inputs : Renaming [] [()] =>
    (Formula.atom (.graph (Operation.total (sig := signature) b) (fun {_} i => inputs i)
      (.here : Var [()] ()))).ex) (emptyInputs _ _)

/-- The law-free primitive totality tree is generated in the empty-Law theory. -/
def constantEmptyTotal (b : Bool) :
    Derivation signature.emptyTheory .truth (constant (Γ := []) b).defined := by
  have existsGraph :
      Derivation signature.emptyTheory .truth (constantGraph b (.here : Var [()] ())).ex := by
    rw [← totality_conclusion]
    exact Derivation.graph (T := signature.emptyTheory) (.totality b)
  exact .cut existsGraph (Derivation.existsMono (Derivation.andIntro (.truth _) (.refl _)))

/-- The original theory keeps the exact law-free proof nodes of a derivation
from its primitive-only signature. -/
def emptyToOriginal {Γ : List signature.SortType} {p q : Formula signature Γ}
    (d : Derivation signature.emptyTheory p q) : Derivation original p q :=
  reindexDerivationCore signature.emptyTheory.law original.law (fun l => nomatch l)
    (fun l => nomatch l) d

/-- Each original nullary replacement uses the reindexed law-free totality tree. -/
def constantTotal (b : Bool) : Derivation original .truth (constant (Γ := []) b).defined :=
  emptyToOriginal (constantEmptyTotal b)

/-- Translate the two nullary names according to the actual cyclic index arrow. -/
def permuteConstant (f : Multiplicative (ZMod 2)) (b : Bool) : Bool :=
  if Multiplicative.toAdd f = 0 then b else !b

/-- The original index action of the unit on constant names is the identity. -/
theorem permuteConstant_one (b : Bool) : permuteConstant (1 : Multiplicative (ZMod 2)) b = b :=
  if_pos rfl

/-- The multiplication table of the actual cyclic index permutes the two original names. -/
theorem permuteConstant_mul :
    ∀ (f g : Multiplicative (ZMod 2)) (b : Bool),
      permuteConstant (g * f) b = permuteConstant g (permuteConstant f b) := by
  decide

/-- No argument binder is inserted by a nullary replacement. -/
def permuteTranslation (f : Multiplicative (ZMod 2)) : Translation signature signature id where
  operation op := by
    cases op with
    | total b => exact constant (permuteConstant f b)
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
  relation r := nomatch r
  partialDomain p := nomatch p

/-- The interpretation swaps just the written names. Its sole required
Law uses variables only, so its translation is the original Law. -/
def representative (f : Multiplicative (ZMod 2)) : Interpretation original original where
  onSort := id
  translation := permuteTranslation f
  total b := constantTotal (permuteConstant f b)
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves l := Derivation.required l

/-- The original required equation yields literal equality of any two
output variables, by eliminating the value shared by the two variables. -/
def collapseVariables {Γ : List signature.SortType} (x y : Var Γ ()) :
    Derivation original .truth (.atom (.eq x y)) := by
  let empty : Renaming ([] : List signature.SortType) Γ := fun {_} i => nomatch i
  let ρ : Renaming [(), ()] Γ := Renaming.cons x (Renaming.cons y empty)
  have clause := (Derivation.required (T := original) ()).rename ρ
  change Derivation original .truth
    ((Formula.atom (.eq (.there x) .here)).conj
      (.atom (.eq (.there y) .here))).ex at clause
  refine .cut clause (Derivation.existsElimPlain ?_)
  change Derivation original ((Formula.atom (.eq (.there x) .here)).conj
    (.atom (.eq (.there y) .here))) (.atom (.eq (.there x) (.there y)))
  exact .cut
    (.andIntro (.andLeft _ _) (.cut (.andRight _ _) (Derivation.eqSymm (T := original) (.there y) .here)))
    (Derivation.eqTrans (T := original) (.there x) .here (.there y))

/-- Totality and the collapse equation put each original constant at every output. -/
def constantGraphOfCollapse (b : Bool) {Γ : List signature.SortType}
    (x : Var Γ ()) : Derivation original .truth (constantGraph b x) := by
  let ρ : Renaming ([] : List signature.SortType) Γ := fun i => nomatch i
  have total := (Derivation.graph (T := original) (.totality b)).rename ρ
  rw [totality_conclusion, Formula.rename_ex, constantGraph_rename, Renaming.lift_here] at total
  refine .cut total (Derivation.existsElimPlain ?_)
  let output : Formula signature (() :: () :: Γ) :=
    constantGraph b (.here : Var (() :: () :: Γ) ())
  have substOutput :=
    Derivation.eqSubst (T := original) output (.here : Var (() :: Γ) ()) (.there x)
  simp only [output, constantGraph_rename, Renaming.openHead_here] at substOutput
  rw [constantGraph_rename]
  exact .cut (.andIntro (.cut (.truth _) (collapseVariables .here (.there x))) (.refl _))
    substOutput

/-- All original nullary term graphs are inhabited at every original output. -/
def constantTermGraphOfCollapse (b : Bool) :
    Derivation original .truth (constant (Γ := []) b).graph :=
  .andIntro (.refl _) (constantGraphOfCollapse b .here)

/-- Every index representative, including the swap, is the identity
arrow of the original quotient theory. This equality actually uses the
Law that the selected context will drop. -/
theorem representative_class (f : Multiplicative (ZMod 2)) :
    Theory.ofInterpretation (representative f) = 𝟙 original := by
  apply (Theory.ofInterpretation_eq_iff _ (Interpretation.identity original)).2
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro op
    cases op with
    | total b =>
      have same :
          ((Translation.identity signature).operation (.total b)).graph =
            (constant (Γ := []) b).graph := by
        apply congrArg Term.graph
        change Term.app (.total b) (fun i => Term.var (i.mapSorts id)) = Term.app (.total b) _
        congr 1
        funext s i
        exact nomatch i
      change Derivation.Equivalent original (constant (Γ := []) (permuteConstant f b)).graph
        ((Translation.identity signature).operation (.total b)).graph
      rw [same]
      exact ⟨⟨.cut (.truth _) (constantTermGraphOfCollapse b)⟩,
        ⟨.cut (.truth _) (constantTermGraphOfCollapse (permuteConstant f b))⟩⟩
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
  · intro r
    exact nomatch r
  · intro p
    exact nomatch p

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient
