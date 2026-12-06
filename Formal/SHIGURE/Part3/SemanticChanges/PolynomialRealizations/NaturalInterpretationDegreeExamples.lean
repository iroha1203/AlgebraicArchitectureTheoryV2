import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermPolynomialSubstitution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialNaturalModelExamples
import Formal.SHIGURE.Part1.GraphDerivations
import Mathlib.RingTheory.Flat.TorsionFree

/-! # A genuine nonlinear interpretation with positive and negative degree tests

Proposition 7.9(4) permits general typed polynomial replacement terms. The
existing unary source operation is replaced by two applications of the actual
target quantity. Its totality is a syntactic derivation from the structural
quantity rules. The unchanged many-sort target model supplies every target Law.

## Implementation notes

The example uses the original Part I interpretation and its native pullback.
The coefficient is extracted from that independent natural family at the
generic input; no polynomial presentation is used to define the pulled model.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.NaturalInterpretationDegreeExamples

open CategoryTheory MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

/-- Read the unique input position at any chosen state variable; API for the graph trees below. -/
private def stateInput {Γ : List ActualModelExamples.signature.SortType}
    (x : Var Γ ActualModelExamples.SortName.state) :
    Renaming [ActualModelExamples.SortName.state] Γ
  | _, .here => x
  | _, .there i => nomatch i

/-- Unary renamings are determined by their only typed variable position. -/
private theorem stateInput_eta {Γ : List ActualModelExamples.signature.SortType}
    (ρ : Renaming [ActualModelExamples.SortName.state] Γ) :
    (fun {s} (i : Var [ActualModelExamples.SortName.state] s) => ρ i) =
      @stateInput Γ (ρ .here) := by
  funext s i
  cases i with
  | here => rfl
  | there i => nomatch i

/-- The existing unary source has no relation declarations. -/
instance sourceRelIsEmpty : IsEmpty ModelExamples.theory.signature.Rel := inferInstanceAs (IsEmpty Empty)

/-- The existing unary source has no partial declarations. -/
instance sourcePartialIsEmpty : IsEmpty ModelExamples.theory.signature.Partial := inferInstanceAs (IsEmpty Empty)

/-- The existing unary source has no quantity declarations. -/
instance sourceQuantityIsEmpty : IsEmpty ModelExamples.theory.signature.Quantity := inferInstanceAs (IsEmpty Empty)

/-- The same absent quantity vocabulary is visible at the source signature API. -/
instance sourceSignatureQuantityIsEmpty : IsEmpty ModelExamples.signature.Quantity := inferInstanceAs (IsEmpty Empty)

/-- The existing unary source has no additional required Laws. -/
instance sourceLawIsEmpty : IsEmpty ModelExamples.theory.LawName := inferInstanceAs (IsEmpty Empty)

/-- The replacement is an actual nested quantity term, rather than a primitive rename. -/
def twiceQuantity : Term ActualModelExamples.signature [.state] .state :=
  .app (.quantity ()) (Term.argsCons ActualModelExamples.quantityTerm Term.argsNil)

/-- The actual application graph binds the one argument value before reading the quantity graph. -/
private theorem twiceQuantity_graphAt {Γ : List ActualModelExamples.signature.SortType}
    (ρ : Renaming [ActualModelExamples.SortName.state] Γ)
    (y : Var Γ ActualModelExamples.SortName.state) :
    twiceQuantity.graphAt ρ y =
      .ex (((ActualModelExamples.quantityTerm.graphAt
        (fun i => (ρ i).shift [ActualModelExamples.SortName.state]) .here).conj .truth).conj
          (.atom (.graph (.quantity ()) (Var.inLeft Γ)
            (y.shift [ActualModelExamples.SortName.state])))) := rfl

/-- The structural quantity rule supplies a native graph output at every chosen input. -/
private def quantityOutput {Γ : List ActualModelExamples.signature.SortType}
    (x : Var Γ ActualModelExamples.SortName.state) :
    Derivation ActualModelExamples.theory .truth
      (.ex (.atom (.graph (.quantity ()) (stateInput (.there x)) .here))) := by
  have h := (Derivation.graph (T := ActualModelExamples.theory)
    (.quantityTotality ())).rename (stateInput x)
  have same := stateInput_eta (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
    Var.there (t := ActualModelExamples.SortName.state) (stateInput x i))
  change Derivation ActualModelExamples.theory .truth
    (.ex (.atom (.graph (.quantity ())
      (fun i => Var.there (t := ActualModelExamples.SortName.state) (stateInput x i)) .here))) at h
  have formulaSame := congrArg
    (fun r : Renaming [ActualModelExamples.SortName.state]
      (ActualModelExamples.SortName.state :: Γ) =>
      Formula.ex (Formula.atom (sig := ActualModelExamples.signature)
        (Atomic.graph (.quantity ()) r .here))) same
  exact Eq.mp (congrArg
    (fun f : Formula ActualModelExamples.signature Γ =>
      Derivation ActualModelExamples.theory .truth f) formulaSame) h

/-- The single quantity term is total by the primitive graph tree, without semantic premises. -/
private def quantityDefined : Derivation ActualModelExamples.theory .truth
    ActualModelExamples.quantityTerm.defined := by
  exact .cut (quantityOutput .here)
    ((Derivation.primitiveGraph (T := ActualModelExamples.theory)
      (.quantity ()) (stateInput (.there .here)) .here).2.existsMono)

/-- Two structural quantity-totality trees discharge the nested replacement's totality. -/
def twiceQuantityDefined : Derivation ActualModelExamples.theory .truth twiceQuantity.defined := by
  let p := ActualModelExamples.quantityTerm.graph
  let q := twiceQuantity.defined.rename (fun i => Var.there (t := ActualModelExamples.SortName.state) i)
  let native : Formula ActualModelExamples.signature [.state, .state, .state] :=
    .atom (.graph (.quantity ()) (stateInput (.there .here)) .here)
  have inside : Derivation ActualModelExamples.theory
      ((p.rename (fun i => Var.there i)).conj native)
      (q.rename (fun i => Var.there i)) := by
    let ρ : Renaming [ActualModelExamples.SortName.state]
        [ActualModelExamples.SortName.state, .state, .state] :=
      stateInput (.there (.there .here))
    have inner : Derivation ActualModelExamples.theory
        ((p.rename (fun i => Var.there i)).conj native)
        (ActualModelExamples.quantityTerm.graphAt ρ (.there .here)) := by
      have same :
          (fun {s} (i : Var [ActualModelExamples.SortName.state, .state] s) =>
            Renaming.cons (Var.there Var.here) ρ i) =
          (fun {s} (i : Var [ActualModelExamples.SortName.state, .state] s) =>
            Var.there (t := ActualModelExamples.SortName.state) i) := by
        funext s i
        cases i with
        | here => rfl
        | there i =>
          cases i with
          | here => rfl
          | there i => nomatch i
      rw [Term.graphAt_eq_rename_graph]
      have formulaSame := congrArg
        (fun r : Renaming [ActualModelExamples.SortName.state, .state]
          [ActualModelExamples.SortName.state, .state, .state] =>
          ActualModelExamples.quantityTerm.graph.rename r) same
      have hLeft : Derivation ActualModelExamples.theory
          ((p.rename (fun i => Var.there i)).conj native) (p.rename (fun i => Var.there i)) :=
        Derivation.andLeft (T := ActualModelExamples.theory)
          (p.rename (fun i => Var.there i)) native
      exact Eq.mpr (congrArg
        (fun f : Formula ActualModelExamples.signature [.state, .state, .state] =>
          Derivation ActualModelExamples.theory ((p.rename (fun i => Var.there i)).conj native) f)
        formulaSame) hLeft
    have graph : Derivation ActualModelExamples.theory
        ((p.rename (fun i => Var.there i)).conj native)
        (twiceQuantity.graphAt ρ .here) := by
      rw [twiceQuantity_graphAt]
      let body : Formula ActualModelExamples.signature [.state, .state, .state, .state] :=
        ((ActualModelExamples.quantityTerm.graphAt
          (fun i => (ρ i).shift [ActualModelExamples.SortName.state]) .here).conj .truth).conj
          (.atom (.graph (.quantity ()) (Var.inLeft _) (.there .here)))
      have sameInput := stateInput_eta
        (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
          Renaming.openHead (Var.there Var.here : Var
            [ActualModelExamples.SortName.state, .state, .state] .state) (i.inLeft _))
      have sameOld :
          (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
            Renaming.openHead (Var.there Var.here : Var
              [ActualModelExamples.SortName.state, .state, .state] .state)
              ((ρ i).shift [ActualModelExamples.SortName.state])) = @ρ := by
        funext s i
        cases i with
        | here => rfl
        | there i => nomatch i
      have introduce : Derivation ActualModelExamples.theory
          (((ActualModelExamples.quantityTerm.graphAt ρ (.there .here)).conj .truth).conj native)
          body.ex := by
        have termSame :
            (ActualModelExamples.quantityTerm.graphAt
              (fun i => (ρ i).shift [ActualModelExamples.SortName.state]) .here).rename
                (Renaming.openHead (.there .here)) =
              ActualModelExamples.quantityTerm.graphAt ρ (.there .here) := by
          rw [Term.graphAt_rename]
          exact congrArg
            (fun r : Renaming [ActualModelExamples.SortName.state]
              [ActualModelExamples.SortName.state, .state, .state] =>
              ActualModelExamples.quantityTerm.graphAt r (.there .here)) sameOld
        have nativeSame :
            (Formula.atom (sig := ActualModelExamples.signature)
              (.graph (.quantity ())
                (Var.inLeft [ActualModelExamples.SortName.state, .state, .state])
                (Var.there Var.here))).rename (Renaming.openHead (.there .here)) = native := by
          exact congrArg
            (fun r : Renaming [ActualModelExamples.SortName.state]
              [ActualModelExamples.SortName.state, .state, .state] =>
              Formula.atom (sig := ActualModelExamples.signature) (.graph (.quantity ()) r .here))
            sameInput
        have formulaSame : body.rename (Renaming.openHead (.there .here)) =
            (((ActualModelExamples.quantityTerm.graphAt ρ (.there .here)).conj .truth).conj native) := by
          change (((ActualModelExamples.quantityTerm.graphAt
            (fun i => (ρ i).shift [ActualModelExamples.SortName.state]) .here).rename
              (Renaming.openHead (.there .here))).conj .truth).conj _ = _
          rw [termSame, nativeSame]
        exact Eq.mp (congrArg
          (fun f : Formula ActualModelExamples.signature [.state, .state, .state] =>
            Derivation ActualModelExamples.theory f body.ex) formulaSame)
          (Derivation.existsIntro (T := ActualModelExamples.theory)
            (Γ := [ActualModelExamples.SortName.state, .state, .state])
            (s := ActualModelExamples.SortName.state) body
            (Var.there Var.here : Var [ActualModelExamples.SortName.state, .state, .state] .state))
      exact .cut (.andIntro (.andIntro inner (.truth _)) (.andRight _ _)) introduce
    exact .cut graph (by
      have same :
          (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
            Var.there (t := ActualModelExamples.SortName.state)
              (Var.there (t := ActualModelExamples.SortName.state) i)) = @ρ := by
        exact stateInput_eta _
      have formulaSame : q.rename (fun i => Var.there i) = twiceQuantity.defined.rename ρ := by
        dsimp only [q]
        rw [Formula.rename_comp]
        exact congrArg
          (fun r : Renaming [ActualModelExamples.SortName.state]
            [ActualModelExamples.SortName.state, .state, .state] => twiceQuantity.defined.rename r) same
      have hDefined : Derivation ActualModelExamples.theory
          (twiceQuantity.graphAt ρ .here) (twiceQuantity.defined.rename ρ) :=
        Derivation.graphAtDefined (T := ActualModelExamples.theory) twiceQuantity ρ .here
      exact Eq.mpr (congrArg
        (fun f : Formula ActualModelExamples.signature [.state, .state, .state] =>
          Derivation ActualModelExamples.theory (twiceQuantity.graphAt ρ .here) f) formulaSame)
        hDefined)
  have outer : Derivation ActualModelExamples.theory p q :=
    .cut (.andIntro (.refl _) (.cut (.truth _) (quantityOutput .here)))
      (.existsElim inside)
  exact .cut quantityDefined (.existsElimPlain outer)

/-- General typed replacement from the existing unary source into the actual many-sort theory. -/
def interpretation : Interpretation ModelExamples.theory ActualModelExamples.theory where
  onSort _ := .state
  translation :=
    { operation := fun op => by
        cases op with
        | total f => exact twiceQuantity
        | quantity q => exact isEmptyElim q
        | partialOp p => exact isEmptyElim p
      relation := fun r => isEmptyElim r
      partialDomain := fun p => isEmptyElim p }
  total _ := twiceQuantityDefined
  quantity q := isEmptyElim q
  partialDefined p := isEmptyElim p
  definedPartial p := isEmptyElim p
  preserves name := isEmptyElim name

/-- Pull back the unchanged actual target model; the source carrier has rank one. -/
def pulledModel : NaturalModel ℤ ModelExamples.theory (fun _ => 1) :=
  ActualModelExamples.model.interpretationPullback interpretation

/-- The nested replacement evaluates to the fourth power on every coefficient algebra. -/
theorem twiceQuantity_totalValue (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun _ : ActualModelExamples.signature.SortType => Fin 1 → S) [.state]) :
    twiceQuantity.totalValue (ActualModelExamples.model.evaluate S).obj xs 0 =
      (xs .here 0) ^ 4 := by
  change ((xs .here 0) ^ 2) ^ 2 = (xs .here 0) ^ 4
  rw [← pow_mul]

/-- Every actual pulled operation has value x⁴, by uniqueness of original term evaluation. -/
theorem pulledModel_total (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun _ : ModelExamples.signature.SortType => Fin 1 → S) [()]) :
    (pulledModel.evaluate S).obj.total () xs 0 = (xs .here 0) ^ 4 := by
  change (interpretation.pullback.obj (ActualModelExamples.model.evaluate S)).obj.total ()
    ((assignmentCoordinatesEquiv (sig := ModelExamples.signature) (fun _ => 1) S [()]).symm
      (assignmentCoordinatesEquiv (sig := ModelExamples.signature) (fun _ => 1) S [()] xs)) 0 = _
  rw [Equiv.symm_apply_apply]
  have ev := interpretation.pullback_graph_iff (ActualModelExamples.model.evaluate S).obj
    (ActualModelExamples.model.evaluate S).property (.total ()) xs
    (twiceQuantity.totalValue (ActualModelExamples.model.evaluate S).obj
      (Assignment.mapSorts
        (X := fun _ : ActualModelExamples.signature.SortType => Fin 1 → S)
        (Γ := ([()] : List ModelExamples.signature.SortType)) interpretation.onSort xs))
  have graph := ev.2 (Term.evaluates_totalValue _ twiceQuantity _)
  have same := (Structure.graph_total_iff (sig := ModelExamples.theory.signature)
    (interpretation.pullbackStructure (ActualModelExamples.model.evaluate S).obj
      (ActualModelExamples.model.evaluate S).property) () xs
    (twiceQuantity.totalValue (ActualModelExamples.model.evaluate S).obj
      (Assignment.mapSorts
        (X := fun _ : ActualModelExamples.signature.SortType => Fin 1 → S)
        (Γ := ([()] : List ModelExamples.signature.SortType)) interpretation.onSort xs))).1 graph
  exact (congrFun same 0).trans (twiceQuantity_totalValue S _)

/-- The unique typed generic input coordinate, preserving the original variable position. -/
def inputCoordinate : InputCoordinate (sig := ModelExamples.signature) (fun _ => 1) [()] :=
  ⟨⟨(), .here⟩, 0⟩

/-- Generic extraction reads X⁴ from the actual native pullback, rather than from base-ring points. -/
theorem pulledModel_coefficient (j : Fin 1) :
    pulledModel.val.coefficients.total () j =
      (X inputCoordinate : MvPolynomial
        (InputCoordinate (sig := ModelExamples.signature) (fun _ => 1) [()]) ℤ) ^ 4 := by
  have same : j = 0 := Subsingleton.elim _ _
  subst j
  exact pulledModel_total
    (MvPolynomial (InputCoordinate (sig := ModelExamples.signature) (fun _ => 1) [()]) ℤ)
    ((assignmentCoordinatesEquiv (sig := ModelExamples.signature) (fun _ => 1)
      (MvPolynomial (InputCoordinate (sig := ModelExamples.signature) (fun _ => 1) [()]) ℤ)
      [()]).symm X)

/-- The source operation's prescribed degree can be varied without changing the interpretation. -/
def degreeBounds (d : ℕ) : PrimitiveDegreeBounds ModelExamples.signature where
  total _ := d
  quantity q := nomatch q

/-- The actual interpreted model belongs to the degree-four family. -/
theorem pulledModel_has_degree_four : pulledModel.val.HasDegreeBounds (degreeBounds 4) := by
  constructor
  · intro f j
    cases f
    rw [mem_restrictTotalDegree, pulledModel_coefficient, totalDegree_X_pow]
    exact le_rfl
  · intro q
    exact isEmptyElim q

/-- The same interpretation fails the degree-two family at its generic coefficient. -/
theorem pulledModel_not_has_degree_two : ¬ pulledModel.val.HasDegreeBounds (degreeBounds 2) := by
  intro bounded
  have h := bounded.1 () 0
  rw [mem_restrictTotalDegree, pulledModel_coefficient, totalDegree_X_pow] at h
  exact (by decide : ¬ (4 : ℕ) ≤ 2) h

/-- The exact generic replacement-term predicate accepts the actual degree-four interpretation. -/
theorem interpretation_has_degree_four :
    TranslationDegreeAt interpretation ActualModelExamples.model (degreeBounds 4) :=
  (ActualModelExamples.model.interpretationPullback_hasDegreeBounds_iff
    interpretation (degreeBounds 4)).1 pulledModel_has_degree_four

/-- The same exact predicate rejects degree two by the actual interpreted-model iff. -/
theorem interpretation_not_has_degree_two :
    ¬ TranslationDegreeAt interpretation ActualModelExamples.model (degreeBounds 2) := by
  intro bounded
  exact pulledModel_not_has_degree_two
    ((ActualModelExamples.model.interpretationPullback_hasDegreeBounds_iff
      interpretation (degreeBounds 2)).2 bounded)

/-- The strict-binding body's newest variable is the result of the first quantity application. -/
def letQuantityBody : Term ActualModelExamples.signature [.state, .state] .state :=
  Term.app (sig := ActualModelExamples.signature) (.quantity ())
    (Term.argsCons (sig := ActualModelExamples.signature)
      (Γ := [ActualModelExamples.SortName.state, .state]) (.var .here) Term.argsNil)

/-- The original strict syntax retains and shares the intermediate quantity value. -/
def letQuantity : Term ActualModelExamples.signature [.state] .state :=
  .letBind ActualModelExamples.quantityTerm letQuantityBody

/-- The two original term evaluators agree as entire output vectors on every coefficient algebra. -/
theorem letQuantity_totalValue_eq (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun _ : ActualModelExamples.signature.SortType => Fin 1 → S) [.state]) :
    letQuantity.totalValue (ActualModelExamples.model.evaluate S).obj xs =
      twiceQuantity.totalValue (ActualModelExamples.model.evaluate S).obj xs := by
  funext j
  change ((xs .here 0) ^ 2) ^ 2 = ((xs .here 0) ^ 2) ^ 2
  rfl

/-- The strict-binding polynomial API gives the same generic polynomial as the nested application. -/
theorem letQuantity_bind_substitution (j : Fin 1) :
    bind₁ (ActualModelExamples.natural.typedSubstitution ActualModelExamples.quantityTerm)
      (ActualModelExamples.natural.termPolynomial letQuantityBody j) =
        ActualModelExamples.natural.termPolynomial twiceQuantity j := by
  rw [← NaturalStructure.termPolynomial_letBind]
  let P := MvPolynomial
    (InputCoordinate (sig := ActualModelExamples.signature) (fun _ => 1) [.state]) ℤ
  exact congrFun (letQuantity_totalValue_eq P
    ((assignmentCoordinatesEquiv (sig := ActualModelExamples.signature)
      (fun _ => 1) P [ActualModelExamples.SortName.state]).symm X)) j

/-- Generic extraction from the original strict term agrees with the original nested term. -/
theorem letQuantity_polynomial_eq (j : Fin 1) :
    ActualModelExamples.natural.termPolynomial letQuantity j =
      ActualModelExamples.natural.termPolynomial twiceQuantity j := by
  change ActualModelExamples.natural.termPolynomial
    (.letBind ActualModelExamples.quantityTerm letQuantityBody) j = _
  rw [NaturalStructure.termPolynomial_letBind]
  exact letQuantity_bind_substitution j

/-- The strict term still has generic degree four, independently of values at finite-field points. -/
theorem letQuantity_polynomial (j : Fin 1) :
    ActualModelExamples.natural.termPolynomial letQuantity j =
      (X ⟨⟨ActualModelExamples.SortName.state, .here⟩, 0⟩ :
        MvPolynomial (InputCoordinate (sig := ActualModelExamples.signature)
          (fun _ => 1) [.state]) ℤ) ^ 4 := by
  rw [letQuantity_polynomial_eq]
  change ((X ⟨⟨ActualModelExamples.SortName.state, .here⟩, 0⟩ :
    MvPolynomial (InputCoordinate (sig := ActualModelExamples.signature)
      (fun _ => 1) [.state]) ℤ) ^ 2) ^ 2 = _
  rw [← pow_mul]

/-- The coefficient homomorphism used for the actual reduction of this example. -/
def reductionRingHom : ℤ →+* ZMod 2 := algebraMap ℤ (ZMod 2)

/-- This coefficient change is nonflat: multiplication by two kills a nonzero residue. -/
theorem reductionRingHom_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro flat
  letI : Module.Flat ℤ (ZMod 2) := flat
  have regular : IsRegular (2 : ℤ) := IsRegular.of_ne_zero (by decide)
  have injective := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2) regular
  have same : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by decide
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (injective same)

/-- Arbitrary coefficient restriction and this interpretation agree as whole independent models. -/
theorem pulledModel_baseChange :
    pulledModel.baseChange reductionRingHom =
      (ActualModelExamples.model.baseChange reductionRingHom).interpretationPullback interpretation := by
  apply Subtype.ext
  apply NaturalStructure.ext
  · funext f
    apply NaturalMap.ext
    intro S inst alg
    rfl
  · funext q
    exact isEmptyElim q

/-- The transported actual model evaluates to the whole native interpreted model over the residue ring. -/
theorem pulledModel_baseChange_evaluate :
    (pulledModel.baseChange reductionRingHom).evaluate (ZMod 2) =
      interpretation.pullback.obj
        ((ActualModelExamples.model.baseChange reductionRingHom).evaluate (ZMod 2)) := by
  rw [pulledModel_baseChange]
  exact (ActualModelExamples.model.baseChange reductionRingHom).interpretationPullback_evaluate
    interpretation (ZMod 2)

/-- Generic degree-four coefficients survive this nonflat change of coefficient ring. -/
theorem pulledModel_baseChange_coefficient (j : Fin 1) :
    (pulledModel.baseChange reductionRingHom).val.coefficients.total () j =
      (X inputCoordinate : MvPolynomial
        (InputCoordinate (sig := ModelExamples.signature) (fun _ => 1) [()]) (ZMod 2)) ^ 4 := by
  change (pulledModel.val.baseChange reductionRingHom).coefficients.total () j = _
  rw [NaturalStructure.coefficients_baseChange]
  change MvPolynomial.map reductionRingHom (pulledModel.val.coefficients.total () j) = _
  rw [pulledModel_coefficient, map_pow, MvPolynomial.map_X]

/-- The reduction arrow is an actual arrow between the independently interpreted models. -/
def reductionModTwo : pulledModel.evaluate ℤ ⟶ pulledModel.evaluate (ZMod 2) :=
  pulledModel.map (Algebra.ofId ℤ (ZMod 2))

/-- Equality transport in the source model category is exactly carrier transport. -/
private theorem modelEqToHom_onSort {A B : Model ModelExamples.theory} (h : A = B) (s) :
    (eqToHom h).hom.onSort s =
      cast (congrArg (fun M : Model ModelExamples.theory => M.obj.carrier s) h) := by
  cases h
  rfl

/-- The entire coefficient-change arrow is the native pullback of the existing target-model arrow. -/
theorem reductionModTwo_eq_pullback :
    reductionModTwo =
      eqToHom (ActualModelExamples.model.interpretationPullback_evaluate interpretation ℤ) ≫
        interpretation.pullback.map ActualModelExamples.reductionModTwo ≫
          eqToHom (ActualModelExamples.model.interpretationPullback_evaluate interpretation (ZMod 2)).symm := by
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, modelEqToHom_onSort, cast_eq,
    Interpretation.pullback_map_apply]
  rfl

/-- The actual reduction map preserves the full fourth-power operation on every integer input. -/
theorem reductionModTwo_total (xs : Assignment
    (fun _ : ModelExamples.signature.SortType => Fin 1 → ℤ) [()]) :
    reductionModTwo.hom.onSort () ((pulledModel.evaluate ℤ).obj.total () xs) =
      (pulledModel.evaluate (ZMod 2)).obj.total () (xs.map reductionModTwo.hom.onSort) :=
  reductionModTwo.hom.total_comm () xs

end SHIGURE.PolynomialRealizations.NaturalInterpretationDegreeExamples
