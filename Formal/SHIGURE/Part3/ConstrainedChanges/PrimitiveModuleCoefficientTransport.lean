import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientRules

/-!
# Scalar transport on the records and syntax of a based rank-one rule

The sole nullary operation emits multiplication by one. All linear endomorphisms
of the regular module remain independently admissible, and extending coefficients
sends every state coordinate through the given algebra homomorphism.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveModuleRules

open CategoryTheory PrimitiveRecords PrimitiveOutputRules PrimitiveModuleCoefficients
open PrimitiveCoefficientReadout PrimitiveCoefficientReadoutTransport

/-- Parallel comparisons of based records agree by the fixed-basis comparison calculation. -/
private theorem parallel (R : Coeff) {x y : Raw (marks R)} (g h : x ⟶ y) : g = h :=
  (basedComparisonSubsingleton R x y).allEq g h

/-- Apply the coefficient homomorphism to the coordinate of every untested state. -/
def rawMap {R S : Coeff} (f : R ⟶ S) : Raw (marks R) ⥤ Raw (marks S) where
  obj x := scalarRecord S (f.hom (coordinate R x))
  map g := eqToHom (congrArg (fun t : R => scalarRecord S (f.hom t)) (coordinate_comparison R g))
  map_id _ := parallel S _ _
  map_comp _ _ := parallel S _ _

/-- One nullary rule returns a record with its two based endpoints. -/
def shape : Shape where
  Aux := Empty
  Rule := Unit
  arity _ := 0
  input _ i := Fin.elim0 i
  result _ := none

/-- Type family for Definition 8.1. A nullary rule emitting a rank-one endomorphism needs only the
output record, so the auxiliary index is empty. -/
abbrev aux : shape.Aux → Type := fun t => nomatch t

/-- At each coefficient algebra the rule outputs multiplication by one on its regular module. -/
def operations (R : Coeff) : Operations shape (Raw (marks R)) aux where
  Parameter _ := Unit
  domain _ := Set.univ
  interpret _ _ := scalarRecord R 1

/-- The action on all based records retains the genuine unit and composition comparisons. -/
def records : RawRuleRecordTransport (fun R : Coeff => (operations R).rules) where
  map := rawMap
  unit R := NatIso.ofComponents (fun x => eqToIso (scalarRecord_coordinate R x))
    (fun _ => parallel R _ _)
  comp {R S T} f g := NatIso.ofComponents (fun x => eqToIso (by
    change scalarRecord T (g.hom (f.hom (coordinate R x))) =
      scalarRecord T (g.hom (coordinate S (scalarRecord S (f.hom (coordinate R x)))))
    rw [coordinate_scalarRecord])) (fun _ => parallel T _ _)
  left_triangle := by intro R S f x; exact parallel S _ _
  right_triangle := by intro R S f x; exact parallel S _ _
  pentagon := by intro R S T U f g k x; exact parallel U _ _

/-- The same coefficient map acts on primitive data and preserves the nullary operation. -/
def ruleMap {R S : Coeff} (f : R ⟶ S) : RuleMap (operations R).rules (operations S).rules where
  onData
    | none => (rawMap f).obj
    | some t => nomatch t
  onParameter _ x := x
  domain_mem _ _ := Set.mem_univ _
  interpret_comm _ _ := by
    change scalarRecord S (f.hom (coordinate R (scalarRecord R 1))) = scalarRecord S 1
    rw [coordinate_scalarRecord, map_one]

/-- Every closed candidate evaluates to the unique syntactically generated state. -/
theorem candidate_value (R : Coeff) (x : RuleCandidate (operations R).rules none) :
    x.eval = scalarRecord R 1 := by
  let roots : AdmissibleData (operations R).rules := fun i v =>
    (⟨i, v⟩ : Sigma (operations R).rules.Data) = ⟨none, scalarRecord R 1⟩
  have closed : LocallySound (operations R).rules roots := by
    intro r p args hd _
    rfl
  exact eq_of_heq (Sigma.mk.inj_iff.mp (x.admissible roots closed)).2

/-- One edge compares any two closed candidates by equality of their based identity records. -/
def presentation (R : Coeff) : RulePresentation (operations R).rules where
  graph := { Edge := fun _ _ => Unit
             meaning := fun {x y} _ => eqToHom ((candidate_value R x).trans (candidate_value R y).symm) }
  relation _ _ _ _ := True

/-- All parallel words agree semantically since the actual based comparisons are unique. -/
theorem relations (R : Coeff) : RelationsSound (presentation R) :=
  fun _ _ _ _ _ => parallel R _ _

/-- Transport syntax generators and their equations by the same coordinate action on rule data. -/
def transport : RuleFamilyTransport (R := fun R : Coeff => (operations R).rules) presentation where
  raw := ruleMap
  generators _ := { onGenerator := fun _ => () }
  relations := by
    intro R S f x y v w _
    apply CategoryTheory.Quotient.sound (presentation S).relation
    trivial

/-- The raw and rule transports have equal data actions before admissibility. -/
theorem objects {R S : Coeff} (f : R ⟶ S) (x : Raw (marks R)) :
    (records.map f).obj x = (transport.raw f).onData none x := rfl

/-- The empty list of primitive Laws admits every module in the ambient coefficient category. -/
def law : moduleFamily.ObjectProperty := ⟨fun _ _ => True⟩

/-- Extension of scalars preserves the empty list of primitive Laws. -/
instance : law.IsClosedUnderMapObj where
  map_obj _ _ := trivial

/-- Linearity is already built into the raw state arrow, so the empty signature adds no tests. -/
abbrev permitted (R : Coeff) : Raw (marks R) → Prop := fun _ => True

/-- The independent coefficient predicates have no auxiliary components. -/
abbrev auxiliary (_ : Coeff) (t : shape.Aux) : Set (aux t) := nomatch t

/-- Test both module endpoints and the primitive state independently of generation. -/
abbrev predicates (R : Coeff) : AdmissibleData (operations R).rules :=
  coefficientPredicates (W := moduleFamily) (C := moduleFamily) (p := display)
    (K := fun _ => Cat.of (Discrete Unit)) (L := fun _ => Cat.of (Discrete Unit))
    (s := basedEndpoint) (t := basedEndpoint) (J := marks) (G := shape) (aux := fun _ => aux)
    law operations permitted permitted auxiliary R

/-- Every based linear endomorphism satisfies the empty signature and Law conditions. -/
theorem allowed (R : Coeff) (x : Raw (marks R)) : x ∈ predicates R none :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Both comparison invariance and coefficient preservation hold on the independently allowed states. -/
def admitted : RuleAdmissibility transport predicates where
  invariant R := fun _ => ⟨fun _ => allowed R _, fun _ => allowed R _⟩
  transport := by
    intro R S f i x _
    cases i with
    | none => exact allowed S _
    | some t => exact nomatch t

/-- The actual identity output satisfies precisely these independent rule predicates. -/
theorem sound (R : Coeff) : LocallySound (operations R).rules (predicates R) :=
  fun _ _ _ _ _ => allowed R _

/-- In this module mode the raw linear map is its own lift through the identity display. -/
def lift (R : Coeff) :
    PointwiseLift (basedEndpoint R) (basedEndpoint R) (display.app R) (marks R) (law.prop ⟨R⟩) (permitted R) :=
  fun x _ _ _ => ⟨rawState R x, rfl⟩

/-- The single generator gives a word between any pair of closed vertices. -/
private def edge (R : Coeff) (x y : FreeRuleGroupoid (presentation R).graph) : x ⟶ y :=
  (Quiver.FreeGroupoid.of (RuleVertex (presentation R).graph)).map (X := x.as) (Y := y.as) ()

/-- The unit and composite words satisfy the given parallel-word relations. -/
def words : RuleComparisonWords transport where
  unit R _ := edge R _ _
  comp := by intro R S T f g x; exact edge T _ _
  unit_edge := by intros; trivial
  comp_edge := by intros; trivial
  left_triangle _ _ := trivial
  right_triangle _ _ := trivial
  pentagon _ _ _ _ := trivial

/-- Each word equation agrees with the comparisons of the actual raw scalar action restricted by H. -/
def meanings : RuleWordMeanings words (records.restrict admitted objects) where
  objects := objects
  generators := by
    intro R S f x y e
    exact parallel S _ _
  unit R _ := parallel R _ _
  comp := by intro R S T f g x; exact parallel T _ _

end SHIGURE.ConstrainedChanges.PrimitiveModuleRules
