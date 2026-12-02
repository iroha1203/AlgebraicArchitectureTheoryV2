import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientDiagrams
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientPoints

/-!
# The rank-one conditional rule under reduction modulo two

The identity rule is evaluated in the independently admissible linear endomorphisms.
The first pullback identifies the source with extension of the integer point.
The second selects coordinate one in the coefficient ring. Both the state and
its observed coordinate change along the actual extension of scalars.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveModuleRules

open CategoryTheory SHIGURE.SemanticChanges PrimitiveRecords
open PrimitiveCoefficientRules PrimitiveModuleCoefficients

/-- The actual nullary derivation at the rank-one identity symbol. -/
def candidate (R : Coeff) : RuleCandidate (operations R).rules none :=
  ⟨.app () () (fun j => Fin.elim0 j), ⟨scalarRecord R 1,
    .app (R := (operations R).rules) () () (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)⟩⟩

/-- The corresponding vertex of the quotient groupoid of syntax. -/
def vertex (R : Coeff) : SyntaxGroupoid (presentation R) := ⟨⟨⟨candidate R⟩⟩⟩

/-- Evaluation in the same original admissible record family. -/
abbrev evaluated (R : Coeff) : (admitted.semanticFamily records objects).obj ⟨R⟩ :=
  (evaluationFunctor (presentation R) (predicates R) (sound R) (relations R)).obj (vertex R)

/-- Evaluation recovers the based identity record before either pullback. -/
theorem evaluated_record (R : Coeff) : (evaluated R).obj = scalarRecord R 1 :=
  candidate_value R (candidate R)

/-- The point specified at the ground ring is its regular module with the empty Law proof. -/
def fixed : ModelGroupoid (law.fullsubcategory.obj ⟨CommAlgCat.of ℤ ℤ⟩) :=
  ⟨⟨regular (CommAlgCat.of ℤ ℤ), trivial⟩⟩

/-- Independently admitted based records retain their original groupoid of comparisons. -/
local instance recordIsGroupoid (R : Coeff) : IsGroupoid ((admitted.semanticFamily records objects).obj ⟨R⟩) :=
  inferInstanceAs (IsGroupoid (AdmissibleGroupoid (operations R).rules (predicates R)))

/-- Fix the actual source by extension of the one integer realization. -/
abbrev endpoints :=
  pointedEndpointRecordFamily law.fullsubcategory (admitted.semanticFamily records objects) changes .source fixed

/-- The based realization identifies this candidate's source with the extension of the ground point. -/
def identification (R : Coeff) :
    (EndpointChoice.source.functor _).obj ((changes.app R).obj (evaluated R)) ≅
      ((coefficientRealizationPoint (modelComparisonFamily law.fullsubcategory) fixed).app R).obj ⟨PUnit.unit⟩ :=
  Core.isoMk (ObjectProperty.isoMk _ (basisIso R))

/-- Coordinate values themselves change by the given algebra homomorphism. -/
abbrev values : Coeff ⥤ Type := forget Coeff

/-- Select based states with coordinate exactly one in the current algebra. -/
def selected : Subfunctor values where
  obj R := {t | t = (1 : R)}
  map {U V} f := by
    intro t ht
    change f.hom t = 1
    change t = (1 : U) at ht
    rw [ht, map_one]

/-- Read the basis coordinate of the original record retained by the first pullback. -/
def observe (R : Coeff) : endpoints.obj ⟨R⟩ ⥤ Discrete (values.obj R) where
  obj x := ⟨coordinate R x.fst.obj⟩
  map g := eqToHom (congrArg Discrete.mk (coordinate_comparison R g.fst.hom))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Parallel arrows between coordinate observations in a discrete ring are equal. -/
private theorem discreteHomUnique {R : Coeff} {x y : Discrete (values.obj R)} (f g : x ⟶ y) :
    f = g := Subsingleton.elim _ _

/-- The coordinate observer commutes with scalar transport on every based record. -/
def evaluation : FamilyComparison endpoints (discreteValueFamily values) where
  app := observe
  naturality {R S} f := NatIso.ofComponents (fun x => eqToIso (by
    apply Discrete.ext
    exact coordinate_scalarRecord S (f.hom (coordinate R x.fst.obj))))
    (fun _ => discreteHomUnique (R := S) _ _)
  unit R _ := discreteHomUnique (R := R) _ _
  composition {_ _ T} _ _ _ := discreteHomUnique (R := T) _ _

/-- The two pullbacks for this original rule and the coordinate-one condition. -/
abbrev conditional :=
  pointedConditionalRecordFamily law.fullsubcategory (admitted.semanticFamily records objects)
    changes .source fixed values selected evaluation

/-- The identity candidate enters both pullbacks with its actual chosen basis and its coordinate one. -/
def solution (R : Coeff) : conditional.obj ⟨R⟩ :=
  coefficientConditionalCandidate (W := moduleFamily) (C := moduleFamily) (p := display) (P := law)
    (K := fun _ => Cat.of (Discrete Unit)) (L := fun _ => Cat.of (Discrete Unit))
    (s := basedEndpoint) (t := basedEndpoint) (J := marks) (G := shape) (aux := fun _ => aux)
    (O := operations) (pres := permitted) (extra := permitted) (auxGood := auxiliary)
    admitted records objects diagrams lift .source fixed values selected evaluation R
    (sound R) (relations R) (vertex R) (identification R) (by
      change coordinate R (evaluated R).obj = 1
      rw [evaluated_record, coordinate_scalarRecord])

/-- Recover the independently tested record, its chosen identification and its computed value. -/
theorem solution_components (R : Coeff) :
    (solution R).fst.fst.obj = scalarRecord R 1 ∧
      (solution R).fst.iso = identification R ∧ (solution R).snd.as.val = (1 : R) :=
  ⟨evaluated_record R, rfl, (solution R).snd.as.property⟩

/-- The lawful change retained in the conditional solution has the original identity state. -/
theorem solution_state (R : Coeff) :
    ((changes.app R).obj (solution R).fst.fst).of.hom.hom = 𝟙 (regular R) := by
  change rawState R (solution R).fst.fst.obj = 𝟙 (regular R)
  rw [(solution_components R).1]
  exact scalarState_one R

/-- The full pseudonatural interpretation of syntax reads the same rank-one identity state. -/
theorem generated_state (R : Coeff) :
    ((generated.app R).obj (vertex R)).of.hom.hom = 𝟙 (regular R) :=
  solution_state R

/-- The actual conditional functor carries the coordinate of the integer solution to one modulo two. -/
theorem modTwo_transported_value :
    ((conditional.map modTwo.toLoc).toFunctor.obj (solution (CommAlgCat.of ℤ ℤ))).snd.as.val = (1 : ZMod 2) := by
  change modTwo.hom ((solution (CommAlgCat.of ℤ ℤ)).snd.as.val) = (1 : ZMod 2)
  rw [(solution_components _).2.2, map_one]

/-- Both genuine sides of the lawful square belong to the new module category, while the two
original carriers of the conditional solutions have different cardinalities. -/
theorem modTwo_rule_comparison :
    let x := (solution (CommAlgCat.of ℤ ℤ)).fst.fst
    let square := (changes.naturality modTwo).hom.app x
    square.iso.hom.left.hom = (scalarIso modTwo).hom ∧
      square.iso.hom.right.hom = (scalarIso modTwo).hom ∧ ¬Nonempty (ℤ ≃ ZMod 2) :=
  ⟨(changes_components modTwo _).1, (changes_components modTwo _).2, modTwo_no_carrier_equiv⟩

end SHIGURE.ConstrainedChanges.PrimitiveModuleRules
