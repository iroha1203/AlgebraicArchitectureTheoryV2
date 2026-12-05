import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestriction
import Formal.SHIGURE.Part1.ModelSemantics
import Mathlib.CategoryTheory.Discrete.Basic

/-! # Fixed representatives and their chosen comparison trees

The tree choices are primitive syntactic inputs. Closure reads their actual
supports; equivalence and the functor into the quotient theory category are
consequences. The examples distinguish the chosen identification, unit and composition leaves.
-/

open CategoryTheory

universe u j h x

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}

/-- Both original derivations of every primitive comparison, with its actual sort transport. -/
structure ComparisonWitness (I K : Interpretation P.theory Q.theory) where
  sorts : I.onSort = K.onSort
  operation (op : Operation P.signature) :
    Derivation Q.theory ((sorts ▸ I.translation).operation op).graph
        (K.translation.operation op).graph ×
      Derivation Q.theory (K.translation.operation op).graph
        ((sorts ▸ I.translation).operation op).graph
  relation (r : P.signature.Rel) :
    Derivation Q.theory ((sorts ▸ I.translation).relation r) (K.translation.relation r) ×
      Derivation Q.theory (K.translation.relation r) ((sorts ▸ I.translation).relation r)
  partialDomain (p : P.signature.Partial) :
    Derivation Q.theory ((sorts ▸ I.translation).partialDomain p) (K.translation.partialDomain p) ×
      Derivation Q.theory (K.translation.partialDomain p) ((sorts ▸ I.translation).partialDomain p)

/-- Forget only the particular proof-tree choices to obtain the existing Part I equivalence. -/
theorem ComparisonWitness.equivalent {I K : Interpretation P.theory Q.theory}
    (w : ComparisonWitness I K) : I.Equivalent K :=
  ⟨w.sorts, (fun op => ⟨⟨(w.operation op).1⟩, ⟨(w.operation op).2⟩⟩),
    (fun r => ⟨⟨(w.relation r).1⟩, ⟨(w.relation r).2⟩⟩),
    (fun p => ⟨⟨(w.partialDomain p).1⟩, ⟨(w.partialDomain p).2⟩⟩)⟩

/-- Closure is tested on both original trees at each retained primitive. -/
structure ComparisonSupported {I K : Interpretation P.theory Q.theory}
    (w : ComparisonWitness I K) (U : DeclarationContext P) (V : DeclarationContext Q) : Prop where
  operation : ∀ op, Declaration.ofOperation op ∈ U.declarations →
    Declaration.derivation (w.operation op).1 ⊆ V.declarations ∧
      Declaration.derivation (w.operation op).2 ⊆ V.declarations
  relation : ∀ r, Declaration.relation r ∈ U.declarations →
    Declaration.derivation (w.relation r).1 ⊆ V.declarations ∧
      Declaration.derivation (w.relation r).2 ⊆ V.declarations
  partialDomain : ∀ p, Declaration.partialOp p ∈ U.declarations →
    Declaration.derivation (w.partialDomain p).1 ⊆ V.declarations ∧
      Declaration.derivation (w.partialDomain p).2 ⊆ V.declarations

/-- Fixed representatives and the original trees of all declared identifications, units and composites. -/
structure ChosenInterpretations (J : Type j) [Category.{h} J] where
  presentation : J → PrimitivePresentation.{u}
  rep : ∀ {i m : J}, (i ⟶ m) → Interpretation (presentation i).theory (presentation m).theory
  unit : ∀ i, ComparisonWitness (rep (𝟙 i)) (Interpretation.identity (presentation i).theory)
  composition : ∀ {i m n : J} (f : i ⟶ m) (g : m ⟶ n),
    ComparisonWitness (rep (f ≫ g)) ((rep g).comp (rep f))
  /-- The original index set of declared representative identifications. -/
  identificationIndex : Type x
  /-- The original source theory of each declared identification. -/
  identificationSource : identificationIndex → J
  /-- The original target theory of each declared identification. -/
  identificationTarget : identificationIndex → J
  /-- The first actual representative in the declared comparison. -/
  identificationLeft (a : identificationIndex) :
    Interpretation (presentation (identificationSource a)).theory
      (presentation (identificationTarget a)).theory
  /-- The second actual representative in the declared comparison. -/
  identificationRight (a : identificationIndex) :
    Interpretation (presentation (identificationSource a)).theory
      (presentation (identificationTarget a)).theory
  /-- The specifically chosen forward and backward derivations. -/
  identification (a : identificationIndex) :
    ComparisonWitness (identificationLeft a) (identificationRight a)

namespace ChosenInterpretations

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- The original representatives define the actual functor into the existing quotient category. -/
noncomputable def theoryFunctor : J ⥤ Theory.{u} where
  obj i := (D.presentation i).theory
  map f := Theory.ofInterpretation (D.rep f)
  map_id i := Quotient.sound (D.unit i).equivalent
  map_comp f g := Quotient.sound (D.composition f g).equivalent

/-- A context family retains every specified representative and identification/unit/composition tree. -/
structure Closed (U : ∀ i, DeclarationContext (D.presentation i)) : Prop where
  representative : ∀ {i m} (f : i ⟶ m), RepresentativeSupported (D.rep f) (U i) (U m)
  unit : ∀ i, ComparisonSupported (D.unit i) (U i) (U i)
  composition : ∀ {i m n} (f : i ⟶ m) (g : m ⟶ n),
    ComparisonSupported (D.composition f g) (U i) (U n)
  identificationLeft : ∀ a, RepresentativeSupported (D.identificationLeft a)
    (U (D.identificationSource a)) (U (D.identificationTarget a))
  identificationRight : ∀ a, RepresentativeSupported (D.identificationRight a)
    (U (D.identificationSource a)) (U (D.identificationTarget a))
  identification : ∀ a, ComparisonSupported (D.identification a)
    (U (D.identificationSource a)) (U (D.identificationTarget a))

/-- Every declared identification supplies an equivalence in the existing Part I sense. -/
theorem identification_equivalent (a : D.identificationIndex) :
    (D.identificationLeft a).Equivalent (D.identificationRight a) :=
  (D.identification a).equivalent

/-- The admissible context families retain the same original arrow indices. -/
abbrev ClosedContextFamily :=
  {U : ∀ i, DeclarationContext (D.presentation i) // D.Closed U}

end ChosenInterpretations

namespace ChosenExamples

/-- A nullary relation is enough to detect two different names of the same required Law. -/
def signature : Signature where
  SortType := Empty
  Total := Empty
  totalArity e := nomatch e
  Rel := Unit
  relInputs _ := []
  Partial := Empty
  partialArity e := nomatch e
  Quantity := Empty
  quantityArity e := nomatch e

/-- The primitive proposition itself. -/
def atom : Formula signature [] := .atom (.rel () (fun {s} _ => nomatch s))

/-- Both Law names state the same reflexive sequent on the actual primitive relation. -/
def presentation : PrimitivePresentation where
  signature := signature
  laws := ⟨Bool, fun _ => ⟨[], atom, atom⟩, fun _ => .required⟩
  derived _ role := by cases role

/-- Retain the relation and just one of its two required Law names. -/
def keep (name : Bool) : DeclarationContext presentation where
  declarations := {d | d = .relation () ∨ d = .law name}
  closed kept := by
    rcases kept with rfl | rfl
    · change Declaration.sorts (P := presentation) ([] : List signature.SortType) ⊆ _
      simp [Declaration.sorts_eq_image]
    · rw [Declaration.nonderived_dependencies_of_no_coefficient (P := presentation)
        name (by intro impossible; cases impossible) rfl]
      change (Declaration.sorts (P := presentation) [] ∪ {Declaration.relation ()}) ∪
        {Declaration.relation ()} ⊆ _
      simp [Declaration.sorts_eq_image]

/-- A nullary relation has no variable positions that could change under a renaming. -/
private theorem atom_eq (ρ : Renaming ([] : List signature.SortType) []) :
    Formula.atom (Atomic.rel (sig := signature) () ρ) = atom := by
  apply congrArg (fun r : Renaming ([] : List signature.SortType) [] =>
    Formula.atom (Atomic.rel (sig := signature) () r))
  funext s
  exact nomatch s

/-- The primitive replacement data keep the original nullary relation. -/
def programs : Translation signature signature id where
  operation op := by cases op <;> rename_i e <;> exact nomatch e
  relation _ := atom
  partialDomain e := nomatch e

/-- Translating the primitive proposition preserves its empty ordered input list. -/
private theorem programs_atom : programs.formula atom = atom := by
  exact atom_eq _

/-- The indicated required leaf, before any root-formula transport. -/
def requiredTree (name : Bool) : Derivation presentation.theory atom atom :=
  Derivation.required (T := presentation.theory) (⟨name, rfl⟩ : presentation.theory.LawName)

/-- Transport the root of the indicated actual leaf, without choosing another proof. -/
def withLeaf {p q : Formula signature []} (hp : p = atom) (hq : q = atom) (name : Bool) :
    Derivation presentation.theory p q := by
  subst p
  subst q
  exact requiredTree name

/-- Root equality transport leaves the original tree's declaration support unchanged. -/
theorem withLeaf_support {p q : Formula signature []}
    (hp : p = atom) (hq : q = atom) (name : Bool) :
    Declaration.derivation (withLeaf hp hq name) = Declaration.derivation (requiredTree name) := by
  cases hp
  cases hq
  rfl

/-- The original representative stores each original required Law leaf. -/
def representative : Interpretation presentation.theory presentation.theory where
  onSort := id
  translation := programs
  total e := nomatch e
  quantity e := nomatch e
  partialDefined e := nomatch e
  definedPartial e := nomatch e
  preserves l := withLeaf programs_atom programs_atom l.val

/-- The actual identity replacement has the same nullary primitive formula. -/
private theorem identity_relation_atom :
    (Interpretation.identity presentation.theory).translation.relation () = atom := atom_eq _

/-- The actual composite replacement has the same nullary primitive formula. -/
private theorem composite_relation_atom :
    (representative.comp representative).translation.relation () = atom := atom_eq _

/-- The unit comparison uses the independently specified original Law leaf in both directions. -/
def unitComparison (name : Bool) :
    ComparisonWitness representative (Interpretation.identity presentation.theory) where
  sorts := rfl
  operation op := by cases op <;> rename_i e <;> exact nomatch e
  relation r := by
    cases r
    exact ⟨withLeaf rfl identity_relation_atom name, withLeaf identity_relation_atom rfl name⟩
  partialDomain e := nomatch e

/-- The compositor uses its own independently specified original Law leaf in both directions. -/
def compositeComparison (name : Bool) :
    ComparisonWitness representative (representative.comp representative) where
  sorts := rfl
  operation op := by cases op <;> rename_i e <;> exact nomatch e
  relation r := by
    cases r
    exact ⟨withLeaf rfl composite_relation_atom name, withLeaf composite_relation_atom rfl name⟩
  partialDomain e := nomatch e

/-- The root and the indicated required leaf belong to the context retaining that name. -/
private theorem required_supported (name : Bool) :
    Declaration.derivation (requiredTree name) ⊆ (keep name).declarations := by
  intro d used
  change d ∈ Declaration.derivationOf (P := presentation) rfl Subtype.val
    (Derivation.required (T := presentation.theory) ⟨name, rfl⟩) at used
  rw [Declaration.derivationOf_support_eq] at used
  change d ∈ ((Declaration.sorts (P := presentation) [] ∪ {Declaration.relation ()}) ∪
    {Declaration.relation ()}) ∪ {Declaration.law name} at used
  simpa [Declaration.sorts_eq_image, keep, or_comm] using used

/-- The other leaf is excluded even though its written sequent agrees with the retained one. -/
private theorem other_required_unsupported :
    ¬ Declaration.derivation (requiredTree true) ⊆ (keep false).declarations := by
  intro retained
  have used := Declaration.required_mem_derivation (P := presentation) ⟨true, rfl⟩
  have wrong := retained used
  simp [keep] at wrong

/-- Every tree stored in the representative fits the context retaining the false Law. -/
private theorem representative_supported :
    RepresentativeSupported representative (keep false) (keep false) where
  sorts s _ := nomatch s
  operations op _ := by cases op <;> rename_i e <;> exact nomatch e
  relations r _ := by
    cases r
    change Declaration.sorts (P := presentation) [] ∪ {Declaration.relation ()} ⊆
      (keep false).declarations
    simp [Declaration.sorts_eq_image, keep]
  domains e _ := nomatch e
  total e _ := nomatch e
  quantity e _ := nomatch e
  partialDefined e _ := nomatch e
  definedPartial e _ := nomatch e
  preserves l retained := by
    have same : l.val = false := by
      change Declaration.law l.val = .relation () ∨ Declaration.law l.val = .law false at retained
      rcases retained with bad | same
      · cases bad
      · exact Declaration.law.inj same
    simpa only [representative, withLeaf_support, same] using required_supported false

/-- Both directions of the chosen unitor keep the specifically named leaf. -/
private theorem unit_supported (name : Bool) :
    ComparisonSupported (unitComparison name) (keep name) (keep name) where
  operation op _ := by cases op <;> rename_i e <;> exact nomatch e
  relation r _ := by
    cases r
    simpa only [unitComparison, withLeaf_support] using
      And.intro (required_supported name) (required_supported name)
  partialDomain e _ := nomatch e

/-- Both directions of the chosen compositor keep the specifically named leaf. -/
private theorem composite_supported (name : Bool) :
    ComparisonSupported (compositeComparison name) (keep name) (keep name) where
  operation op _ := by cases op <;> rename_i e <;> exact nomatch e
  relation r _ := by
    cases r
    simpa only [compositeComparison, withLeaf_support] using
      And.intro (required_supported name) (required_supported name)
  partialDomain e _ := nomatch e

/-- The unit and compositor are fixed separately at the same actual representative. -/
def choices (unitLaw compLaw : Bool) : ChosenInterpretations (Discrete Unit) where
  presentation _ := presentation
  rep _ := representative
  unit _ := unitComparison unitLaw
  composition _ _ := compositeComparison compLaw
  identificationIndex := Empty
  identificationSource a := nomatch a
  identificationTarget a := nomatch a
  identificationLeft a := nomatch a
  identificationRight a := nomatch a
  identification a := nomatch a

/-- Retaining the chosen leaves closes the family. Changing only the unit or compositor
leaf breaks closure, while the underlying representative and statements stay the same. -/
theorem closed_detects_unit_and_composition :
    (choices false false).Closed (fun _ => keep false) ∧
      ¬ (choices true false).Closed (fun _ => keep false) ∧
      ¬ (choices false true).Closed (fun _ => keep false) := by
  let i : Discrete Unit := ⟨()⟩
  refine ⟨{
    representative := fun _ => representative_supported
    unit := fun _ => unit_supported false
    composition := fun _ _ => composite_supported false
    identificationLeft := fun a => nomatch a
    identificationRight := fun a => nomatch a
    identification := fun a => nomatch a }, ?_, ?_⟩
  · intro closed
    have used := (closed.unit i).relation () (Or.inl rfl)
    apply other_required_unsupported
    simpa only [choices, unitComparison, withLeaf_support] using used.1
  · intro closed
    have used := (closed.composition (𝟙 i) (𝟙 i)).relation () (Or.inl rfl)
    apply other_required_unsupported
    simpa only [choices, compositeComparison, withLeaf_support] using used.1

/-- A specified self-identification still records its independently chosen required Law leaf. -/
def selfComparison (name : Bool) : ComparisonWitness representative representative where
  sorts := rfl
  operation op := by cases op <;> rename_i e <;> exact nomatch e
  relation r := by
    cases r
    exact ⟨withLeaf rfl rfl name, withLeaf rfl rfl name⟩
  partialDomain e := nomatch e

/-- Both original directions of the specified identification retain the chosen leaf. -/
private theorem self_supported (name : Bool) :
    ComparisonSupported (selfComparison name) (keep name) (keep name) where
  operation op _ := by cases op <;> rename_i e <;> exact nomatch e
  relation r _ := by
    cases r
    simpa only [selfComparison, withLeaf_support] using
      And.intro (required_supported name) (required_supported name)
  partialDomain e _ := nomatch e

/-- A nonempty declared identification family has independently fixed source, target and trees. -/
def choicesWithIdentification (name : Bool) : ChosenInterpretations (Discrete Unit) where
  presentation _ := presentation
  rep _ := representative
  unit _ := unitComparison false
  composition _ _ := compositeComparison false
  identificationIndex := Unit
  identificationSource _ := ⟨()⟩
  identificationTarget _ := ⟨()⟩
  identificationLeft _ := representative
  identificationRight _ := representative
  identification _ := selfComparison name

/-- Changing only a declared identification's leaf breaks closure, despite unchanged
representatives, unit trees, composition trees, endpoints and written statements. -/
theorem closed_detects_declared_identification :
    (choicesWithIdentification false).Closed (fun _ => keep false) ∧
      ¬ (choicesWithIdentification true).Closed (fun _ => keep false) := by
  refine ⟨{
    representative := fun _ => representative_supported
    unit := fun _ => unit_supported false
    composition := fun _ _ => composite_supported false
    identificationLeft := fun _ => representative_supported
    identificationRight := fun _ => representative_supported
    identification := fun _ => self_supported false }, ?_⟩
  intro closed
  have used := (closed.identification ()).relation () (Or.inl rfl)
  apply other_required_unsupported
  simpa only [choicesWithIdentification, selfComparison, withLeaf_support] using used.1

/-- The same witness supplies a real object of the existing full model category. -/
def trueModel : Model presentation.theory where
  obj := {
    carrier e := nomatch e
    total e := nomatch e
    relation _ := Set.univ
    partialDomain e := nomatch e
    partialValue e := nomatch e
    quantity e := nomatch e }
  property _ _ input := input

/-- The selected representative acts on the actual Part I model by the existing pullback. -/
def trueSelectedModel : Model (Selected.theory (keep false)) where
  obj := {
    carrier e := nomatch e.val
    total e := nomatch e.val
    relation _ := Set.univ
    partialDomain e := nomatch e.val
    partialValue e := nomatch e.val
    quantity e := nomatch e.val }
  property _ _ input := input

/-- The supported representative acts on the actual selected model by Part I pullback. -/
noncomputable def restrictedTrueModel :
    Model (Selected.theory (keep false)) :=
  representative_supported.restrictedInterpretation.pullback.obj trueSelectedModel

end ChosenExamples
end SHIGURE.SemanticChanges.SetTheory
