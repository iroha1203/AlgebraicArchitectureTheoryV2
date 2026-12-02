import Formal.SHIGURE.Part3.SemanticChanges.ActualPrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.NativeCartesianTermProbes
import Formal.SHIGURE.Part3.SemanticChanges.GenuineProgramDenotationExamples

/-!
# Native interpretation of every supported positive formula

On the Cartesian mode the typed renamings and bound projections are actual
maps of assignments. Factorization of a function through an arbitrary
subobject of a type is equivalent to membership of every value in its
range. This computes the categorical images and bounds used by the
generic judgment, including on noncanonical representatives of subobjects.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ActualPrimitivePredicate

variable {T : Theory.{u}} (B : Model T)

private theorem apply_at {X Y : Type u} {f g : X ⟶ Y} (e : f = g) (x : X) : f x = g x :=
  congrArg (fun k : X ⟶ Y => k x) e

private theorem factors_range {X Z : Type u} (f : Z ⟶ X) (m : MonoOver X) :
    Factors f m ↔ ∀ z, f z ∈ Set.range m.arrow := by
  constructor
  · rintro ⟨k, hk⟩ z
    exact ⟨k z, apply_at hk z⟩
  · intro hf
    classical
    exact ⟨↾fun z => (hf z).choose, ConcreteCategory.hom_ext (C := Type u) _ _ (fun z => (hf z).choose_spec)⟩

private theorem factors_predicate {X Z : Type u} (f : Z ⟶ X) (p : Set X) :
    Factors f (predicateMono p) ↔ ∀ z, f z ∈ p := by
  constructor
  · rintro ⟨k, hk⟩ z
    have eq : (k z).val = f z := apply_at hk z
    rw [← eq]
    exact (k z).property
  · intro hf
    exact ⟨↾fun z => ⟨f z, hf z⟩, rfl⟩

private theorem below_predicate {X : Type u} (m : MonoOver X) (p : Set X) :
    Below m (predicateMono p) ↔ ∀ z : m.obj.left, m.arrow z ∈ p :=
  factors_predicate _ _

private theorem predicate_below {X : Type u} (p : Set X) (m : MonoOver X) :
    Below (predicateMono p) m ↔ ∀ x ∈ p, x ∈ Set.range m.arrow := by
  rw [Below, factors_range]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h z => h z.val z.property⟩

private abbrev assign (Γ : List T.signature.SortType) := Assignment B.obj.carrier Γ

private def variableMap {Γ Δ : List T.signature.SortType} (ρ : Renaming Δ Γ) :
    assign B Γ ⟶ assign B Δ := ↾fun x => x.pull (@ρ)

private def readVariable {Γ : List T.signature.SortType} {s : T.signature.SortType} (i : Var Γ s) :
    assign B Γ ⟶ B.obj.carrier s := ↾fun x => x i

private theorem reindexes_variables {Γ Δ : List T.signature.SortType} (ρ : Renaming Δ Γ) :
    Reindexes (programInputPoints T) B (@ρ) (variableMap B (@ρ)) := by
  intro P x
  rfl

private theorem reads_variable {Γ : List T.signature.SortType} {s : T.signature.SortType} (i : Var Γ s) :
    Reads (programInputPoints T) B i (readVariable B i) := by
  intro P x
  rfl

private theorem operation_iff (op : Operation T.signature) {Z : Type u}
    (x : Z ⟶ assign B op.arity.inputs) (y : Z ⟶ B.obj.carrier op.arity.output) :
    operation (r := rule T) B op x y ↔ ∀ z, B.obj.Graph op (x z) (y z) := by
  cases op with
  | total f =>
    simp only [Structure.graph_total_iff]
    exact ⟨fun h z => apply_at h z,
      fun h => ConcreteCategory.hom_ext (C := Type u) _ _ h⟩
  | quantity q =>
    simp only [Structure.graph_quantity_iff]
    exact ⟨fun h z => apply_at h z,
      fun h => ConcreteCategory.hom_ext (C := Type u) _ _ h⟩
  | partialOp p =>
    constructor
    · rintro ⟨k, hk, hv⟩ z
      have he : (k z).val = x z := apply_at hk z
      have hd : x z ∈ B.obj.partialDomain p := he ▸ (k z).property
      have eq : (k z) = (⟨x z,hd⟩ : B.obj.partialDomain p) := Subtype.ext he
      exact (B.obj.graph_partial_iff p _ _).2 ⟨hd, (congrArg (B.obj.partialValue p) eq.symm).trans (apply_at hv z)⟩
    · intro hg
      let domain (z : Z) := ((B.obj.graph_partial_iff p _ _).1 (hg z)).choose
      exact ⟨↾fun z => ⟨x z, domain z⟩, rfl, ConcreteCategory.hom_ext (C := Type u) _ _
        (fun z => ((B.obj.graph_partial_iff p _ _).1 (hg z)).choose_spec)⟩

private theorem native_atom {Γ} (a : Atomic T.signature Γ) :
    AtomicLocus (programInputPoints T) B a (predicateMono {x | a.Holds B.obj x}) := by
  cases a with
  | eq i j =>
    refine ⟨readVariable B i, readVariable B j, reads_variable B i, reads_variable B j, ?_⟩
    intro Z z
    rw [factors_predicate]
    exact ⟨fun h => ConcreteCategory.hom_ext (C := Type u) _ _ h, fun h v => apply_at h v⟩
  | rel s ρ =>
    refine ⟨variableMap B (@ρ), reindexes_variables B (@ρ), ?_⟩
    intro Z z
    exact (factors_predicate z _).trans
      (factors_predicate (z ≫ variableMap B (@ρ)) (B.obj.relation s)).symm
  | domain p ρ =>
    refine ⟨variableMap B (@ρ), reindexes_variables B (@ρ), ?_⟩
    intro Z z
    exact (factors_predicate z _).trans
      (factors_predicate (z ≫ variableMap B (@ρ)) (B.obj.partialDomain p)).symm
  | graph op ρ y =>
    refine ⟨variableMap B (@ρ), readVariable B y, reindexes_variables B (@ρ), reads_variable B y, ?_⟩
    intro Z z
    exact (factors_predicate _ _).trans (operation_iff B op _ _).symm

private theorem native_image {Γ s} (φ : Formula T.signature (s :: Γ)) :
    ExistentialImage (programInputPoints T) B (predicateMono {x | φ.Holds B.obj x})
      (predicateMono {x | φ.ex.Holds B.obj x}) := by
  refine ⟨variableMap B (fun i => Var.there i), reindexes_variables B _, ?_⟩
  intro m
  rw [predicate_below, factors_range]
  constructor
  · intro h x
    apply h x.val.tail
    exact ⟨x.val.head, by simpa only [Assignment.cons_head_tail] using x.property⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := hx
    exact h ⟨Assignment.cons y x, hy⟩

/-- The actual predicate representing a native positive formula satisfies
the rule judgment at every constructor of that very formula. -/
theorem programPredicateDenotes {Γ} (φ : Formula T.signature Γ) :
    Denotes (programInputPoints T) B φ (predicateMono {x | φ.Holds B.obj x}) := by
  induction φ with
  | atom a => exact .atom a (native_atom B a)
  | truth => exact .truth (fun m => (below_predicate m _).2 (fun _ => True.intro))
  | falsehood =>
    exact .falsehood (fun m => (predicate_below _ m).2 (fun _ hx => False.elim hx))
  | conj p q hp hq =>
    refine .conj hp hq ((below_predicate _ _).2 (fun x => x.property.1))
      ((below_predicate _ _).2 (fun x => x.property.2)) ?_
    intro m h k
    exact (below_predicate m _).2 (fun z =>
      ⟨(below_predicate m _).1 h z, (below_predicate m _).1 k z⟩)
  | disj p q hp hq =>
    refine .disj hp hq ((below_predicate _ _).2 (fun x => Or.inl x.property))
      ((below_predicate _ _).2 (fun x => Or.inr x.property)) ?_
    intro m h k
    exact (predicate_below _ m).2 (fun x hx => hx.elim
      (fun a => (predicate_below _ m).1 h x a) (fun b => (predicate_below _ m).1 k x b))
  | ex p hp => exact .ex hp (native_image B p)

private def FirstConjunct {Γ} (φ : Formula T.signature Γ) (m : MonoOver (assign B Γ)) : Prop :=
  match φ with
  | .conj l _ => ∃ p, Denotes (programInputPoints T) B l p ∧ Below m p
  | _ => True

private theorem first_conjunct {Γ : List T.signature.SortType} {φ : Formula T.signature Γ}
    {m : MonoOver (((rule T).input Γ).obj ((rule T).carrier B))}
    (d : Denotes (programInputPoints T) B φ m) : FirstConjunct B φ m := by
  cases d with
  | conj left _ first _ _ => exact ⟨_, left, first⟩
  | _ => exact True.intro

private def RelationMembership {Γ} (φ : Formula T.signature Γ) (p : MonoOver (assign B Γ)) : Prop :=
  match φ with
  | .atom (.rel s vars) => ∀ z : p.obj.left, (p.arrow z).pull (@vars) ∈ B.obj.relation s
  | _ => True

private theorem relation_membership {Γ : List T.signature.SortType} {φ : Formula T.signature Γ}
    {m : MonoOver (((rule T).input Γ).obj ((rule T).carrier B))}
    (d : Denotes (programInputPoints T) B φ m) : RelationMembership B φ m := by
  cases d with
  | namedRelation s =>
    intro z
    simpa only [Assignment.pull_id] using z.property
  | atom a h =>
    cases a with
    | rel s vars =>
      obtain ⟨g,hg,hi⟩ := h
      have eq := reindexes_unique (programInputPoints T) B (@vars) hg (reindexes_variables B (@vars))
      subst g
      have hf := (hi _ _).1 (show Factors _ _ from ⟨𝟙 _, Category.id_comp _⟩)
      exact (factors_predicate _ _).1 hf
    | _ => exact True.intro
  | _ => exact True.intro

/-- Replacing the duplicate of an empty relation by the full subobject
fails the genuine judgment on the same singleton model. -/
theorem duplicate_not_full_actual :
    let E := GenuineProgramExample.emptyUnary
    let B : Model FixedRelationRepresentativeExample.presentation.theory := ⟨E, fun l => nomatch l.val⟩
    ¬ Denotes (programInputPoints _) B (FixedRelationRepresentativeExample.duplicate.translation.relation ())
      (predicateMono (Set.univ : Set (Assignment E.carrier [()]))) := by
  dsimp only
  intro hd
  change Denotes _ _ ((FixedRelationRepresentativeExample.atomR ()).conj
    (FixedRelationRepresentativeExample.atomR ())) _ at hd
  rw [FixedRelationRepresentativeExample.atomR_eq] at hd
  obtain ⟨p, hl, k, _⟩ := first_conjunct _ hd
  let a : Assignment GenuineProgramExample.emptyUnary.carrier [()] := .cons () .empty
  exact relation_membership _ hl (k ⟨a, Set.mem_univ _⟩)

end SHIGURE.SemanticChanges.NativeCartesian
