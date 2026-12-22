import Formal.SHIGURE.Part7.LocalReconstruction.GeometryClassMaps
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedFragments

/-! # Finite input fragments for composition on local classes (Example 22.2b)

## Implementation notes

A class has a well-defined principal comparison because only the auxiliary
choices were quotiented out. Query its component graphs at the recovered
endpoints. This works for arbitrary objects of each table category, even
when no representative of an input class is specified. The presentation
parameter allows both the basic signed format and the enlarged format
with separate actual-action entries to use the same statement.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

variable {L : Type u} {m : Mode} {glue diagrams : Bool}

local notation "Q" => SignedRecord.choices m glue diagrams L

/-- All queries at the two original endpoint records. -/
abbrev At (X Y : SignedRecord.{u,v} m glue diagrams L) := SignedQuery X.record.basic.names Y.record.basic.names m

/-- Transfer the two endpoint names, keeping the direction of every query. -/
def pull {X Y A B : SignedRecord.{u,v} m glue diagrams L}
    (h : A = X) (k : B = Y) : At X Y ≃ At A B :=
  Equiv.cast (congrArg₂ At h.symm k.symm)

/-- Reading an endpoint-transported comparison at the transported address
does not change the bit. -/
theorem pull_answer {X Y A B : SignedRecord.{u,v} m glue diagrams L}
    (h : A = X) (k : B = Y) (f : X ⟶ Y) (q : At X Y) :
    answer (eqToHom h ≫ f ≫ eqToHom k.symm) (pull h k q) ↔ answer f q := by
  subst A B
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable (P : TablePresentation (SignedRecord.{u,v} m glue diagrams L))
  {X Y Z : P.Object}

/-- One query on an actual class in the local quotient. -/
def onClass (a : ((Q).tables P).Arrows X Y) : At (P.realize X) (P.realize Y) → Prop :=
  answer ((Q).principal P X Y a)

/-- Querying a class of given tables uses precisely their principal entries,
with no reference to the chosen invariant identifications. -/
theorem onClass_mk (a : ((Q).tables P).Representative X Y) :
    onClass P (X := X) (Y := Y) (Quotient.mk (((Q).tables P).same X Y) a) =
      answer ((P.comparisons X Y).assemble a.1) := rfl

/-- The bits even distinguish arbitrary classes with the same local endpoints. -/
theorem onClass_injective : Function.Injective (onClass P (X := X) (Y := Y)) :=
  fun _ _ h => ((Q).principal P X Y).injective (answer_injective h)

/-- Recover the value of each original query through the Hom correspondence (22.2). -/
theorem onClass_read {A B : SignedRecord.{u,v} m glue diagrams L} (f : A ⟶ B) (q : At A B) :
    onClass P (X := P.read A) (Y := P.read B) ((Q).classEquiv P A B f)
      (pull (P.realize_read A) (P.realize_read B) q) ↔ answer f q := by
  change answer ((Q).principal P _ _ ((Q).classEquiv P A B f)) _ ↔ _
  rw [ChoiceTables.principal_eq, ChoiceTables.assemble_read_class]
  exact pull_answer _ _ _ _

/-- The local identity class evaluates by the two diagonal relations. -/
theorem onClass_identity (X : P.Object) :
    onClass P (X := X) (Y := X) (((Q).tables P).identity X) = evaluate Eq Eq := by
  change answer ((Q).principal P X X _) = _
  rw [ChoiceTables.principal_identity, identity]

/-- Both variances of relational composition (22.1), with all action bits,
for multiplication of the actual quotient classes. -/
theorem onClass_multiply (a : ((Q).tables P).Arrows X Y) (b : ((Q).tables P).Arrows Y Z) :
    onClass P (((Q).tables P).multiply a b) = evaluate
      (fun x z => ∃ y, onClass P a (.forward x y) ∧ onClass P b (.forward y z))
      (fun z x => ∃ y, onClass P b (.reverse z y) ∧ onClass P a (.reverse y x)) := by
  change answer ((Q).principal P X Z _) = _
  rw [ChoiceTables.principal_multiply]
  exact comp _ _

/-- Construction 22.1 on the joint set of comparison queries. The names of
both directions are retained even on mixed finite sets. -/
def jointTables (a : ((Q).tables P).Arrows X Y) :
    Tables (fun _ : At (P.realize X) (P.realize Y) => Prop) :=
  Tables.read (onClass P a)

/-- Every entry is computed from the actual principal graph tables.
No representative of the auxiliary class needs to be chosen. -/
theorem jointTables_entry (a : ((Q).tables P).Arrows X Y)
    (S : Finset (At (P.realize X) (P.realize Y))) (q) (h : q ∈ S) :
    (jointTables P a).entry S q h ↔
      answer ((P.comparisons X Y).assemble (((Q).tables P).erase X Y a)) q := Iff.rfl

/-- The local quotient fragment on an arbitrary finite set of queries. -/
def localFragment (a : ((Q).tables P).Arrows X Y) (S : Finset (At (P.realize X) (P.realize Y))) :
    ↥S → Prop :=
  fun q => (jointTables P a).entry S q.val q.property

/-- Local fragments are recovered by the same finite questions after assembly. -/
theorem localFragment_eq (a : ((Q).tables P).Arrows X Y)
    (S : Finset (At (P.realize X) (P.realize Y))) :
    localFragment P a S = fragment ((Q).principal P X Y a) S := rfl

/-- For each actual pair of local classes and each finite output set, fix
only finitely many answers of each input. Every other pair with these
answers has the very same output on the requested set, in either mode. -/
theorem local_finite_support (a : ((Q).tables P).Arrows X Y) (b : ((Q).tables P).Arrows Y Z)
    (S : Finset (At (P.realize X) (P.realize Z))) :
    ∃ (D : Finset (At (P.realize X) (P.realize Y)))
      (E : Finset (At (P.realize Y) (P.realize Z))),
    ∀ (a' : ((Q).tables P).Arrows X Y) (b' : ((Q).tables P).Arrows Y Z),
      localFragment P a D = localFragment P a' D →
      localFragment P b E = localFragment P b' E →
      localFragment P (((Q).tables P).multiply a b) S =
        localFragment P (((Q).tables P).multiply a' b') S := by
  obtain ⟨D, E, h⟩ := finite_support ((Q).principal P X Y a) ((Q).principal P Y Z b) S
  refine ⟨D, E, fun a' b' ha hb => ?_⟩
  rw [localFragment_eq, localFragment_eq, ChoiceTables.principal_multiply,
    ChoiceTables.principal_multiply]
  exact h ((Q).principal P X Y a') ((Q).principal P Y Z b') ha hb

end SHIGURE.Reconstruction.Geometry.SignedQuery
