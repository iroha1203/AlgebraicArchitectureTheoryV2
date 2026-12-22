import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasFibers
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAlgorithm
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRealization

/-! # Renaming the complete records of Theorem 23.2

## Implementation notes

Each presentation of the carrier names keeps the original theory groupoid and
operation words. Its input consists of inventories and bijections on primitive
sorts and slots. For the independent parameter and witness groupoid, transport
values and conjugate the actual correspondences of `Choice`. Testing a witness
only for existence would lose both its selected value and its automorphisms.

The input procedures need not be invariant under arbitrary permutations.
Evaluate them in their own coordinates by undoing the renaming of each argument.
This also works when two type names denote the same theory interpretation.
-/

universe u v w r s b

namespace SHIGURE.FiniteDetermination.Search.Alias

open CategoryTheory Observation Labeling

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}

/-- Primitive carrier and slot names for each type of Theorem 23.2, before choosing any model. -/
structure Carriers (L : Labeling.{u,v,w} I) where
  /-- The alternate finite inventory for each theory. -/
  input : ∀ i, Inventory (L.theory i)
  /-- The specified sortwise and slot bijections of §23.1. -/
  rename : ∀ i, Alias (L.input i).frame (input i).frame

namespace Carriers

/-- The cardinal of a listed sort counts distinct entries of the input traversal. -/
def size {T : Theory.{u}} (d : Inventory T) (s : T.signature.SortType) : ℕ :=
  letI := d.data.carrierEq s
  letI := (d.data.carrier s).fintype
  Fintype.card (d.frame.carrier s)

/-- Equal sort sizes produce the carrier bijections used in Theorem 23.2.
The remaining data specify the same fixed sorts and the names of the slots. -/
noncomputable def ofCard (input : ∀ i, Inventory (L.theory i))
    (sizes : ∀ i s, size (L.input i) s = size (input i) s)
    (fixed : ∀ i, (L.input i).frame.fixed = (input i).frame.fixed)
    (slots : ∀ i, ((a : (L.input i).frame.Slot) → (L.input i).frame.Value a) ≃
      ((a : (input i).frame.Slot) → (input i).frame.Value a)) : Carriers L where
  input := input
  rename i := {
    sort := fun s => by
      letI := (L.input i).data.carrierEq s
      letI := (input i).data.carrierEq s
      letI := ((L.input i).data.carrier s).fintype
      letI := ((input i).data.carrier s).fintype
      exact Fintype.equivOfCardEq (sizes i s)
    fixed := fixed i
    slots := slots i }

variable (e : Carriers L)

/-- Use exactly the original theory types and their interpretation words at the new names. -/
def labels : Labeling.{u,v,w} I := { L with input := e.input }

/-- The actual tables and all slots are transported at the same theory label. -/
def models (i : I) : (L.input i).Lawful ≃ (e.input i).Lawful :=
  (L.input i).renamed (e.input i) (e.rename i)

/-- Transport a candidate vertex or a designated fixed vertex, retaining its name of type. -/
def node (x : L.Node) : e.labels.Node := ⟨x.index,e.models x.index x.value⟩

/-- The isomorphism at a vertex acts by the chosen carrier bijections from §23.1. -/
noncomputable def iso (x : L.Node) : x.obj ≅ (e.node x).obj :=
  Inventory.renameEndpoint (e.rename x.index) x.value

/-- The state component of a transported vertex is exactly the supplied renaming. -/
theorem iso_action (x : L.Node) (p : x.States) :
    Total.action (e.iso x).hom p = ⟨p.1,(e.rename x.index).sort _ p.2⟩ :=
  Inventory.rename_action _ _ _

/-- Renaming the fixed and candidate vertices independently preserves the actual
theory component of any comparison, including each fixed identification. -/
theorem base (d : Carriers L) (x y : L.Node) (f : x.obj ⟶ y.obj) :
    ((e.iso x).homCongr (d.iso y) f).base = f.base :=
  Inventory.renamed_base (e.rename x.index) (d.rename y.index) x.value y.value f

/-- Every sort renaming used by the proof occurs in the finite traversal of §23.1. -/
theorem sort_mem (i : I) :
    letI := (L.input i).sortEq
    (e.rename i).sort ∈
      (choices (L.input i).data (e.input i).data (L.input i).sorts).values :=
  by
    letI := (L.input i).sortEq
    exact (choices (L.input i).data (e.input i).data (L.input i).sorts).complete _

end Carriers

section Choices

variable {Q : Type u} {Q' : Type v} {W : Q → Type w} {W' : Q' → Type r}
variable (q : Q ≃ Q') (n : ∀ a, W a ≃ W' (q a))

/-- Transport the parameter and selected witness value itself, with its full dependent
set of available names still attached as in the raw search of Theorem 23.2. -/
def choicesEquiv (q : Q ≃ Q') : Choice W ≃ Choice W' where
  toFun x := ⟨q x.value⟩
  invFun x := ⟨q.symm x.value⟩
  left_inv x := congrArg Choice.mk (q.symm_apply_apply x.value)
  right_inv x := congrArg Choice.mk (q.apply_symm_apply x.value)

/-- The record-level witness correspondence is conjugated by the two name
bijections. Their sets of names may depend on the chosen parameter values. -/
def witnessEquiv (x y : Choice W) :
    (x ⟶ y) ≃ (choicesEquiv (W' := W') q x ⟶ choicesEquiv q y) :=
  (n x.value).equivCongr (n y.value)

/-- Read the underlying bijection of a raw witness correspondence in §23.1. -/
def witnessNames {x y : Choice W} (f : x ⟶ y) : W x.value ≃ W y.value := f

/-- The pointwise formula shows where each selected name goes in Theorem 23.2. -/
theorem witness_apply {x y : Choice W} (f : x ⟶ y) (a : W x.value) :
    witnessNames (witnessEquiv q n x y f) (n x.value a) =
      n y.value (witnessNames f a) := by
  change n y.value (witnessNames f ((n x.value).symm (n x.value a))) = _
  rw [Equiv.symm_apply_apply]

/-- Conjugation of witness correspondences preserves the comparison identity. -/
theorem witness_id (x : Choice W) :
    witnessEquiv q n x x (𝟙 x) = 𝟙 (choicesEquiv q x) :=
  Equiv.ext (n x.value).apply_symm_apply

/-- The witness part of every composition row in Theorem 23.2 is preserved. -/
theorem witness_comp {x y z : Choice W} (f : x ⟶ y) (g : y ⟶ z) :
    witnessEquiv q n x z (f ≫ g) = witnessEquiv q n x y f ≫ witnessEquiv q n y z g := by
  apply Equiv.ext
  intro a
  obtain ⟨a,rfl⟩ := (n x.value).surjective a
  change witnessNames (witnessEquiv q n x z (f ≫ g)) (n x.value a) =
    witnessNames (witnessEquiv q n y z g)
      (witnessNames (witnessEquiv q n x y f) (n x.value a))
  rw [witness_apply, witness_apply, witness_apply]
  rfl

end Choices

section Records

variable {A : Type u} [Groupoid.{v} A] {B : Type w} [Groupoid.{r} B]
variable {M : Type s} {N : Type b} (d : Restrictions A B)

/-- Transport the complete accepted record across independently changed primitive
and witness coordinates. The original two tests run on the inverse images. -/
noncomputable def records (e : A ≃ M) (b : B ≃ N) :
    d.Record ≃ {p : M × N // d.objects.valid (e.symm p.1, b.symm p.2)} :=
  (restrictedObjects d e).trans (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl M) b)
    fun x => by
      change d.objects.valid (e.symm x.1,x.2) ↔ d.objects.valid (e.symm x.1,b.symm (b x.2))
      rw [Equiv.symm_apply_apply])

/-- Transport every admissible comparison including its actual witness correspondence.
The three comparison tests receive both original records and both original arrows. -/
noncomputable def comparisons (x y : d.Record)
    (e : (x.data.1 ⟶ y.data.1) ≃ M) (b : (x.data.2 ⟶ y.data.2) ≃ N) :
    (x ⟶ y) ≃ {p : M × N // (d.compare x.data y.data).valid (e.symm p.1, b.symm p.2)} :=
  (restrictedHom d x y e).trans
    (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl M) b) fun f => by
      change (d.compare x.data y.data).valid (e.symm f.1,f.2) ↔
        (d.compare x.data y.data).valid (e.symm f.1,b.symm (b f.2))
      rw [Equiv.symm_apply_apply])

/-- Theorem 23.2 reads the renamed structure and selected parameter directly from the
same accepted record. No additional choice is made when moving the tests. -/
theorem records_val (e : A ≃ M) (b : B ≃ N) (x : d.Record) :
    (records d e b x).val = (e x.data.1,b x.data.2) := rfl

/-- Both components of a recovered Hom are the specified table and witness transports. -/
theorem comparisons_val (x y : d.Record)
    (e : (x.data.1 ⟶ y.data.1) ≃ M) (b : (x.data.2 ⟶ y.data.2) ≃ N) (f : x ⟶ y) :
    (comparisons d x y e b f).val = (e f.val.1,b f.val.2) := rfl

/-- A candidate passes the transported object procedures exactly when the original
two procedures accept it, even if they inspect individual names. -/
theorem tests_iff (e : A ≃ M) (b : B ≃ N) (x : A) (y : B) :
    d.objects.valid (e.symm (e x),b.symm (b y)) ↔ d.objects.valid (x,y) := by
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A surviving comparison cannot acquire or lose any parameter or witness failure
when both of its components are renamed. -/
theorem comparison_tests_iff (x y : d.Record)
    (e : (x.data.1 ⟶ y.data.1) ≃ M) (b : (x.data.2 ⟶ y.data.2) ≃ N)
    (f : x.data.1 ⟶ y.data.1) (g : x.data.2 ⟶ y.data.2) :
    (d.compare x.data y.data).valid (e.symm (e f), b.symm (b g)) ↔
      (d.compare x.data y.data).valid (f,g) := by
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Records

section Output

variable {A : Type u} [Groupoid.{v} A] {M : Type w} {N : Type r}

/-- Find a representative of an arbitrary renamed solution in the original finite output. -/
theorem represented (run : Run A) (e : A ≃ M) (p : M) :
    ∃ x ∈ run.output.objects.values, e x = p :=
  ⟨e.symm p, run.output.objects.complete _,e.apply_symm_apply p⟩

/-- Find an arrow in the executed search for every comparison between two representatives. -/
theorem arrow_mem (run : Run A) {x y : A} (e : (x ⟶ y) ≃ M) (p : M) :
    ∃ f ∈ (run.output.arrows x y).values, e f = p :=
  ⟨e.symm p, (run.output.arrows x y).complete _,e.apply_symm_apply p⟩

/-- Theorem 23.2 recovers the row of the executed composition table at any two
composable comparisons in the alternate coordinates. -/
theorem row_mem (run : Run A) {x y z : A} (e : (x ⟶ y) ≃ M) (b : (y ⟶ z) ≃ N)
    (p : M) (q : N) :
    ⟨x,y,z,e.symm p,b.symm q,e.symm p ≫ b.symm q⟩ ∈ run.output.compositions :=
  run.output.complete _ _

end Output

end SHIGURE.FiniteDetermination.Search.Alias
