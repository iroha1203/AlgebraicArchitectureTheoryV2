import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelUniqueness
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelCoordinates
import Formal.SHIGURE.Part6.ObservationSufficiency.Sections

/-!
# Typed public words as queries of Construction 20.1

Each linear system gives a structure whose states are sections of the
actual carrier sheaves. Taking the input of a standard generator gives
a section of the state functor. Its selected readout is precisely the
matrix entry in Corollary 20.17.

## Implementation notes

The sort and operation names are preserved in the signature. Passing to
a structure keeps the original operation word, with a separate proof
that every requested evaluation belongs to its graph domain.
-/

namespace SHIGURE.MinimalScheme.QueryPath

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Minimal SHIGURE.SchemeDescent

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}} {p q : S → ℕ}

/-- Regard each typed operation name of Setting 23.7 as a unary total symbol. -/
def signature (Op : S → S → Type u) : Signature.{u} where
  SortType := S
  Total := Σ s t : S, Op s t
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity e := ⟨[e.1], e.2.1⟩
  relInputs e := nomatch e
  partialArity e := nomatch e
  quantityArity e := nomatch e

/-- The states of the Part 1 structure are the actual global sections. -/
def model (A : LinearSystem X Op p q) : Structure (signature Op) where
  carrier s := (A.carrier s).val.obj (op ⊤)
  total e x := (A.operation e.2.2).val.app (op ⊤) (x .here)
  relation e := nomatch e
  partialDomain e := nomatch e
  partialValue e := nomatch e
  quantity e := nomatch e

/-- A map of linear systems transports the global states and commutes
with every operation on the given signature. -/
def modelMap {A B : LinearSystem X Op p q} (f : A ⟶ B) :
    StructureMap (model A) (model B) where
  onSort s := (f.onSort s).val.app (op ⊤)
  total_comm e x :=
    congrArg (fun z => z.val.app (op ⊤) (x .here)) (f.operation_comm e.2.2)
  relation_mem e := nomatch e
  partial_mem e := nomatch e
  partial_comm e := nomatch e
  quantity_comm e := nomatch e

/-- The family for Construction 20.1 allows all maps of systems. -/
def family (X : Scheme.{u}) (Op : S → S → Type u) (p q : S → ℕ) :
    LinearSystem X Op p q ⥤ Structure (signature Op) where
  obj := model
  map f := modelMap f
  map_id _ := StructureMap.ext fun _ _ => rfl
  map_comp _ _ := StructureMap.ext fun _ _ => rfl

/-- Translate a typed path to its original sequence of unary symbols. -/
def word {s t : S} (w : Word Op s t) : OperationWord (signature Op) s t := by
  induction w with
  | nil => exact OperationWord.nil
  | @snoc j k _ e ih => exact ih.snoc (.total ⟨j, k, e⟩) rfl

/-- Evaluation in the original sheaf gives an actual graph derivation of
the translated word, including when the word is empty. -/
theorem evaluates (A : LinearSystem X Op p q) {s t : S} (w : Word Op s t)
    (x : (A.carrier s).val.obj (op ⊤)) :
    (word w).Evaluates (model A) x ((evaluate A w).val.app (op ⊤) x) := by
  induction w with
  | nil => exact (OperationWord.evaluates_nil_iff _ _ _).mpr rfl
  | @snoc j k w e ih =>
    apply (OperationWord.evaluates_snoc_iff (word w) (.total ⟨j, k, e⟩) rfl _ _ _).mpr
    exact ⟨_, ih, ((model A).graph_total_iff _ _ _).mpr rfl⟩

/-- The designated state is the image of the standard input generator
under the primitive input of the given system. -/
def inputState (X : Scheme.{u}) (Op : S → S → Type u) (q : S → ℕ) (s : S)
    (i : Fin (p s)) : (Query.states (family X Op p q) s).sections := by
  let v := (freeModuleSheafSectionsEquiv X ⊤ (p s)).symm (Pi.single i 1)
  refine ⟨fun A => (A.input s).val.app (op ⊤) v, ?_⟩
  intro A B f
  exact congrArg (fun z => z.val.app (op ⊤) v) (f.input_comm s)

/-- Read the specified coordinate of the primitive observation. -/
def output (t : S) (j : Fin (q t)) (A : LinearSystem X Op p q)
    (y : (model A).carrier t) : Γ(X, ⊤) :=
  freeModuleSheafSectionsEquiv X ⊤ (q t) ((A.observe t).val.app (op ⊤) y) j

/-- The terminal observation is invariant under every map of the family. -/
theorem output_comm (t : S) (j : Fin (q t)) {A B : LinearSystem X Op p q} (f : A ⟶ B)
    (y : (model A).carrier t) :
    output t j B ((Query.states (family X Op p q) t).map f y) = output t j A y :=
  congrArg (fun z => freeModuleSheafSectionsEquiv X ⊤ (q t) (z.val.app (op ⊤) y) j)
    (f.observe_comm t)

/-- The query of Corollary 20.17, constructed by the actual fixed-value
word query of Construction 20.1. -/
def reading (X : Scheme.{u}) {s t : S} (w : Word Op s t) (i : Fin (p s)) (j : Fin (q t)) :
    ((Functor.const (LinearSystem X Op p q)).obj ↑(X.presheaf.obj (op ⊤))).sections :=
  Query.wordQuery (A := family X Op p q) (word w) (inputState X Op q s i)
    (fun A => ((word w).mem_domain_iff _ _).mpr ⟨_, evaluates A w _⟩)
    (output t j) (fun f => output_comm t j f)

/-- Equation (20.1) is the named coordinate of the public map. -/
theorem reading_eq {s t : S} (w : Word Op s t) (i : Fin (p s)) (j : Fin (q t))
    (A : LinearSystem X Op p q) :
    (reading X w i j).val A = portMatrix (publicWord A w) ⊤ j i := by
  rw [reading, Query.wordQuery_apply]
  exact Query.readWord_eq _ (evaluates A w _)

end

open AlgebraicGeometry CategoryTheory SHIGURE.Minimal RankOneHankel Examples

/-- On the integer line changing coordinates preserves the one-letter
query. Killing the state changes its value from one to zero. -/
theorem integer_query_test :
    let w : Word Loop () () := .snoc (.nil ()) ()
    let r := reading (p := fun _ => 1) (q := fun _ => 1) integerScheme w 0 0
    r.val signed.obj = r.val fixed.obj ∧ r.val fixed.obj = (1 : Γ(integerScheme, ⊤)) ∧
      r.val killed.obj = (0 : Γ(integerScheme, ⊤)) := by
  let w : Word Loop () () := .snoc (.nil ()) ()
  let r := reading (p := fun _ => 1) (q := fun _ => 1) integerScheme w 0 0
  obtain ⟨φ⟩ := signed_publicTable.2.1
  refine ⟨r.property φ.hom.hom, ?_, ?_⟩
  · rw [reading_eq]
    let e := freeModuleSheafSectionsEquiv integerScheme ⊤ 1
    change e (e.symm (Pi.single 0 1)) 0 = 1
    rw [e.apply_symm_apply, Pi.single_eq_same]
  · rw [reading_eq]
    let e := freeModuleSheafSectionsEquiv integerScheme ⊤ 1
    change e 0 0 = 0
    rw [map_zero]
    rfl


end SHIGURE.MinimalScheme.QueryPath
