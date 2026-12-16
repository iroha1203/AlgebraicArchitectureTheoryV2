import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverEquivalence
import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence

/-!
# Tensor relations and partial operations of Setting 10.1

## Implementation notes

A relation or partial domain is a quasi-coherent submodule of the
ordered tensor of the inputs. We use two extra sorts per declaration,
the domain and an identified copy of this tensor. The comparison from
the tensor to its copy is an isomorphism. The domain maps monically to
that copy. This makes both maps and the operation on the domain total
primitives for the comparison functor of Theorem 10.3. The isomorphism
is essential because a tensor input is not itself an output sort.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u

/-- A single index for each relation or domain of a partial operation. -/
abbrev Slot (sig : Signature.{u}) := sig.Rel ⊕ sig.Partial

/-- Keep the ordered inputs, including repetitions and the empty list. -/
def inputs (sig : Signature.{u}) : Slot sig → List sig.SortType :=
  Sum.elim sig.relInputs (fun p => (sig.partialArity p).inputs)

/-- Original sorts, copies of input tensors, and domains. -/
abbrev Sorts (sig : Signature.{u}) := sig.SortType ⊕ (Slot sig ⊕ Slot sig)

/-- Total symbols, identifications of input tensors, inclusions, and
values of partial operations on their respective domains. -/
abbrev Symbols (sig : Signature.{u}) :=
  sig.Total ⊕ (Slot sig ⊕ (Slot sig ⊕ sig.Partial))

/-- The total signature used to present the partial structure. -/
def expanded (sig : Signature.{u}) : Signature.{u} where
  SortType := Sorts sig
  Total := Symbols sig
  Quantity := sig.Quantity
  Rel := PEmpty
  Partial := PEmpty
  totalArity
    | .inl o => ⟨(sig.totalArity o).inputs.map Sum.inl, .inl (sig.totalArity o).output⟩
    | .inr (.inl d) => ⟨(inputs sig d).map Sum.inl, .inr (.inl d)⟩
    | .inr (.inr (.inl d)) => ⟨[.inr (.inr d)], .inr (.inl d)⟩
    | .inr (.inr (.inr p)) => ⟨[.inr (.inr (.inr p))], .inl (sig.partialArity p).output⟩
  quantityArity q := ⟨(sig.quantityArity q).inputs.map Sum.inl, .inl (sig.quantityArity q).output⟩
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim

/-- The ambient comparison uses quasi-coherent modules at every sort. -/
abbrev Presentation (X : Scheme.{u}) (sig : Signature.{u}) :=
  QuasiCoherentSchemeTensorStructure X (expanded sig)

variable {X : Scheme.{u}} {sig : Signature.{u}} (A : Presentation X sig)

/-- Read the original carrier at a sort. -/
abbrev carrier (s : sig.SortType) : X.Modules := A.obj.carrier (Sum.inl s)

/-- The auxiliary sort which receives the comparison isomorphism. -/
abbrev ambient (d : Slot sig) : X.Modules := A.obj.carrier (Sum.inr (Sum.inl d))

/-- The actual quasi-coherent module of the relation or domain. -/
abbrev domain (d : Slot sig) : X.Modules := A.obj.carrier (Sum.inr (Sum.inr d))

/-- A comparison from the finite tensor of original inputs. -/
def frame (d : Slot sig) : tensorModules (carrier A) (inputs sig d) ⟶ ambient A d :=
  (tensorModulesReindexIso Sum.inl A.obj.carrier (inputs sig d)).hom ≫
    A.obj.total (Sum.inr (Sum.inl d))

/-- Read the unary inclusion using the right unit of the sheaf tensor. -/
def embed (d : Slot sig) : domain A d ⟶ ambient A d :=
  (tensorModuleRightUnit (domain A d)).inv ≫ A.obj.total (Sum.inr (Sum.inr (Sum.inl d)))

/-- A partial operation has just the given domain as its source. -/
def value (p : sig.Partial) : domain A (.inr p) ⟶ carrier A (sig.partialArity p).output :=
  (tensorModuleRightUnit (domain A (.inr p))).inv ≫
    A.obj.total (Sum.inr (Sum.inr (Sum.inr p)))

/-- The two conditions making the presentation a family of actual submodules. -/
def valid (sig : Signature.{u}) (X : Scheme.{u}) : ObjectProperty (Presentation X sig) :=
  fun B => ∀ d, IsIso (frame B d) ∧ Mono (embed B d)

/-- The full subcategory keeps all structure-preserving arrows. -/
abbrev Model (X : Scheme.{u}) (sig : Signature.{u}) := (valid sig X).FullSubcategory

/-- The actual inclusion into the input tensor of Construction 4.8. -/
def inclusion (B : Model X sig) (d : Slot sig) :
    domain B.obj d ⟶ tensorModules (carrier B.obj) (inputs sig d) := by
  letI := (B.property d).1
  exact embed B.obj d ≫ inv (frame B.obj d)

/-- The presentation gives a genuine subobject, without a choice of splitting. -/
instance inclusion_mono (B : Model X sig) (d : Slot sig) : Mono (inclusion B d) := by
  letI := (B.property d).1
  letI := (B.property d).2
  unfold inclusion
  infer_instance

end SHIGURE.TensorDomains
