import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphMaps
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExpressions
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingLaws
import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics

/-! # Reconstruction of models of written tensor equations (Theorem 22.2a)

## Implementation notes

We impose each Law on the local evaluation at every vector. Asking for
an isomorphism to the tables of a semantic model would require a witness
in the input. The comparison with the Chapter 7 presentation instead
follows by induction on the left and right expressions. Full subcategories
preserve every comparison, even if some sort map has a kernel.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (P : Presentation k)
    (R : Type u) [CommRing R] [Algebra k R]

/-- Each named Law is checked after interpreting its scalar coefficients in the test ring. -/
def conditions : ObjectProperty (Object R P.signature) := fun A =>
  ∀ l, A.Satisfies ((P.law l).mapScalars (algebraMap k R))

/-- The independently tested models and all their graph morphisms. -/
abbrev Models := (conditions P R).FullSubcategory

/-- Local satisfaction is equivalent to the Chapter 7 model property at any coefficient. -/
theorem conditions_iff (A : Object R P.signature) :
    conditions P R A ↔ modelsProperty P R A.assemble :=
  forall_congr' fun l => A.satisfies_iff ((P.law l).mapScalars (algebraMap k R))

/-- Assembly of all objects and maps satisfying the written Laws. -/
def assembly : Models P R ⥤ SemanticChanges.TensorTheory.Models P R :=
  ReadingFunctor.restrict (A := Object.assembly R P.signature) (P := conditions P R)
    (Q := modelsProperty P R) (conditions_iff P R)

/-- Assembly leaves the sort graphs, including their noninvertible maps, unchanged on points. -/
theorem assembly_apply {X Y : Models P R} (f : X ⟶ Y)
    (s : P.signature.SortType) (x : (X.obj.carrier s).carrier) :
    ((assembly P R).map f).hom.onSort s x = FunctionGraph.value (f.hom.onSort s).val x := rfl

/-- The inverse functors reconstruct tensor models of every presentation. -/
def modelIso : Cat.of (SemanticChanges.TensorTheory.Models P R) ≅ Cat.of (Models P R) :=
  ReadingFunctor.restrictIso (A := Object.assembly R P.signature) (P := conditions P R)
    (Q := modelsProperty P R) (conditions_iff P R) Object.read Object.assemble_read
    (Object.fullyFaithful R P.signature) Object.read_assemble

/-- Reading on Law models uses exactly the prescribed component tables. -/
def reading : SemanticChanges.TensorTheory.Models P R ⥤ Models P R :=
  (modelIso P R).hom.toFunctor

/-- The native object is read by restricting its original operation and quantity graphs. -/
theorem reading_obj (A : SemanticChanges.TensorTheory.Models P R) :
    ((reading P R).obj A).obj = Object.read A.obj := rfl

/-- The full native functor returns on objects and on arrows. -/
theorem reading_assembly : reading P R ⋙ assembly P R = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P R).hom_inv_id

/-- The full local functor returns on objects and on arrows. -/
theorem assembly_reading : assembly P R ⋙ reading P R = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P R).inv_hom_id

end SHIGURE.Reconstruction.TensorGraphs
