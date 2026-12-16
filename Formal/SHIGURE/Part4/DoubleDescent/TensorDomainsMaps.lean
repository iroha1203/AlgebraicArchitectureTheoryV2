import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsArrows

/-! # All structure-preserving morphisms in the tensor mode of Setting 10.1 -/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}} {A B : Model X sig} (h : LinearArrow A B)

/-- On the auxiliary tensor sort the only possible map is the tensor
of the given maps conjugated by the two specified identifications. -/
def ambientMap (d : Slot sig) : ambient A.obj d ⟶ ambient B.obj d := by
  letI := (A.property d).1
  exact inv (frame A.obj d) ≫ tensorModulesMap h.base.hom.onSort (inputs sig d) ≫ frame B.obj d

/-- The ambient map respects the comparison symbol. -/
theorem ambientMap_comm (d : Slot sig) : frame A.obj d ≫ ambientMap h d =
    tensorModulesMap h.base.hom.onSort (inputs sig d) ≫ frame B.obj d := by
  letI := (A.property d).1
  unfold ambientMap
  rw [IsIso.hom_inv_id_assoc]

/-- Use the original carrier and domain maps at their own sorts. -/
def maps : ∀ s : Sorts sig, A.obj.obj.carrier s ⟶ B.obj.obj.carrier s
  | .inl s => h.base.hom.onSort s
  | .inr (.inl d) => ambientMap h d
  | .inr (.inr d) => h.onDomain d

/-- The four types of primitive squares are exactly the preservation
conditions of Setting 10.1 together with the frame equation. -/
private theorem maps_total (o : Symbols sig) :
    A.obj.obj.total o ≫ maps h ((expanded sig).totalArity o).output =
      tensorModulesMap (maps h) ((expanded sig).totalArity o).inputs ≫ B.obj.obj.total o := by
  rcases o with t | (d | (d | p))
  · exact (total_iff (A := A.obj) (B := B.obj) (maps h) t).mpr (h.base.hom.preservesTotal t)
  · exact (frame_iff (A := A.obj) (B := B.obj) (maps h) d).mpr (ambientMap_comm h d)
  · exact (embed_iff (A := A.obj) (B := B.obj) (maps h) d).mpr
      ((domain_square (A := A) (B := B) d (h.onDomain d) _ _
        (ambientMap_comm h d)).mpr (h.comm d))
  · exact (value_iff (A := A.obj) (B := B.obj) (maps h) p).mpr (h.preserves p).symm

/-- Extend a linear structure map to the total presentation. -/
def extend : A ⟶ B :=
  ObjectProperty.homMk (ObjectProperty.homMk {
    onSort := maps h
    preservesTotal := maps_total h
    preservesQuantity := fun q => (quantity_iff (A := A.obj) (B := B.obj) (maps h) q).mpr
      (h.base.hom.preservesQuantity q) })

/-- Reading the original maps recovers the prescribed arrow. -/
theorem read_extend : read (extend h) = h :=
  LinearArrow.ext (ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => rfl))

/-- The presentation adds no extra arrows or restrictions on the
structure maps of Setting 10.1, including noninvertible maps. -/
def homEquiv (A B : Model X sig) : (A ⟶ B) ≃ LinearArrow A B where
  toFun := read
  invFun := extend
  left_inv g := read_injective (read_extend (read g))
  right_inv := read_extend

/-- On each sort this bijection retains the actual carrier map. -/
theorem homEquiv_onSort (g : A ⟶ B) (s : sig.SortType) :
    (homEquiv A B g).base.hom.onSort s = g.hom.hom.onSort (Sum.inl s) := rfl

end SHIGURE.TensorDomains
