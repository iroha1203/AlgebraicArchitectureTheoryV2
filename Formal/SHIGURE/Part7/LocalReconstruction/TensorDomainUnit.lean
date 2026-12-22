import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainExtensionMaps
import Formal.SHIGURE.Part2.Tensor.DomainUnit

/-! # The unit comparison on submodule diagrams

## Implementation notes

The two-sided comparison of Theorem 22.2a(1) requires the inverse
to preserve memberships and the entire partial graph. An isomorphism
of the ordinary tensor structures would not suffice. Lift it using
two-sided tests, which also apply to the scalar tower and the free
presentation. The coefficient unit needs no uniform injectivity condition.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure
open scoped TensorProduct

variable {R : Type u} [CommRing R] {σ : Signature.{u}}
  {A B : Diagrams R σ}

/-- Construct a diagram map from the two forward graph tests in Theorem 22.2a(1). -/
private def ofTests (f : A.toTensorStructure ⟶ B.toTensorStructure)
    (m : ∀ r, (relTable A r).Sends (relTable B r) (inputMap f (σ.relInputs r)))
    (v : ∀ p, (opTable A p).Preserves (opTable B p) (inputMap f (σ.partialArity p).inputs)
      (f.onSort (σ.partialArity p).output)) : A ⟶ B := by
  refine homOfLinearMaps f (fun r x => m r x.val x.property)
    (fun p x => (v p).sends x.val x.property) ?_
  intro p x
  obtain ⟨_, hy⟩ := v p x.val (A.partialValue p x) ⟨x.property, rfl⟩
  exact hy.symm

/-- An inverse carrier family cancels on the full input tensor. -/
private theorem inverse_input {X Y : TensorStructure R σ} (e : X ≅ Y) (Γ : List σ.SortType)
    (x : InputTensor R Y.carrier Γ) :
    inputMap e.hom Γ (inputMap e.inv Γ x) = x := by
  have t : inputMap (e.inv ≫ e.hom) Γ = (inputMap e.hom Γ).comp (inputMap e.inv Γ) :=
    PiTensorProduct.map_comp (R := R)
      (s := fun i : TensorPosition Γ => Y.carrier i.1)
      (t := fun i : TensorPosition Γ => X.carrier i.1)
      (t' := fun i : TensorPosition Γ => Y.carrier i.1)
      (fun i : TensorPosition Γ => e.hom.onSort i.1)
      (fun i : TensorPosition Γ => e.inv.onSort i.1)
  have u : inputMap (𝟙 Y) Γ = LinearMap.id :=
    PiTensorProduct.map_id (s := fun i : TensorPosition Γ => Y.carrier i.1)
  rw [e.inv_hom_id, u] at t
  exact DFunLike.congr_fun t.symm x

/-- Cancellation of the two carrier maps at a specified output. -/
private theorem inverse_sort {X Y : TensorStructure R σ} (e : X ≅ Y) (s : σ.SortType)
    (y : Y.carrier s) : e.hom.onSort s (e.inv.onSort s y) = y :=
  DFunLike.congr_fun (congrFun (congrArg TensorStructure.Hom.onSort e.inv_hom_id) s) y

/-- Lift an ordinary tensor isomorphism if both the positive and negative
membership and value tests agree through it. -/
def isoOfTests (e : A.toTensorStructure ≅ B.toTensorStructure)
    (m : ∀ r x, (relTable A r).member.value x ↔
      (relTable B r).member.value (inputMap e.hom (σ.relInputs r) x))
    (v : ∀ p x y, (opTable A p).graph.value (x, y) ↔
      (opTable B p).graph.value (inputMap e.hom (σ.partialArity p).inputs x,
        e.hom.onSort (σ.partialArity p).output y)) : A ≅ B where
  hom := ofTests e.hom (fun r x => (m r x).mp) (fun p x y => (v p x y).mp)
  inv := ofTests e.inv
    (fun r x hx => (m r _).mpr (by rw [inverse_input]; exact hx))
    (fun p x y h => (v p _ _).mpr (by rw [inverse_input, inverse_sort]; exact h))
  hom_inv_id := hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort e.hom_inv_id) s
  inv_hom_id := hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort e.inv_hom_id) s

/-- Every original submodule survives the identity coefficient map. -/
theorem keeps_unit (A : Diagrams R σ) : Keeps R A :=
  ⟨fun r => (relTable A r).admits_unit, fun p => (opTable A p).domain.admits_unit⟩

/-- On the tensor of a declaration the scalar unit is precisely the input map. -/
private theorem unit_input (X : TensorStructure R σ) (Γ : List σ.SortType)
    (x : InputTensor R (extendCarriers R X.carrier R) Γ) :
    DomainTables.unit (inputTensorBaseChange R X.carrier R Γ) x =
      inputMap (structureScalarUnit X).hom Γ x :=
  DFunLike.congr_fun (TensorDomains.unit X.carrier Γ) x

/-- The scalar unit of Theorem 22.2a(1) on every submodule diagram. -/
def unitIso (A : Diagrams R σ) : change R A (keeps_unit A).2 ≅ A := by
  refine isoOfTests (structureScalarUnit A.toTensorStructure) ?_ ?_
  · intro r x
    rw [relTable_change]
    exact ((relTable A r).unit_member (inputTensorBaseChange R A.carrier R _) x).trans
      (iff_of_eq (congrArg (relTable A r).member.value
        (unit_input A.toTensorStructure _ x)))
  · intro p x y
    rw [opTable_change]
    have q := (opTable A p).unit_graph (inputTensorBaseChange R A.carrier R _)
      (LinearEquiv.refl R _) x y
    rw [output_unit, unit_input A.toTensorStructure] at q
    exact q

/-- The lifted unit acts by the usual scalar multiplication at each sort. -/
theorem unitIso_onSort (A : Diagrams R σ) (s : σ.SortType) :
    ((unitIso A).hom.val s).hom = (scalarUnit (k := R) (M := A.carrier s)).toLinearMap :=
  rfl

/-- Unit naturality includes every diagram arrow, with its relation and value squares. -/
theorem unit_natural (f : A ⟶ B) :
    changeMap R (keeps_unit A).2 (keeps_unit B).2 f ≫ (unitIso B).hom =
      (unitIso A).hom ≫ f :=
  hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort
    ((scalarUnitNatIso R σ).hom.naturality (forgetHom f))) s

end SHIGURE.Reconstruction.TensorDomains.Extension
