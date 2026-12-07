import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport

/-! # Fixed-value readouts of native tensor operations -/

universe u c d hc hd

noncomputable section

namespace SHIGURE.SemanticChanges.NativeTensorObservation

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R]

/-- Evaluate the common reduct at an original output sort before using its fixed identity. -/
theorem fixedCarrier_read {C : Type c} {D : Type d} [Category.{hc} C] [Category.{hd} D]
    (p : C ⥤ D) (q : D ⥤ ModuleCat.{u} R) {data : D}
    (A B : p.Fiber data) {f : A.val ⟶ B.val} (fixed : NativeFixedReduct.Fixes p A B f)
    (x : q.obj (p.obj A.val)) :
    (q.map (eqToHom B.property)).hom ((q.map (p.map f)).hom x) =
      (q.map (eqToHom A.property)).hom x := by
  have square : q.map (p.map f) ≫ q.map (eqToHom B.property) =
      q.map (eqToHom A.property) := by
    rw [← q.map_comp]
    exact congrArg q.map fixed
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun g : q.obj (p.obj A.val) ⟶ q.obj data => g.hom x) square

/-- Normalize the original observation value in the prescribed common module. -/
def totalRead {S : Signature.{u}} (A : TensorStructure R S) (o : S.Total)
    {V : ModuleCat.{u} R}
    (endpoint : A.carrier (S.totalArity o).output = V)
    (xs : ∀ i : TensorPosition (S.totalArity o).inputs, A.carrier i.1) : V :=
  (eqToHom endpoint).hom (A.total o xs)

/-- The native preservation law gives equality of observations when the map fixes the output. -/
theorem totalRead_map {S : Signature.{u}} {A B : TensorStructure R S}
    (f : TensorStructure.Hom A B) (o : S.Total) {V : ModuleCat.{u} R}
    (source : A.carrier (S.totalArity o).output = V)
    (target : B.carrier (S.totalArity o).output = V)
    (fixed : ∀ x, (eqToHom target).hom (f.onSort (S.totalArity o).output x) =
      (eqToHom source).hom x)
    (xs : ∀ i : TensorPosition (S.totalArity o).inputs, A.carrier i.1) :
    totalRead B o target (fun i => f.onSort i.1 (xs i)) = totalRead A o source xs := by
  exact (congrArg (fun y => (eqToHom target).hom y) (f.preservesTotal o xs)).symm.trans (fixed _)

/-- Name evaluations of equal models induce the canonical output transport. -/
theorem map_eqToHom_carrier {D : Type d} [Category.{hd} D] (q : D ⥤ ModuleCat.{u} R)
    {A B : D} (h : A = B) :
    q.map (eqToHom h) = eqToHom (congrArg q.obj h) := by
  cases h
  exact q.map_id A

end SHIGURE.SemanticChanges.NativeTensorObservation
