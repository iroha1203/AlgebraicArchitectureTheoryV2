import Formal.SHIGURE.Part6.RepairObservation.Conservation.Specified
import Formal.SHIGURE.Part4.Ariadne.FiberTransferTorsor
import Formal.SHIGURE.Part4.Ariadne.FiberTowerRead

/-! # Output over a specified target repair in §21.9

## Implementation notes

Use the actual endpoint fiber of Construction 8.8 as output, retaining
the target comparison and every triangle. Restriction to the zero
comparison label gives the strict numerical output of Theorem 16.20.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory Recovery ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}
  (r : Reading P F δ) (k : B)

/-- Read every output as an edge correction together with the chosen target label. -/
def coordinates : EndpointFiber P k ≃ Pairs F (r.target.obj k) :=
  (Equiv.ofBijective _ (r.bijective k)).trans (pairs F (r.target.obj k))

/-- The prescribed comparison, including its label, is part of the output. -/
theorem coordinates_apply (x : EndpointFiber P k) :
    (coordinates r k x).val = ((r.target.map x.iso.hom).label, (r.source.obj x.fst).value) :=
  Prod.ext (r.identification k x) rfl

/-- The output retains all reidentifications with the triangle condition of Theorem 11.21. -/
def arrows (x y : EndpointFiber P k) :
    (x ⟶ y) ≃ Labels F (r.target.obj k) ((r.transfer k).obj x) ((r.transfer k).obj y) := by
  letI := r.equivalence k
  exact (Functor.FullyFaithful.ofFullyFaithful (r.transfer k)).homEquiv.trans
    (labels F _ _ _)

/-- Read the original source label also when several arrows have the same endpoints. -/
theorem arrows_apply (x y : EndpointFiber P k) (f : x ⟶ y) :
    (arrows r k x y f).val = (r.source.map f.fst).label := rfl

/-- The actual numerical edge values agree exactly when the specified
target identification has vanishing differential. -/
theorem numerical_iff (x : EndpointFiber P k) :
    F.f 1 (r.source.obj x.fst).value = (r.target.obj k).value ↔
      D.d 0 1 (r.target.map x.iso.hom).label = 0 := by
  have h := pair_exact_iff F (r.target.obj k) (coordinates r k x)
  rw [coordinates_apply] at h
  exact h

/-- Select the identity comparison when a strict numerical output is requested. -/
def strictOutput :
    {x : EndpointFiber P k // (r.target.map x.iso.hom).label = 0} ≃ Exact F (r.target.obj k) :=
  ((coordinates r k).subtypeEquiv
    (p := fun x => (r.target.map x.iso.hom).label = 0)
    (q := fun w => w.val.1 = 0) fun x => by simp only [coordinates_apply]).trans
    (exactPairs F (r.target.obj k)).symm

/-- The identification of the strict slice keeps each underlying correction. -/
theorem strictOutput_apply (x : {x : EndpointFiber P k // (r.target.map x.iso.hom).label = 0}) :
    (strictOutput r k x).val = (r.source.obj x.val.fst).value := rfl

/-- Exact numerical output implies liftability in the full endpoint fiber. -/
theorem exact_lifts (a : Exact F (r.target.obj k)) : Nonempty (EndpointFiber P k) :=
  ⟨((strictOutput r k).symm a).val⟩

end SHIGURE.Ariadne.Conservation.Target
