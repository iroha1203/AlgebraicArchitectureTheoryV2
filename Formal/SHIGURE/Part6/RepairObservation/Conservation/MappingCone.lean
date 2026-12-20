import Formal.SHIGURE.Part6.RepairObservation.Conservation.Endpoint
import Formal.SHIGURE.Part4.Ariadne.FiberTransferGroups

/-! # The three groups of the comparison cone for a specified output

## Implementation notes

The obstruction, the action on classes and the automorphisms all use
the same map F. The strict test is made on its numerical truncation
and is equivalent to finding an endpoint output whose reidentification
does not move the target correction.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory Recovery ConstrainedChanges
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2} {F : C ⟶ D}
  {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}
  (r : Reading P F δ) (k : B)
variable (z : C.d 2 3 δ = 0)

/-- A zero obstruction in degree one gives the full torsor of classes,
including their specified target identifications. -/
def outputTorsor (h : Recovery.Cone.obstruction F z (r.target.obj k) = 0) :
    AddTorsor ((Recovery.Cone.complex F).homology 0)
      (Quotient (isIsomorphicSetoid (EndpointFiber P k))) :=
  r.torsor k ((r.nonempty_iff k z).mpr h)

/-- Based at any recovered solution the degree-zero cone group
parametrizes all output classes without choosing another representative. -/
def classesFrom (r : Reading P F δ) (k : B) (x : EndpointFiber P k) :
    (Recovery.Cone.complex F).homology 0 ≃ Quotient (isIsomorphicSetoid (EndpointFiber P k)) := by
  letI := r.torsor k ⟨x⟩
  let a : Quotient (isIsomorphicSetoid (EndpointFiber P k)) := Quotient.mk _ x
  exact ⟨fun g => g +ᵥ a, fun y => y -ᵥ a, fun g => vadd_vsub g a, fun y => vsub_vadd y a⟩

/-- The origin is the class of the chosen output, with its identification. -/
theorem classesFrom_zero (x : EndpointFiber P k) :
    classesFrom r k x 0 = Quotient.mk _ x := by
  exact (r.torsor k ⟨x⟩).zero_vadd (Quotient.mk _ x)

/-- The complete output groupoid is equivalent to the endpoint fiber
of the cochain map, retaining the actual comparison functor. -/
def outputEquivalence : EndpointFiber P k ≌ Fiber F (r.target.obj k) := by
  letI := r.equivalence k
  exact (r.transfer k).asEquivalence

/-- The induced comparison on automorphisms has precisely the minus-one cone labels. -/
theorem automorphism_labels (x : EndpointFiber P k) :
    Function.Bijective (fun g : Aut x => (r.automorphisms k x g).toAdd) :=
  Multiplicative.toAdd.bijective.comp (r.automorphisms k x).bijective

/-- The strict numerical test can also be performed inside the actual
fiber of Theorem 11.21, retaining closed target labels. -/
theorem strict_fiber_iff :
    strictClass F z (r.target.obj k) = 0 ↔
      ∃ x : EndpointFiber P k, D.d 0 1 (r.target.map x.iso.hom).label = 0 := by
  rw [strict_zero_iff]
  constructor
  · rintro ⟨a⟩
    obtain ⟨x, hx⟩ := (strictOutput r k).symm a
    exact ⟨x, by rw [hx, map_zero]⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(r.source.obj x.fst).value, (r.source.obj x.fst).law,
      (numerical_iff r k x).mpr hx⟩⟩

/-- Vanishing of the strict obstruction implies vanishing of the full
lifting obstruction in degree one of the original cone. -/
theorem strict_implies_lift (h : strictClass F z (r.target.obj k) = 0) :
    Recovery.Cone.obstruction F z (r.target.obj k) = 0 :=
  (r.nonempty_iff k z).mp ((strict_fiber_iff r k z).mp h).nonempty

end SHIGURE.Ariadne.Conservation.Target
