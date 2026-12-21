import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleComparison
import Formal.SHIGURE.Part2.Tensor.ScalarChange
import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Changing a submodule table along one coefficient map

## Implementation notes

The new ambient module may have its own presentation. A specified linear
equivalence compares it to the actual scalar extension. This allows both
the quotient on carrier generators and the input tensor comparison.
The test for retaining a monomorphism concerns the one coefficient map
in question.
-/

universe u

namespace SHIGURE.Reconstruction.DomainTables

open scoped TensorProduct

noncomputable section

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S]
  {X : Type u} [AddCommGroup X] [Module S X]

/-- The original inclusion is required to remain injective at this map. -/
def Admits (D : DomainTables R M) : Prop :=
  Function.Injective (D.native.subtype.baseChange S)

/-- Splitting is a property. The retraction is never part of the table. -/
def Split (D : DomainTables R M) : Prop :=
  ∃ g : M →ₗ[R] D.native, g.comp D.native.subtype = LinearMap.id

/-- Scalar extension of the inclusion in the chosen ambient coordinates. -/
def embed (D : DomainTables R M) (e : S ⊗[R] M ≃ₗ[S] X) :
    S ⊗[R] D.native →ₗ[S] X :=
  e.toLinearMap.comp (D.native.subtype.baseChange S)

/-- The membership tests after coefficient change record the entire image. -/
def change (D : DomainTables R M) (e : S ⊗[R] M ≃ₗ[S] X) : DomainTables S X :=
  read (LinearMap.range (D.embed S e))

/-- At a permitted map this image is the extended domain itself. -/
def domainEquiv (D : DomainTables R M) (e : S ⊗[R] M ≃ₗ[S] X) (h : D.Admits S) :
    S ⊗[R] D.native ≃ₗ[S] (D.change S e).native :=
  LinearEquiv.ofInjective (D.embed S e) (e.injective.comp h)

/-- Transport a comparison by the chosen input presentations. -/
def transport {N Y : Type u} [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module S Y]
    (e : S ⊗[R] M ≃ₗ[S] X) (d : S ⊗[R] N ≃ₗ[S] Y) (f : M →ₗ[R] N) :
    X →ₗ[S] Y :=
  d.toLinearMap.comp ((f.baseChange S).comp e.symm.toLinearMap)

variable (D : DomainTables R M) (e : S ⊗[R] M ≃ₗ[S] X)

/-- A positive local test after extension requires an extended input in
the original domain. It can be a sum of pure tensors. -/
theorem change_iff (x : X) :
    (D.change S e).member.value x ↔ ∃ z, D.embed S e z = x := Iff.rfl

/-- Reading the image of a pure tensor uses the original inclusion. -/
theorem embed_tmul (s : S) (x : D.native) :
    D.embed S e (s ⊗ₜ[R] x) = e (s ⊗ₜ[R] x.val) := rfl

/-- The actual comparison of submodules commutes with both inclusions. -/
theorem domainEquiv_val (h : D.Admits S) (z : S ⊗[R] D.native) :
    (D.domainEquiv S e h z).val = D.embed S e z := rfl

variable {N Y : Type u} [AddCommGroup N] [Module R N] [AddCommGroup Y] [Module S Y]
  (d : S ⊗[R] N ≃ₗ[S] Y)

/-- Extension of a comparison computes its usual base change before
passing to the chosen coordinates. -/
theorem transport_apply (f : M →ₗ[R] N) (z : S ⊗[R] M) :
    transport S e d f (e z) = d (f.baseChange S z) := by
  change d (f.baseChange S (e.symm (e z))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Comparison transport preserves every identity. -/
theorem transport_id : transport S e e LinearMap.id = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  simp only [transport_apply, LinearMap.baseChange_id, LinearMap.id_apply]

/-- Comparison transport preserves composition on all inputs. -/
theorem transport_comp {B Z : Type u} [AddCommGroup B] [Module R B] [AddCommGroup Z] [Module S Z]
    (c : S ⊗[R] B ≃ₗ[S] Z) (f : M →ₗ[R] N) (g : N →ₗ[R] B) :
    transport S e c (g.comp f) = (transport S d c g).comp (transport S e d f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [LinearMap.comp_apply, transport_apply, transport_apply, transport_apply,
    LinearMap.baseChange_comp, LinearMap.comp_apply]

variable {D} {E : DomainTables R N} {f : M →ₗ[R] N}

/-- Both ways around the actual transported factorization agree. -/
theorem Sends.embed (h : D.Sends E f) (z : S ⊗[R] D.native) :
    transport S e d f (D.embed S e z) = E.embed S d (h.factor.baseChange S z) := by
  have a : f.comp D.native.subtype = E.native.subtype.comp h.factor := rfl
  change transport S e d f (e (D.native.subtype.baseChange S z)) =
    d (E.native.subtype.baseChange S (h.factor.baseChange S z))
  rw [transport_apply]
  apply congrArg d
  have b := congrArg (fun k : D.native →ₗ[R] N => k.baseChange S) a
  simp only [LinearMap.baseChange_comp] at b
  exact DFunLike.congr_fun b z

/-- Every preserving comparison on the original memberships gives one
on the changed membership tables. -/
theorem Sends.change (h : D.Sends E f) :
    (D.change S e).Sends (E.change S d) (transport S e d f) := by
  intro x hx
  obtain ⟨z, rfl⟩ := (D.change_iff S e x).mp hx
  exact (E.change_iff S d _).mpr ⟨h.factor.baseChange S z, (h.embed S e d z).symm⟩

end

end SHIGURE.Reconstruction.DomainTables
