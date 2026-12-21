import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleCoherence
import Formal.SHIGURE.Part2.Tensor.DomainBaseChange

/-! # Tables in the actual tensor input of a declaration

## Implementation notes

Use the input tensor and carrier extension of Construction 4.8. The
ambient comparison is the canonical base change of the whole input
tensor, also for the empty list of variables. The original construction
uses a universally injective domain. We also allow a single coefficient
map at which the inclusion stays injective.
-/

universe u

namespace SHIGURE.Reconstruction.TensorDomains

open TensorRealization
open scoped TensorProduct

noncomputable section

variable {R K : Type u} [CommRing R] (M : K → ModuleCat.{u} R) (Γ : List K)
  (S : Type u) [CommRing S] [Algebra R S]
  {N : Type u} [AddCommGroup N] [Module R N]

/-- The transported tests of a tensor relation or domain. -/
def relation (D : DomainTables R (InputTensor R M Γ)) :
    DomainTables S (InputTensor S (extendCarriers R M S) Γ) :=
  D.change S (inputTensorBaseChange R M S Γ)

/-- The actual changed values use the module for the declared output sort. -/
def operation (F : PartialTables R (InputTensor R M Γ) N) (h : F.domain.Admits S) :
    PartialTables S (InputTensor S (extendCarriers R M S) Γ) (S ⊗[R] N) :=
  F.change S (inputTensorBaseChange R M S Γ) (LinearEquiv.refl S _) h

/-- The whole input module of a named declaration retains the actual
extended submodule of Construction 4.8. -/
theorem native_relation (D : DomainTables R (InputTensor R M Γ)) :
    (relation M Γ S D).native = extendedDomain S D.native.subtype := rfl

/-- On universally injective domains the recovered operation is precisely
the original Part 2 map on its actual image submodule. -/
theorem native_operation (F : PartialTables R (InputTensor R M Γ) N)
    (h : UniversallyInjective F.domain.native.subtype) :
    (operation M Γ S F (h S)).value =
      extendTypedPartial S F.domain.native.subtype F.value h := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (F.domain.domainEquiv S (inputTensorBaseChange R M S Γ) (h S)).surjective x
  exact (F.value_change S (inputTensorBaseChange R M S Γ) (LinearEquiv.refl S _) (h S) z).trans
    (extendTypedPartial_apply F.domain.native.subtype F.value h z).symm

/-- An original defined tuple stays defined at its unit inputs, with
exactly the unit tensor of the original output. -/
theorem tuple (F : PartialTables R (InputTensor R M Γ) N) (h : F.domain.Admits S)
    (x : ∀ i : TensorPosition Γ, M i.1) (y : N)
    (t : F.graph.value (PiTensorProduct.tprod R x, y)) :
    let u (i : TensorPosition Γ) : extendCarriers R M S i.1 := (1 : S) ⊗ₜ[R] x i
    (operation M Γ S F h).graph.value (PiTensorProduct.tprod S u, 1 ⊗ₜ[R] y) := by
  intro u
  obtain ⟨hx, rfl⟩ := (F.graph_iff _ _).mp t
  have a := F.change_unit S (inputTensorBaseChange R M S Γ) (LinearEquiv.refl S _) h
    ⟨PiTensorProduct.tprod R x, hx⟩
  exact (congrArg (fun z => (operation M Γ S F h).graph.value
    (z, 1 ⊗ₜ[R] F.value ⟨PiTensorProduct.tprod R x, hx⟩))
    (inputTensorBaseChange_unit_tprod R M S Γ x)).mp a

/-- The map on the whole input tensor agrees with the input map of the
changed carrier comparison for every family of linear maps. -/
theorem transport {M' : K → ModuleCat.{u} R} (f : ∀ s, M s →ₗ[R] M' s) :
    DomainTables.transport S (inputTensorBaseChange R M S Γ)
      (inputTensorBaseChange R M' S Γ)
      (PiTensorProduct.map fun i : TensorPosition Γ => f i.1) =
    PiTensorProduct.map (fun i : TensorPosition Γ => (f i.1).baseChange S) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (inputTensorBaseChange R M S Γ).surjective x
  rw [DomainTables.transport_apply]
  exact (DFunLike.congr_fun (inputTensorBaseChange_map (R := S) (Γ := Γ) f) z).symm

/-- The unit on actual inputs is induced by the units on all the sorts. -/
theorem unit :
    (DomainTables.unit (inputTensorBaseChange R M R Γ)).toLinearMap =
      PiTensorProduct.map (fun i : TensorPosition Γ =>
        (scalarUnit (k := R) (M := M i.1)).toLinearMap) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (inputTensorBaseChange R M R Γ).surjective x
  exact (DomainTables.unit_apply _ z).trans
    (DFunLike.congr_fun (inputTensorBaseChange_scalarUnit (M := M) (Γ := Γ)) z).symm

/-- The output presentation is the tensor itself at the coefficient unit. -/
theorem output_unit (R N : Type u) [CommRing R] [AddCommGroup N] [Module R N] :
    DomainTables.unit (LinearEquiv.refl R (R ⊗[R] N)) = (scalarUnit (k := R) (M := N)) :=
  LinearEquiv.ext fun _ => rfl

variable (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- The comparison for two changes of a typed input tensor acts by the
actual coefficient tower on each input sort. We compare inverses and
test them on the direct extension's unit tuples. -/
theorem tower :
    DomainTables.tower (inputTensorBaseChange R M S Γ)
      (inputTensorBaseChange S (extendCarriers R M S) T Γ)
      (inputTensorBaseChange R M T Γ) =
      PiTensorProduct.congr (fun i : TensorPosition Γ =>
        scalarTower (k := R) (R := S) (S := T) (M := M i.1)) := by
  let e := inputTensorBaseChange R M S Γ
  let i := inputTensorBaseChange S (extendCarriers R M S) T Γ
  let j := inputTensorBaseChange R M T Γ
  let p := DomainTables.tower e i j
  let q := PiTensorProduct.congr (fun a : TensorPosition Γ =>
    scalarTower (k := R) (R := S) (S := T) (M := M a.1))
  suffices h : p.symm.toLinearMap = q.symm.toLinearMap by
    apply LinearEquiv.ext
    intro x
    exact q.symm.injective ((DFunLike.congr_fun h (p x)).symm.trans
      ((p.symm_apply_apply x).trans (q.symm_apply_apply x).symm))
  apply PiTensorProduct.ext
  apply multilinear_ext_unit R M T
    (P := ModuleCat.of T (InputTensor T (extendCarriers S (extendCarriers R M S) T) Γ))
  intro x
  let y (a : TensorPosition Γ) : extendCarriers R M S a.1 := (1 : S) ⊗ₜ[R] x a
  let z (a : TensorPosition Γ) : extendCarriers S (extendCarriers R M S) T a.1 :=
    (1 : T) ⊗ₜ[S] y a
  let w (a : TensorPosition Γ) : extendCarriers R M T a.1 := (1 : T) ⊗ₜ[R] x a
  have he : i (1 ⊗ₜ[S] e (1 ⊗ₜ[R] PiTensorProduct.tprod R x)) = PiTensorProduct.tprod T z := by
    rw [show e (1 ⊗ₜ[R] PiTensorProduct.tprod R x) = PiTensorProduct.tprod S y from
      inputTensorBaseChange_unit_tprod R M S Γ x]
    exact inputTensorBaseChange_unit_tprod S (extendCarriers R M S) T Γ y
  have hp : p (PiTensorProduct.tprod T z) = PiTensorProduct.tprod T w := by
    rw [← he]
    exact (DomainTables.tower_tmul e i j 1 1 _).trans
      ((congrArg (fun c : T => j (c ⊗ₜ[R] PiTensorProduct.tprod R x)) (one_smul S (1 : T))).trans
        (inputTensorBaseChange_unit_tprod R M T Γ x))
  have hq : q (PiTensorProduct.tprod T z) = PiTensorProduct.tprod T w := by
    refine (PiTensorProduct.congr_tprod
      (fun a : TensorPosition Γ => scalarTower (k := R) (R := S) (S := T) (M := M a.1)) z).trans ?_
    exact congrArg (PiTensorProduct.tprod T) (funext fun a =>
      (scalarTower_tmul (k := R) (1 : T) (1 : S) (x a)).trans
        (congrArg (fun c : T => c ⊗ₜ[R] x a) (one_smul S (1 : T))))
  change p.symm (PiTensorProduct.tprod T w) = q.symm (PiTensorProduct.tprod T w)
  exact (p.symm_apply_eq.mpr hp.symm).trans (q.symm_apply_eq.mpr hq.symm).symm

/-- On output modules the composition comparison is the original scalar tower. -/
theorem output_tower (R S T N : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [AddCommGroup N] [Module R N] :
    DomainTables.tower (LinearEquiv.refl S (S ⊗[R] N))
      (LinearEquiv.refl T (T ⊗[S] (S ⊗[R] N))) (LinearEquiv.refl T (T ⊗[R] N)) =
      (scalarTower (k := R) (R := S) (S := T) (M := N)) := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul t x => rfl

end

end SHIGURE.Reconstruction.TensorDomains
