import Formal.SHIGURE.Part7.LocalReconstruction.RepairAffineNetwork
import Formal.SHIGURE.Part4.Ariadne.NetworkPublicGlue

/-! # Gluing the two public relations and their internal kernels

## Implementation notes

In Example 22.6(2), the correction on the repeated edge is invisible in the
public equations. The isomorphism here retains the original chart on each
face and all its vertex comparisons. To identify the private entry with the
actual repeated-edge value we use the image of the private differential,
which vanishes on that region for every choice of section.
-/

noncomputable section

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne AffineTower Table

namespace Example

open Network

variable (x y : F) (S : Set design.Candidate)

/-- The actual two-face gluing of Example 11.14 returns exactly these local tables. -/
def glue :
    Assembly.Glue (charts x y) S ≃ OriginalTable true x y S :=
  (recoverAll x y S).trans (strictObjects (diagram true x y) design S).symm

/-- Reading either the glued point or its primitive graph yields the very same row. -/
theorem glue_rows (a : Assembly.Glue (charts x y) S) :
    rows true x y S (glue x y S a) = joined x y S a := by
  have h : strictObjects (diagram true x y) design S (glue x y S a) = recoverAll x y S a :=
    (strictObjects (diagram true x y) design S).apply_symm_apply _
  change answers true x y S (strictObjects (diagram true x y) design S (glue x y S a)) = _
  rw [h]
  exact (answers true x y S).apply_symm_apply _

local notation "outside" => atlas_external (ops true x y) (ops true x y) cells
  (fun _ => 0) (aligned true x y) design finite_cells (fixed_faces x y) region

/-- Returning a primitive table to the public and private charts recovers every local
point of its original gluing, with all overlaps retained. -/
theorem glue_assembly (a : Assembly.Glue (charts x y) S) :
    (Unify.coordinates (charts x y) (outside) S).obj
      (strictObjects (diagram true x y) design S (glue x y S a)) = a := by
  let r := (Unify.recover (charts x y) (outside) regions_cover S).obj a
  have h : strictObjects (diagram true x y) design S (glue x y S a) = r := by
    apply (answers true x y S).injective
    exact glue_rows x y S a
  rw [h]
  exact CategoryTheory.Functor.congr_obj
    (Unify.recover_coordinates (charts x y) (outside) regions_cover S) a

/-- The actual strict gluing (11.8) and the primitive tables are isomorphic as categories.
The inverse on each hom glues the locally supplied vertex comparisons on all overlaps. -/
def glueIso :
    Cat.of (Assembly.Glue (charts x y) S) ≅ Cat.of (OriginalTable true x y S) := by
  let p := (physicalEquivalence strictChart (diagram true x y) design S ()).fullyFaithfulFunctor
  let q := Unify.fullyFaithful (charts x y) (outside) regions_cover S
  refine ReadingFunctor.iso (p.comp q) (glue x y S) (glue_assembly x y S) ?_
  intro A
  obtain ⟨a, rfl⟩ := (glue x y S).surjective A
  exact congrArg (glue x y S) (glue_assembly x y S a)

/-- The graph functor has the prescribed object reading. -/
theorem glueIso_obj (a : Assembly.Glue (charts x y) S) :
    (glueIso x y S).hom.toFunctor.obj a = glue x y S a := rfl

/-- Identify the free correction with the actual internal kernel of the second region. -/
def publicKernel :
    OriginalTable true x y S ≃ PublicRow x y S × Fiber.internal (blocks x y true) :=
  (separate x y S).trans ((Equiv.refl _).prodCongr (kernelLine x y).symm.toEquiv)

/-- The internal label of the graph is the physical correction on the repeated edge. -/
theorem kernel_value (a : OriginalTable true x y S) :
    localValue x y (publicKernel x y S a).2.val.val .a rfl =
      (rows true x y S a).val.2.1 := by
  rw [← kernel_line_apply]
  exact (kernelLine x y).apply_symm_apply _

/-- The chosen section vanishes on every residual in the second region,
because the repeated correction cancels in its local differential. -/
private theorem lift_zero {k X V : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup V] [Module k V] {D : X →ₗ[k] V}
    (s : Blocks.Section D) (hD : ∀ a, D a = 0)
    {u : LinearMap.range D} {a b : X} (he : s.lift u + a = b) : a = b := by
  have h : u = 0 := by
    apply Subtype.ext
    obtain ⟨v, hv⟩ := u.property
    exact hv.symm.trans (hD v)
  rwa [h, map_zero, zero_add] at he

/-- The section-independent private coordinate of any actual local repair. -/
private theorem private_value (A : LocalRepair (diagram true x y) design.P (region true)) :
    kernelLine x y (((charts x y true).put.obj A).point.2) =
      localValue x y (Space.correction F A) .a rfl := by
  let C := charts x y true
  have h := congrArg Prod.fst
    (Fiber.pair_encode F C.lin design C.O C.U (diagram true x y) C.fixed C.lift A)
  change C.lift.lift (Fiber.residual (blocks x y true) (C.put.obj A).point.1) +
    (C.put.obj A).point.2.val = _ at h
  have e := lift_zero C.lift (private_zero x y true) h
  change localValue x y (C.put.obj A).point.2.val.val .a rfl = _
  rw [e]
  exact congrArg (label (ops true x y) (ops true x y) p)
    (Partition.private_value F design C.O C.U (selection (ops true x y) (ops true x y))
      (Space.correction F A) ⟨loop .a, rfl⟩ ((hidden_support _).mpr rfl))

/-- Reading the private component after decoding a chart returns its kernel coordinate. -/
private theorem private_read (q : (charts x y true).Obj) :
    localValue x y (Space.correction F ((charts x y true).get.obj q)) .a rfl =
      kernelLine x y q.point.2 :=
  (private_value x y ((charts x y true).get.obj q)).symm.trans
    (congrArg (fun v : (charts x y true).Obj => kernelLine x y v.point.2)
      ((charts x y true).put_get q))

/-- The private answer of a global repair agrees with its projected kernel coordinate. -/
private theorem private_global (r : Repairs true x y S) :
    (answers true x y S r).val.2.1 =
      kernelLine x y ((Unify.project (charts x y true) S).obj r).point.2 :=
  (congrArg (label (ops true x y) (ops true x y) p)
    (Unify.correction (charts x y true) r ⟨loop .a, rfl⟩).symm).trans
      (private_read x y ((Unify.project (charts x y true) S).obj r))

/-- The gluing retains the very internal point of the second chart, with
the same correction on the repeated reflection as the recovered graph. -/
theorem glue_kernel (a : Assembly.Glue (charts x y) S) :
    (publicKernel x y S (glue x y S a)).2 = (a.point true).point.2 := by
  apply (kernelLine x y).injective
  refine (kernel_value x y S (glue x y S a)).trans ?_
  refine (congrArg (fun t : Answers true x y S => t.val.2.1) (glue_rows x y S a)).trans ?_
  exact (private_global x y S ((Unify.recover (charts x y) (outside) regions_cover S).obj a)).trans
    (congrArg (fun v : (charts x y true).Obj => kernelLine x y v.point.2)
      (Unify.project_recover (charts x y) (outside) regions_cover a true))

/-- Once the local public coordinates agree on the shared labels, their two actual
membership tests are exactly the simultaneous equations, with the entire kernel line. -/
theorem public_iff (a : Seen x y false) (b : Seen x y true)
    (hu : localValue x y a.val .e rfl = localValue x y b.val .e rfl)
    (hz : localValue x y a.val .b rfl = localValue x y b.val .b rfl) :
    (a ∈ Fiber.relation (blocks x y false) ∧ b ∈ Fiber.relation (blocks x y true)) ↔
      ∀ h : F, ∃! P : OriginalTable true x y Set.univ,
        (rows true x y Set.univ P).val = (localValue x y a.val .e rfl, h,
          localValue x y a.val .b rfl, localValue x y b.val .c rfl) := by
  rw [first_public, second_public]
  simp only [all_rows, hu, hz, forall_const]

end Example

end SHIGURE.Reconstruction.RepairRule
