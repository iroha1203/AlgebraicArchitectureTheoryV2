import Formal.SHIGURE.Part4.Ariadne.FaceQuotientDifferential

/-! # Relative second cohomology in Theorem 11.8

## Implementation notes

Restrict the first differential to closed faces using Lemma 11.3.
This presents cohomology directly as the quotient of cocycles by
coboundaries. Taking the kernel on the face quotient as the definition
would leave its identification with this cohomology unproved.
-/

noncomputable section
namespace SHIGURE.Ariadne.FaceQuotient
open CategoryTheory Quiver
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
  (H : Frame K R)

/-- Lemma 11.3 makes the linear repair differential of Theorem 11.8
land in the relative two-cocycles for the given frame. -/
def intoCycles : G1 k L.P R →ₗ[k] LinearMap.ker (globalD2 k lin L.P) :=
  (globalD1 k lin L.P).codRestrict _ (globalD2_D1 k lin L.P H)

/-- Forgetting closedness recovers the original change in face values. -/
theorem intoCycles_val (h : G1 k L.P R) :
    (intoCycles k L R lin H h).val = globalD1 k lin L.P h := rfl

/-- Present the quotient with the additive group structure of the
space of cycles, including when it is itself a kernel submodule. -/
abbrev cycleQuotient (M : Type*) [AddCommGroup M] [Module k M] (P : Submodule k M) :=
  M ⧸ P

/-- Theorem 11.8. Linear cohomology of the relative complex at full permission. -/
abbrev H2 := cycleQuotient k (LinearMap.ker (globalD2 k lin L.P))
  (LinearMap.range (intoCycles k L R lin H))

/-- Theorem 11.8. A cocycle vanishes in the face quotient precisely
when a relative edge cochain realizes it as a coboundary. -/
theorem ker_includeCycle :
    LinearMap.ker (includeCycle k L R lin H) = LinearMap.range (intoCycles k L R lin H) := by
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change (LinearMap.range (globalD1 k lin L.P)).mkQ x.val = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, Subtype.ext he⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩

/-- Theorem 11.8. Projection of relative cocycles identifies second
cohomology linearly with the kernel of the induced differential. -/
def linearEquiv : H2 k L R lin H ≃ₗ[k] LinearMap.ker (induced k L R lin H) :=
  (Submodule.quotEquivOfEq _ _ (ker_includeCycle k L R lin H).symm).trans
    ((includeCycle k L R lin H).quotKerEquivOfSurjective (includeCycle_surjective k L R lin H))

/-- The identification of Theorem 11.8 preserves the closed representative,
so it applies directly to the signed defect of Lemma 11.3. -/
theorem linearEquiv_mk (x : LinearMap.ker (globalD2 k lin L.P)) :
    linearEquiv k L R lin H (Submodule.mkQ (R := k) (M := LinearMap.ker (globalD2 k lin L.P))
      (LinearMap.range (intoCycles k L R lin H)) x) =
      includeCycle k L R lin H x := rfl

end SHIGURE.Ariadne.FaceQuotient
