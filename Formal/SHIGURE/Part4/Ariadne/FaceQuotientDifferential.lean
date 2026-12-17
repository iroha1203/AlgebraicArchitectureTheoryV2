import Formal.SHIGURE.Part4.Ariadne.FaceQuotientData

/-! # The induced differential in Theorem 11.8 -/

noncomputable section
namespace SHIGURE.Ariadne.FaceQuotient
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

variable (H : Frame K R)

/-- Theorem 11.8. The complex identity lets the third-cell equation
descend through the full image in the relative face space. -/
def induced (H : Frame K R) : Faces k L R lin →ₗ[k] G3 k L.P R :=
  (LinearMap.range (globalD1 k lin L.P)).liftQ (globalD2 k lin L.P) (by
    rintro _ ⟨h, rfl⟩
    exact globalD2_D1 k lin L.P H h)

/-- Evaluate the induced map on a representative. -/
theorem induced_mk (x : G2 k L.P R) :
    induced k L R lin H ((LinearMap.range (globalD1 k lin L.P)).mkQ x) =
      globalD2 k lin L.P x := rfl

/-- Theorem 11.8. Closed face cochains give elements of the kernel
of the induced differential. -/
def includeCycle : LinearMap.ker (globalD2 k lin L.P) →ₗ[k]
    LinearMap.ker (induced k L R lin H) :=
  ((LinearMap.range (globalD1 k lin L.P)).mkQ.comp
    (LinearMap.ker (globalD2 k lin L.P)).subtype).codRestrict _ fun x => x.property

/-- Every element of the kernel has a closed representative. -/
theorem includeCycle_surjective : Function.Surjective (includeCycle k L R lin H) := by
  rintro ⟨v, hv⟩
  obtain ⟨x, rfl⟩ := (LinearMap.range (globalD1 k lin L.P)).mkQ_surjective v
  exact ⟨⟨x, hv⟩, rfl⟩

end SHIGURE.Ariadne.FaceQuotient
