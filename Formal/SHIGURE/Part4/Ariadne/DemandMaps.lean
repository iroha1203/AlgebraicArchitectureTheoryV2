import Formal.SHIGURE.Part4.Ariadne.DemandData
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The obstruction space and candidate maps of Theorem 11.8

## Implementation notes

Form the quotient before imposing permissions. This keeps the same
target for every scope, including the empty one. Membership in the
sum uses the supremum of the individual image submodules.
-/

noncomputable section
namespace SHIGURE.Ariadne.Demand
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

/-- Theorem 11.8. The block D of all always allowed edges. -/
def D : scope k L R ∅ →ₗ[k] G2 k L.P R :=
  (globalD1 k lin L.P).comp (scope k L R ∅).subtype

/-- The block E of one candidate in the original equation. -/
def contribution (d : L.Candidate) : R.A d.val.2.1 →ₗ[k] G2 k L.P R :=
  (globalD1 k lin L.P).comp (slot k L R d)

/-- Theorem 11.8. The obstruction space O before permissions. -/
abbrev O := (G2 k L.P R) ⧸ LinearMap.range (D k L R lin)

/-- Project relative face cochains modulo always allowed changes. -/
def project : G2 k L.P R →ₗ[k] O k L R lin :=
  (LinearMap.range (D k L R lin)).mkQ

/-- Theorem 11.8. The signed demand, using the original fixed face condition. -/
def demand {H : Frame K R} (e : L.P.Fixed H) : O k L R lin :=
  project k L R lin (-L.P.defect H e)

/-- The candidate map B in the common quotient. -/
def B (d : L.Candidate) : R.A d.val.2.1 →ₗ[k] O k L R lin :=
  (project k L R lin).comp (contribution k L R lin d)

/-- The sum of the available candidate images in Theorem 11.8. -/
def available (S : Set L.Candidate) : Submodule k (O k L R lin) :=
  ⨆ d ∈ S, LinearMap.range (B k L R lin d)

/-- The full image of the permitted corrections before projection. -/
def image (S : Set L.Candidate) : Submodule k (G2 k L.P R) :=
  (scope k L R S).map (globalD1 k lin L.P)

end SHIGURE.Ariadne.Demand
