import Formal.SHIGURE.Part7.FiniteDetermination.RepairEncoding
import Formal.SHIGURE.Part7.FiniteDetermination.RepairChartAction

/-! # The action on the actual cochains of Theorem 23.2

## Implementation notes

Specialize the comparison of actions to the scoped differential. Comparing arrow labels
in the original vertex chart retains distinct reidentifications even when
they have the same effect on the edges.
-/

namespace SHIGURE.Ariadne.InputFamily

open CategoryTheory Quiver Matrix Freeze Space EquationAction RepairMatrices Correction

universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
  {nv nf ne nh ny : ℕ}
  (a : (F.op 0).C0 ≃ₗ[k] (Fin nv → k))
  (c : L.P.C0 (F.op 0) ≃ₗ[k] (Fin nf → k))
  (z : (F.op 0).C1 ≃ₗ[k] (Fin ne → k))
  (b : edges L (R := F.op 0) k S ≃ₗ[k] (Fin nh → k))
  (y : G2 k L.P (F.op 0) ≃ₗ[k] (Fin ny → k))

local notation "U" => edges L (R := F.op 0) k S
local notation "Π₀" =>
  (LinearMap.mk (AddMonoidHom.toAddHom (L.P.cut0 (F.op 0))) (fun _ _ => rfl) :
    Selection.C0 (F.op 0) →ₗ[k] L.P.C0 (F.op 0))
local notation "Δ₀" =>
  (LinearMap.mk (AddMonoidHom.toAddHom (Selection.d0 (F.op 0))) (Scalar.d0_smul k lin) :
    Selection.C0 (F.op 0) →ₗ[k] Selection.C1 (F.op 0))
local notation "Δ₁" => edgeD L k lin S
local notation "R" => F.rhs L k C fixed aff v

local notation "M" => F.repairSystem L k lin S a c z b y

variable [DecidableEq k]

local notation "χ" => F.repair_matrix_chain L k lin S a c z b y
local notation "Ω" => RepairMatrices.System.Action (M) (χ) (y (R))

/-- Both coordinates of the computed action match the native action of (21.1). -/
theorem repair_matrix_action :
    ∃ G : (Ω) ≌ F.Solutions L k lin C fixed aff S v,
      Function.Bijective G.functor.obj ∧
      (∀ x, value (G.functor.obj x) = b.symm (value x)) ∧
      (∀ x x' (g : x ⟶ x'), (label (G.functor.map g)).val =
        a.symm ((M).vertexBasis *ᵥ label g)) :=
  encode_action (U) (Π₀) (Δ₀) (Δ₁) a c z b y (F.differential_vertex L k lin S) (R)

end SHIGURE.Ariadne.InputFamily
