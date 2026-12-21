import Formal.SHIGURE.Part7.FiniteDetermination.RepairEncoding
import Formal.SHIGURE.Part7.FiniteDetermination.RepairAlgorithm

/-! # Native bases in the output tables of Theorem 23.2

## Implementation notes

Relate all three bases to the actual cochains before evaluating the
right-hand side. This statement needs neither the current input nor
an affine family of demands. It applies to any chosen table origin,
including those produced on the successful branch of elimination.
-/

namespace SHIGURE.Ariadne.InputFamily

open CategoryTheory Quiver Matrix Freeze Space EquationAction RepairMatrices Correction

universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (S : Set L.Candidate)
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

local notation "M" => F.repairSystem L k lin S a c z b y

variable [DecidableEq k]

/-- The three bases in each table have exactly the claimed columns when read back from
the original scoped cochains. The vertex basis is acted on by the reported effect block. -/
theorem repair_matrix_bases (x₀ : Fin nh → k) :
    (∃ B : Module.Basis (Fin ((M).table x₀).free) k (LinearMap.ker (Δ₁)),
      ∀ i, b (B i).val = ((M).table x₀).columns.col i) ∧
    (∃ B : Module.Basis (Fin ((M).table x₀).labels) k (vertices L k lin S),
      ∀ i, a (B i).val = ((M).table x₀).vertices.col i ∧
        b (vertexD L k lin S (B i)) = ((M).table x₀).effect.col i) ∧
    (∃ B : Module.Basis (Fin ((M).table x₀).autos) k (LinearMap.ker (vertexD L k lin S)),
      ∀ i, a (B i).val.val = ((M).table x₀).stabilizers.col i) :=
  original_bases (U) (Π₀) (Δ₀) (Δ₁) a c z b y

end SHIGURE.Ariadne.InputFamily
