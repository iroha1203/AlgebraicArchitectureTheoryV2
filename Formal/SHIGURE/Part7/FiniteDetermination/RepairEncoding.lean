import Formal.SHIGURE.Part7.FiniteDetermination.RepairCoordinates
import Formal.SHIGURE.Part6.RepairObservation.Network.Solutions

/-! # The actual scoped cochains underlying the matrices of Theorem 23.2

## Implementation notes

Use the fixed vertex restriction and the full vertex differential from
Chapter 11. The scope already determines the original edge inclusion.
The computed joint kernel then reads the full permissible vertex space.
Both it and the differential are identified before any particular input
is solved. The coordinate algorithm takes matrices as its finite input.
The comparison with the underlying quiver also applies when the native
cochain operations themselves have no executable presentation.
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

omit [Module k P] in
/-- Construction 21.1 imposes the fixed vertex restriction and tests the entire edge
differential against the original permitted submodule. -/
theorem repair_matrix_conditions (w : (F.op 0).C0) :
    w ∈ vertices L k lin S ↔ (Π₀) w = 0 ∧ (Δ₀) w ∈ (U) :=
  F.mem_reidentifications L k lin S w

/-- The four finite matrices read directly from the cochain charts of (21.1).
The computation uses the ambient and permitted edge spaces separately, so the
fixed vertex test cannot silently replace the forbidden edge test. This
bridge reads the native differential `Selection.d0` of Chapter 11. The finite
matrix operations in `encode` and `System.run` are executable on their inputs. -/
noncomputable def repairSystem : RepairMatrices.System k nv nf ne nh ny :=
  encode (U) (Π₀) (Δ₀) (Δ₁) a c z b y

local notation "M" => F.repairSystem L k lin S a c z b y
local notation "Λ" => labelCoordinates (U) (Π₀) (Δ₀) (Δ₁) a c z b y

variable [DecidableEq k]

omit [Module k P] in
/-- The chain identity for the computed action follows from the actual path differential.
It is a consequence of Lemma 11.3 for every scope, with no computed result assumed. -/
theorem repair_matrix_chain (t : Fin (M).labelCount → k) :
    (M).D *ᵥ ((M).action *ᵥ t) = 0 :=
  action_chain (U) (Π₀) (Δ₀) (Δ₁) a c z b y (F.differential_vertex L k lin S) t

omit [Module k P] in
/-- The computed label matrix has the full permissible cochains of (21.1) as its column space.
Its action is the original degree-zero differential. -/
theorem repair_matrix_labels :
    ∃ g : (Fin (M).labelCount → k) ≃ₗ[k] vertices L k lin S, ∀ t,
      (g t).val = a.symm ((M).vertexBasis *ᵥ t) ∧
      b.symm ((M).action *ᵥ t) = vertexD L k lin S (g t) :=
  ⟨Λ, fun t => ⟨rfl, labelCoordinates_effect (U) (Π₀) (Δ₀) (Δ₁) a c z b y t⟩⟩

end SHIGURE.Ariadne.InputFamily
