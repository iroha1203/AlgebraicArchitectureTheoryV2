import Formal.SHIGURE.Part6.RepairObservation.Regular.Chart

/-! # The regular operation formula in Proposition 21.13

## Implementation notes

The same operation formula makes sense over the chart ring, its response
locus and all their coefficient algebras. The ordered operations on the
primitive references use only the regular correction and the original
input. Further coefficient changes preserve the states, responses and
result simultaneously.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network RepairCharts
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U T k I N A J : Type*} [CommRing R] [CommRing U] [CommRing T] [Field k]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  (D : Data R I N A J K)

/-- Each original edge commutes with specialization on arbitrary states. -/
theorem map_edge (φ : R →+* U) (v : N → R) (e : Edge V) (a : A → R) :
    φ.toAddMonoidHom.compLeft A (D.network.edge v e a) =
      (D.change φ).network.edge (φ.toAddMonoidHom.compLeft N v) e
        (φ.toAddMonoidHom.compLeft A a) := by
  rw [D.edge_apply, (D.change φ).edge_apply, map_add, map_add, compLeft_mulVec,
    compLeft_mulVec]
  rfl

variable [Fintype (Edge V)] [DecidableEq (Edge V)]
  (B : Layout K) (S : Set B.Candidate) [DecidablePred (· ∈ enabled B S)]
  [Fintype ↥(enabled B S)] {t : PrimeSpectrum R} (p : (D.equations B S).Pivots t)

/-- Apply the common chart correction to the operation of the given input. -/
def operation (φ : R →+* U) (y : J → U) (v : N → U) (e : Edge V) (a : A → U) : A → U :=
  spread B S U A (p.correction φ y) e + (D.change φ).network.edge v e a

/-- The original operation is retained on each fixed or forbidden edge. -/
theorem operation_unchanged (φ : R →+* U) (y : J → U) (v : N → U) (e : Edge V)
    (he : e ∈ B.P.edges ∨ ∃ c : B.Candidate, c ∉ S ∧ c.val = e) (a : A → U) :
    D.operation B S p φ y v e a = (D.change φ).network.edge v e a := by
  have hn : e ∉ enabled B S := by
    rcases he with hf | ⟨c,hc,rfl⟩
    · exact fixed_disabled B S _ hf
    · exact forbidden_disabled B S c hc
  rw [operation, spread_zero B S _ e hn, zero_add]

/-- The entire operation specializes, including its dependence on the
response and on the current input and state. -/
theorem operation_map (φ : R →+* U) (hφ : Realizes p.conditions t φ)
    (ψ : U →+* T) (y : J → U) (v : N → U) (e : Edge V) (a : A → U) :
    ψ.toAddMonoidHom.compLeft A (D.operation B S p φ y v e a) =
      D.operation B S p (ψ.comp φ) (ψ ∘ y) (ψ ∘ v) e (ψ ∘ a) := by
  have hs := congrFun (map_spread B S ψ (p.correction φ y)) e
  rw [Function.comp_apply, p.map_correction φ hφ] at hs
  rw [operation, map_add, hs, (D.change φ).map_edge]
  rfl

variable [Fintype (Rows I A B)] [Fintype J] [DecidableEq (Rows I A B)] [DecidableEq J]

/-- In particular the state returned by an actual restored repair over a
field specializes to the regular formula over every further algebra. -/
theorem restored_map
    (num : ∀ w, ((D.equations B S).atPoint t).L *ᵥ w = 0 →
      ((D.equations B S).atPoint t).O *ᵥ w = 0 →
      ((D.equations B S).atPoint t).B *ᵥ w = 0)
    (φ : R →+* k) (hφ : Realizes p.conditions t φ)
    (aligned : D.Aligned) (L : Edge V → (A → k) ≃ᵃ[k] (A → k))
    (y : J → k) (v : N → k) (hv : (D.change φ).Valid B v)
    (hy : (fun j => (D.change φ).network.read v ((D.change φ).probe j)) = y)
    (ok : p.correctionBlock.residual ((D.equations B S).map φ).D (p.rhs φ y) = 0)
    (ψ : k →+* T) (e : Edge V) (a : A → k) :
    ψ.toAddMonoidHom.compLeft A ((show (A → k) ≃ᵃ[k] (A → k) from
      (D.restore B S p num φ hφ aligned L y v hv hy ok).op e) a) =
      D.operation B S p (ψ.comp φ) (ψ ∘ y) (ψ ∘ v) e (ψ ∘ a) := by
  rw [D.restore_apply B S]
  exact D.operation_map B S p φ hφ ψ y v e a

end SHIGURE.Ariadne.Regular.Data
