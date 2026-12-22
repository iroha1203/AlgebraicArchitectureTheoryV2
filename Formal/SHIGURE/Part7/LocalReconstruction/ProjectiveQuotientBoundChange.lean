import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientBounds

/-! # Coefficient transport of the two degree requirements

## Implementation notes

Restriction of polynomial tests preserves the degree estimate on each
original element. To get the bound on every new linear form, we use the
canonical tensor presentation of the changed dual and closure under sums
and scalar multiples. Both arguments apply without a flatness assumption.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open SymmetricAlgebra
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {P Q : Presentation R} {d : ℕ}

/-- Extend an arbitrary ambient representative without increasing its degree. -/
theorem Presentation.extend_bounded {p : Sym R P.ambient} (h : p ∈ P.bounded d) :
    P.extendSym S p ∈ (P.change S).bounded d := by
  intro T _ _ n e he
  letI : Algebra R T := Algebra.compHom T (algebraMap R S)
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let k := (e.restrictScalars R).comp (P.extendSym S)
  have hk (l : Module.Dual R P.ambient) : (k (ι R _ l)).totalDegree ≤ 1 := by
    change (e (P.extendSym S (ι R _ l))).totalDegree ≤ 1
    rw [P.extendSym_ι]
    exact he _
  exact h T n k hk

/-- Testing transported linear forms suffices for a submodule condition on
the whole changed dual, including all new linear combinations. -/
theorem Presentation.extend_test {N : Type u} [AddCommGroup N] [Module S N]
    (f : Module.Dual S (P.change S).ambient →ₗ[S] N) (U : Submodule S N)
    (h : ∀ l, f (P.extendForm S l) ∈ U) : ∀ t, f t ∈ U := by
  intro t
  obtain ⟨x, rfl⟩ := (P.extendDual S).surjective t
  let k := f.comp (P.extendDual S).toLinearMap
  change k x ∈ U
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact U.zero_mem
  | add x y hx hy => rw [map_add]; exact U.add_mem hx hy
  | tmul s l =>
    have e : s ⊗ₜ[R] l = s • ((1 : S) ⊗ₜ[R] l) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul]
    exact U.smul_mem s (h l)

/-- The original solution tests with bounded classes stay bounded after
specialization to any algebra. -/
theorem Graph.HasBound.change {G : Graph P Q} (h : G.HasBound d) :
    (G.change S).HasBound d := by
  apply Presentation.extend_test S (P := Q)
    ((G.change S).pull.toLinearMap.comp (Q.change S).coord) ((P.change S).classes d)
  intro l
  obtain ⟨p, hp, hd⟩ := (G.hasBound_iff d).mp h l
  exact ⟨P.extendSym S p, Presentation.extend_bounded S hd,
    ((G.change S).represents_iff _ _).mp (hp.change S)⟩

/-- The designated ambient polynomial itself, prior to taking a class, also
satisfies the prescribed degree condition after any coefficient change. -/
theorem Ambient.HasBound.change {F : Ambient P Q} (h : F.HasBound d) :
    (F.change S).HasBound d := by
  apply Presentation.extend_test S (P := Q)
    ((ambientPull (P.change S) (Q.change S) (F.change S).operation).toLinearMap.comp (ι S _))
    ((P.change S).bounded d)
  intro l
  change ambientPull (P.change S) (Q.change S) (F.change S).operation
    (ι S _ (Q.extendForm S l)) ∈ (P.change S).bounded d
  have hc : ι S (Module.Dual S (Q.change S).ambient) (Q.extendForm S l) =
      Q.extendSym S (ι R _ l) := (Q.extendSym_ι S l).symm
  rw [F.change_operation S, hc, extendAmbient_apply]
  exact Presentation.extend_bounded S (h l)

namespace Frame

/-- Every local free quotient graph inherits the existential bound. -/
theorem local_bound {G : Graph P Q} (h : G.HasBound d)
    (B : Frame (P.change S)) (D : Frame (Q.change S)) :
    (B.graphs D (G.change S)).HasBound d :=
  (B.hasBound_iff D _ d).mpr (h.change S)

/-- Every specified local operation inherits the full ambient bound. -/
theorem local_retained {F : Ambient P Q} (h : F.HasBound d)
    (B : Frame (P.change S)) (D : Frame (Q.change S)) :
    ∀ i, ((B.retained D (F.change S)).operation.polynomial i).totalDegree ≤ d :=
  (B.retained_bound_iff D _ d).mpr (h.change S)

end Frame

end

end SHIGURE.Reconstruction.ProjectiveEquation
