import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderSemantic

/-!
# Naturality of first-order directions

Endomorphisms of the dual numbers over the residue field act by scaling
the infinitesimal. The action on the semantic object is the chart's own
coefficient operation.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open Jet RationalPoint
universe u₁ v₁ w₁
variable {k : Type u₁} [Field k]

/-- The pointed scalar map taking the infinitesimal to its given multiple. -/
def scale (c : k) : RingAt k 2 →ₐ[k] RingAt k 2 :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ 2) (Algebra.ofId k (RingAt k 2))
    (algebraMap k (RingAt k 2) c * eps k 2)
    (by rw [Polynomial.eval₂_X_pow, mul_pow, eps_pow, mul_zero])

/-- The infinitesimal coefficient transforms linearly. -/
theorem scale_jet (c a b : k) : scale c (jet a b) = jet a (c * b) := by
  have h : scale c (eps k 2) = algebraMap k (RingAt k 2) c * eps k 2 :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  unfold jet
  rw [map_add, map_mul, h, AlgHom.commutes, AlgHom.commutes, map_mul, mul_comm _ (algebraMap _ _ b),
    mul_assoc]

/-- Every pointed map of the dual numbers comes from a scalar. -/
theorem scale_exhaustive (φ : RingAt k 2 →ₐ[k] RingAt k 2)
    (h : (origin k 2 (by decide)).comp φ = origin k 2 (by decide)) :
    ∃ c : k, φ = scale c := by
  have he : origin k 2 (by decide) (φ (eps k 2)) = 0 :=
    (AlgHom.congr_fun h _).trans (origin_eps k 2 _)
  obtain ⟨c, hc⟩ := (origin_zero_iff k _).mp he
  refine ⟨c, AdjoinRoot.algHom_ext ?_⟩
  rw [Algebra.smul_def] at hc
  exact hc.trans (AdjoinRoot.liftAlgHom_root _ _ _ _).symm

variable {ι : Type u₁} {J : Type*} [Fintype ι] (x : ι → k)
  (I : Ideal (MvPolynomial ι k)) (f : J → MvPolynomial ι k)
  (hx : I ≤ pointIdeal x) (hf : localIdeal x (Ideal.span (Set.range f)) = localIdeal x I)

/-- The transformed direction is precisely postcomposition by the pointed map. -/
theorem realize_smul (c : k) (v : Directions x f) :
    (realize x I f hx hf (c • v)).val = (scale c).comp (realize x I f hx hf v).val := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change (realize x I f hx hf (c • v)).val (Ideal.Quotient.mk I (MvPolynomial.X i)) =
    scale c ((realize x I f hx hf v).val (Ideal.Quotient.mk I (MvPolynomial.X i)))
  rw [realize_X, realize_X, scale_jet]
  rfl

/-- Any natural coefficient interpretation sends a change of infinitesimal
parameter to the corresponding change of semantic deformation. -/
theorem semantic_smul {X : Type v₁} {Y : Type w₁}
    (e : ((MvPolynomial ι k ⧸ I) →ₐ[k] RingAt k 2) ≃ X)
    (r : ((MvPolynomial ι k ⧸ I) →ₐ[k] k) ≃ Y)
    (red : X → Y) (nat : ∀ g, r ((origin k 2 (by decide)).comp g) = red (e g))
    (c : k) (push : X → X) (hp : ∀ g, e ((scale c).comp g) = push (e g))
    (v : Directions x f) :
    (semantic x I f hx hf e r red nat (c • v)).val =
      push (semantic x I f hx hf e r red nat v).val := by
  change e (realize x I f hx hf (c • v)).val = push (e (realize x I f hx hf v).val)
  rw [realize_smul, hp]

end SHIGURE.FirstOrder
