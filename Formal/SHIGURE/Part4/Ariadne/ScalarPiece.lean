import Formal.SHIGURE.Part4.Ariadne.ScalarData

/-! # Linear restriction and zero extension in Theorem 11.7

The ambient differential is restricted after zero extension exactly
as in Construction 11.2. Extension is used only as a linear map of
vector spaces in one degree.
-/

noncomputable section
namespace SHIGURE.Ariadne.Scalar
open Piece
universe o u v w t
variable (k : Type o) [Field k] {I : Type u} {J : Type v}
  (A : I → Type w) [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  (B : J → Type t) [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]

/-- Linear projection to the retained coordinates. -/
def projection (U : Set I) : (∀ i, A i) →ₗ[k] Values A U :=
  { cut A U with map_smul' := fun _ _ => rfl }

/-- Zero extension without changing the original coordinate names. -/
def extension (U : Set I) : Values A U →ₗ[k] (∀ i, A i) :=
  { extend A U with
    map_smul' := by
      intro r a
      change extend A U (r • a) = r • extend A U a
      funext i
      rw [Pi.smul_apply]
      by_cases hi : i ∈ U
      · rw [extend_mem A _ hi, extend_mem A _ hi]
        rfl
      · rw [extend_out A _ hi, extend_out A _ hi, smul_zero] }

/-- The linear projection splits by this same extension. -/
theorem projection_extension (U : Set I) (a : Values A U) :
    projection k A U (extension k A U a) = a := cut_extend A a

variable {A B}

/-- The restriction of a linear map in the actual closed-piece construction. -/
def localize (d : (∀ i, A i) →ₗ[k] (∀ j, B j)) (U : Set I) (W : Set J) :
    Values A U →ₗ[k] Values B W :=
  (projection k B W).comp (d.comp (extension k A U))

/-- Forgetting the scalar action gives the additive map used for the local complex. -/
theorem localize_apply (d : (∀ i, A i) →ₗ[k] (∀ j, B j)) (U : Set I) (W : Set J)
    (a : Values A U) : localize k d U W a = localMap d.toAddMonoidHom U W a := rfl

end SHIGURE.Ariadne.Scalar
