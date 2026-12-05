import Formal.SHIGURE.Part1.FixedModels

/-! # Whole fixed-model arrows determined on all variable sorts

Definition 2.2 already determines every fixed component as the original
identity carrier cast. Thus complete arrow extensionality needs only all
remaining sort components. This API applies to arbitrary actual fixed
models and their original arrows, including empty carriers.
-/

universe u

namespace SHIGURE.FixedModel.Hom

open CategoryTheory

/-- Definition 2.2 arrow API: equality on every original variable-sort value determines the entire actual fixed-model arrow. -/
theorem ext_variable {T : Theory.{u}} {K : Signature.{u}} {names : Subsignature K T.signature}
    {D : Structure K} {A B : FixedModel T names D} {g h : FixedModel.Hom A B}
    (points : ∀ s, s ∉ Set.range names.val.onSort → ∀ x : A.model.obj.carrier s,
      g.modelHom.hom.onSort s x = h.modelHom.hom.onSort s x) : g = h := by
  classical
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  by_cases fixed : s ∈ Set.range names.val.onSort
  · obtain ⟨k, rfl⟩ := fixed
    exact (g.fixes k x).trans (h.fixes k x).symm
  · exact points s fixed x

end SHIGURE.FixedModel.Hom
