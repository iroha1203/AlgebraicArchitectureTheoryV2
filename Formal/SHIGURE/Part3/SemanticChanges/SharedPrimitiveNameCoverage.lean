import Formal.SHIGURE.Part3.SemanticChanges.SharedPrimitiveNames

/-! # Every shared primitive name belongs to an original endpoint

Construction 7.5 identifies the fixed images and keeps the remaining names
independent. The two original images jointly exhaust every literal name;
this supplies uniform preservation proofs for all primitive families.
-/

universe u v w
namespace SHIGURE.SemanticChanges.SharedPrimitiveNames
variable {A : Type u} {B : Type v} {C : Type w}

/-- Construction 7.5 API: the two endpoint name images exhaust the literal shared names. -/
theorem left_or_right (f : A → B) (g : A → C) (hf : Function.Injective f)
    (n : Shared f g) : (∃ b, left f g b = n) ∨ (∃ c, right f g c = n) := by
  cases n with
  | inl a => exact Or.inl ⟨f a, left_fixed f g hf a⟩
  | inr n =>
    cases n with
    | inl b => exact Or.inl ⟨b.val, left_nonfixed f g b⟩
    | inr c => exact Or.inr ⟨c.val, right_nonfixed f g c⟩

end SHIGURE.SemanticChanges.SharedPrimitiveNames
