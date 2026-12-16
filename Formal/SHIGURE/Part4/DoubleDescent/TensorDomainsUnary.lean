import Formal.SHIGURE.Part4.DoubleDescent.TensorDomainsRead

/-! # The unary squares for a relation and a partial operation -/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u
variable {X : Scheme.{u}} {sig : Signature.{u}}

/-- The right unit isomorphism identifies the tensor square of a
unary symbol with the ordinary linear square on its source. -/
private theorem unary_iff {D E M N : X.Modules} (i : D ⟶ E) (j : M ⟶ N)
    (a : tensorModule D (unitModule X) ⟶ M) (b : tensorModule E (unitModule X) ⟶ N) :
    a ≫ j = tensorModuleMap i (𝟙 (unitModule X)) ≫ b ↔
      ((tensorModuleRightUnit D).inv ≫ a) ≫ j = i ≫ (tensorModuleRightUnit E).inv ≫ b := by
  conv_rhs => rw [← cancel_epi (tensorModuleRightUnit D).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (tensorModuleRightUnit D).hom i, ← tensorModuleRightUnit_naturality,
    Category.assoc, Iso.hom_inv_id_assoc]

variable {A B : Presentation X sig} (f : ∀ s : Sorts sig, A.obj.carrier s ⟶ B.obj.carrier s)

/-- A map on domains respects the specified embeddings. -/
theorem embed_iff (d : Slot sig) :
    A.obj.total (Sum.inr (Sum.inr (Sum.inl d))) ≫ f (.inr (.inl d)) =
      tensorModulesMap f [.inr (.inr d)] ≫ B.obj.total (Sum.inr (Sum.inr (Sum.inl d))) ↔
    embed A d ≫ f (.inr (.inl d)) = f (.inr (.inr d)) ≫ embed B d :=
  unary_iff (f (.inr (.inr d))) (f (.inr (.inl d)))
    (A.obj.total (Sum.inr (Sum.inr (Sum.inl d)))) (B.obj.total (Sum.inr (Sum.inr (Sum.inl d))))

/-- The unary symbol representing a partial operation tests preservation
exactly on the specified domain. -/
theorem value_iff (p : sig.Partial) :
    A.obj.total (Sum.inr (Sum.inr (Sum.inr p))) ≫ f (.inl (sig.partialArity p).output) =
      tensorModulesMap f [.inr (.inr (.inr p))] ≫
        B.obj.total (Sum.inr (Sum.inr (Sum.inr p))) ↔
    value A p ≫ f (.inl (sig.partialArity p).output) = f (.inr (.inr (.inr p))) ≫ value B p :=
  unary_iff (f (.inr (.inr (.inr p)))) (f (.inl (sig.partialArity p).output))
    (A.obj.total (Sum.inr (Sum.inr (Sum.inr p)))) (B.obj.total (Sum.inr (Sum.inr (Sum.inr p))))

end SHIGURE.TensorDomains
