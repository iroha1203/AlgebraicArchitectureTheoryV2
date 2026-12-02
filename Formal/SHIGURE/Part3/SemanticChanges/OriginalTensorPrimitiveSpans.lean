import Formal.SHIGURE.Part3.SemanticChanges.OriginalProgramAlgebra
import Formal.SHIGURE.Part2.Tensor.DomainStructures
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Original primitive spans for specified-domain tensor modules

At fixed coefficients, the named heads of the original program algebra use
the linear maps and the specified submodules of Construction 4.8. The equations
below read their graphs on arbitrary test modules. A test of a partial head
uses one linear lift for both the input inclusion and the output value.

## Implementation notes

The total heads use the named Part II tensor expressions. The partial head
retains the model's displayed submodule and its value on that whole submodule.
Using only pure tensor points would omit the factorization of generalized inputs
through this domain. An application composes the displayed argument span with
the supplied head span using the pullback of their participating legs.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.OriginalProgram.SpecifiedTensor

open ProgramTerm

variable {R : Type u} [CommRing R] {S : Signature.{u}}
variable (A : TensorDomainStructure R S) {Z : ModuleCat.{u} R}

/-- The identity domain imposes no guard on the output of the displayed total arrow. -/
private theorem totalSpan_holds_iff {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (x : Z ⟶ X) (y : Z ⟶ Y) :
    (StageValue.ofAmbient (⟨MonoOver.mk (𝟙 X), f⟩ : AmbientPartial X Y)).holds x y ↔
      x ≫ f = y := by
  change (∃ k : Z ⟶ X, k ≫ 𝟙 X = x ∧ k ≫ f = y) ↔ x ≫ f = y
  constructor
  · rintro ⟨k, hk, hy⟩
    rw [Category.comp_id] at hk
    simpa only [hk] using hy
  · intro hy
    exact ⟨x, Category.comp_id x, hy⟩

/-- The actual total head evaluates the named Part II expression on every test module. -/
theorem actualTotal_holds_iff (f : S.Total)
    (x : Z ⟶ (TensorShape.arguments (S.totalArity f).inputs).module A.toTensorStructure)
    (y : Z ⟶ A.carrier (S.totalArity f).output) :
    (StageValue.ofAmbient (actualHead (TensorDomainStructure.rule R S) A (.total f))).holds x y ↔
      x ≫ ModuleCat.ofHom ((TensorExpression.total (R := R) (sig := S) f).eval A.toTensorStructure) = y :=
  totalSpan_holds_iff _ x y

/-- The actual quantity head evaluates the named Part II expression on every test module. -/
theorem actualQuantity_holds_iff (q : S.Quantity)
    (x : Z ⟶ (TensorShape.arguments (S.quantityArity q).inputs).module A.toTensorStructure)
    (y : Z ⟶ A.carrier (S.quantityArity q).output) :
    (StageValue.ofAmbient (actualHead (TensorDomainStructure.rule R S) A (.quantity q))).holds x y ↔
      x ≫ ModuleCat.ofHom ((TensorExpression.quantity (R := R) (sig := S) q).eval A.toTensorStructure) = y :=
  totalSpan_holds_iff _ x y

/-- A partial head uses the same linear lift for the specified domain and its value. -/
theorem actualPartial_holds_iff (p : S.Partial)
    (x : Z ⟶ (TensorShape.arguments (S.partialArity p).inputs).module A.toTensorStructure)
    (y : Z ⟶ A.carrier (S.partialArity p).output) :
    (StageValue.ofAmbient (actualHead (TensorDomainStructure.rule R S) A (.partialOp p))).holds x y ↔
      ∃ k : Z →ₗ[R] A.dom p, (A.dom p).subtype.comp k = x.hom ∧
        (A.partialValue p).comp k = y.hom := by
  change (∃ k : Z ⟶ ModuleCat.of R (A.dom p),
    k ≫ ModuleCat.ofHom (A.dom p).subtype = x ∧
      k ≫ ModuleCat.ofHom (A.partialValue p) = y) ↔ _
  constructor
  · rintro ⟨k, hx, hy⟩
    exact ⟨k.hom, congrArg ModuleCat.Hom.hom hx, congrArg ModuleCat.Hom.hom hy⟩
  · rintro ⟨k, hx, hy⟩
    exact ⟨ModuleCat.ofHom k, ModuleCat.hom_ext hx, ModuleCat.hom_ext hy⟩

/-- A categorical lift through a submodule inclusion is a linear lift into that submodule. -/
private theorem submodule_factors_iff {X : ModuleCat.{u} R} (P : Submodule R X)
    (x : Z ⟶ X) :
    (∃ k : Z ⟶ ModuleCat.of R P, k ≫ ModuleCat.ofHom P.subtype = x) ↔
      ∃ k : Z →ₗ[R] P, P.subtype.comp k = x.hom :=
  ⟨fun ⟨k, h⟩ => ⟨k.hom, congrArg ModuleCat.Hom.hom h⟩,
    fun ⟨k, h⟩ => ⟨ModuleCat.ofHom k, ModuleCat.hom_ext h⟩⟩

/-- The original relation mono tests factorization through the specified relation submodule. -/
theorem actualRelation_factors_iff (j : S.Rel)
    (x : Z ⟶ (TensorShape.arguments (S.relInputs j)).module A.toTensorStructure) :
    (∃ k : Z ⟶ (actualPredicate (TensorDomainStructure.rule R S) A (.relation j)).obj.left,
      k ≫ (actualPredicate (TensorDomainStructure.rule R S) A (.relation j)).arrow = x) ↔
      ∃ k : Z →ₗ[R] A.rel j, (A.rel j).subtype.comp k = x.hom := by
  change (∃ k : Z ⟶ ModuleCat.of R (A.rel j),
    k ≫ ModuleCat.ofHom (A.rel j).subtype = x) ↔ _
  exact submodule_factors_iff (X := (TensorShape.arguments (S.relInputs j)).module
    A.toTensorStructure) (A.rel j) x

/-- The original domain mono tests factorization through the specified guard submodule. -/
theorem actualDomain_factors_iff (p : S.Partial)
    (x : Z ⟶ (TensorShape.arguments (S.partialArity p).inputs).module A.toTensorStructure) :
    (∃ k : Z ⟶ (actualPredicate (TensorDomainStructure.rule R S) A (.domain p)).obj.left,
      k ≫ (actualPredicate (TensorDomainStructure.rule R S) A (.domain p)).arrow = x) ↔
      ∃ k : Z →ₗ[R] A.dom p, (A.dom p).subtype.comp k = x.hom := by
  change (∃ k : Z ⟶ ModuleCat.of R (A.dom p),
    k ≫ ModuleCat.ofHom (A.dom p).subtype = x) ↔ _
  exact submodule_factors_iff (X := (TensorShape.arguments (S.partialArity p).inputs).module
    A.toTensorStructure) (A.dom p) x

/-- The application graph composes the actual argument span with any supplied head span. -/
theorem cut_holds_iff {X Y W : ModuleCat.{u} R}
    (args : AmbientPartial X Y) (head : AmbientPartial Y W) (x : Z ⟶ X) (z : Z ⟶ W) :
    (StageValue.ofAmbient (args.comp head)).holds x z ↔
      ∃ y : Z ⟶ Y, (StageValue.ofAmbient args).holds x y ∧
        (StageValue.ofAmbient head).holds y z :=
  args.stageGraph_comp_iff head x z

/-- Cutting with the actual total head postcomposes every defined argument value by its named map. -/
theorem cut_total_holds_iff {X : ModuleCat.{u} R} (f : S.Total)
    (args : AmbientPartial X ((TensorShape.arguments (S.totalArity f).inputs).module
      A.toTensorStructure)) (x : Z ⟶ X) (z : Z ⟶ A.carrier (S.totalArity f).output) :
    (StageValue.ofAmbient (args.comp (actualHead (TensorDomainStructure.rule R S) A
      (.total f)))).holds x z ↔
      ∃ y, (StageValue.ofAmbient args).holds x y ∧
        y ≫ ModuleCat.ofHom ((TensorExpression.total (R := R) (sig := S) f).eval A.toTensorStructure) = z :=
  (cut_holds_iff args _ x z).trans (exists_congr fun y =>
    and_congr Iff.rfl (actualTotal_holds_iff A f y z))

/-- Cutting with the actual quantity head applies its designated map to the computed arguments. -/
theorem cut_quantity_holds_iff {X : ModuleCat.{u} R} (q : S.Quantity)
    (args : AmbientPartial X ((TensorShape.arguments (S.quantityArity q).inputs).module
      A.toTensorStructure)) (x : Z ⟶ X) (z : Z ⟶ A.carrier (S.quantityArity q).output) :
    (StageValue.ofAmbient (args.comp (actualHead (TensorDomainStructure.rule R S) A
      (.quantity q)))).holds x z ↔
      ∃ y, (StageValue.ofAmbient args).holds x y ∧
        y ≫ ModuleCat.ofHom ((TensorExpression.quantity (R := R) (sig := S) q).eval A.toTensorStructure) = z :=
  (cut_holds_iff args _ x z).trans (exists_congr fun y =>
    and_congr Iff.rfl (actualQuantity_holds_iff A q y z))

/-- A cut by an actual partial head first computes the arguments, then uses a lift into its guard. -/
theorem cut_partial_holds_iff {X : ModuleCat.{u} R} (p : S.Partial)
    (args : AmbientPartial X ((TensorShape.arguments (S.partialArity p).inputs).module
      A.toTensorStructure)) (x : Z ⟶ X) (z : Z ⟶ A.carrier (S.partialArity p).output) :
    (StageValue.ofAmbient (args.comp (actualHead (TensorDomainStructure.rule R S) A
      (.partialOp p)))).holds x z ↔
      ∃ y, (StageValue.ofAmbient args).holds x y ∧
        ∃ k : Z →ₗ[R] A.dom p, (A.dom p).subtype.comp k = y.hom ∧
          (A.partialValue p).comp k = z.hom :=
  (cut_holds_iff args _ x z).trans (exists_congr fun y =>
    and_congr Iff.rfl (actualPartial_holds_iff A p y z))

end SHIGURE.SemanticChanges.OriginalProgram.SpecifiedTensor
