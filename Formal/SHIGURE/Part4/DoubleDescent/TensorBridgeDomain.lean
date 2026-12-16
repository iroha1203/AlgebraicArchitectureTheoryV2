import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeRead

/-! # Preservation of tensor domains in Setting 10.1

Reindexing changes the ambient input tensor alone. The same morphism
between the specified domains serves in both presentations, including
in the square for the value of a partial operation.
-/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)
open scoped ZeroObject

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}

/-- Postcomposition with the target input comparison recovers the
original square for a given map of domains. -/
private theorem domain_square_iff {I J : Type u} (g : I → J) {E F : J → S.Modules}
    (f : ∀ j, E j ⟶ F j) {Γ : List I} {Δ : List J} (e : Γ.map g = Δ)
    {D D' : S.Modules} (a : D ⟶ tensorModules E Δ) (b : D' ⟶ tensorModules F Δ)
    (k : D ⟶ D') :
    (a ≫ (atInputs g E e).inv) ≫ tensorModulesMap (fun i => f (g i)) Γ =
      k ≫ b ≫ (atInputs g F e).inv ↔
    k ≫ b = a ≫ tensorModulesMap f Δ := by
  rw [← cancel_mono (atInputs g F e).hom]
  simp only [Category.assoc, natural g f e, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact eq_comm

variable {A B : Whole S U} (m : Maps (decompose A).carrier (decompose B).carrier)

/-- Preserving a partial operation means factoring the input map on its
domain and commuting with the value there along that very factor. -/
theorem partial_iff (p : Partial U) :
    (rules S P (.partialOp p.val)).Pres ((decompose A).value _ p.property)
      ((decompose B).value _ p.property) (fun s h => m s (inside p.property h)) ↔
    ∃ k : TensorDomains.domain A.obj (.inr p) ⟶ TensorDomains.domain B.obj (.inr p),
      k ≫ TensorDomains.inclusion B (.inr p) =
        TensorDomains.inclusion A (.inr p) ≫
          tensorModulesMap (fun s : SortName U => (m s.val s.property).hom)
            (TensorDomains.inputs (signature U) (.inr p)) ∧
      k ≫ TensorDomains.value B.obj p =
        TensorDomains.value A.obj p ≫ (m _ ((signature U).partialArity p).output.property).hom := by
  have square := domain_square_iff (includeSort (inside p.property))
    (E := TensorDomains.carrier A.obj) (F := TensorDomains.carrier B.obj)
    (fun s => (m s.val s.property).hom)
    (congrArg Arity.inputs ((inclusion (inside p.property)).partialArity ⟨p.val, retained _⟩))
    (TensorDomains.inclusion A (.inr p)) (TensorDomains.inclusion B (.inr p))
  constructor
  · rintro ⟨k, hk, hv⟩
    exact ⟨k, (square k).mp hk, hv.symm⟩
  · rintro ⟨k, hk, hv⟩
    exact ⟨k, (square k).mpr hk, hv.symm⟩

/-- A relation requires only the factorization through its inclusion.
The value square into the zero module always commutes. -/
theorem relation_iff (r : Rel U) :
    (rules S P (.relation r.val)).Pres ((decompose A).value _ r.property)
      ((decompose B).value _ r.property) (fun s h => m s (inside r.property h)) ↔
    ∃ k : TensorDomains.domain A.obj (.inl r) ⟶ TensorDomains.domain B.obj (.inl r),
      k ≫ TensorDomains.inclusion B (.inl r) =
        TensorDomains.inclusion A (.inl r) ≫
          tensorModulesMap (fun s : SortName U => (m s.val s.property).hom)
            (TensorDomains.inputs (signature U) (.inl r)) := by
  have square := domain_square_iff (includeSort (inside r.property))
    (E := TensorDomains.carrier A.obj) (F := TensorDomains.carrier B.obj)
    (fun s => (m s.val s.property).hom)
    ((inclusion (inside r.property)).relInputs ⟨r.val, retained _⟩)
    (TensorDomains.inclusion A (.inl r)) (TensorDomains.inclusion B (.inl r))
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, (square k).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (square k).mpr hk, (isZero_zero S.Modules).eq_of_tgt _ _⟩

end SHIGURE.TensorBridge
