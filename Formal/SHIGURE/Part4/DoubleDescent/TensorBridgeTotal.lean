import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeRead

/-! # Preservation of total operations and quantities under tensor decomposition -/

noncomputable section
namespace SHIGURE.TensorBridge
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl
open SheafBridge (includeSort inclusion retained)

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}

/-- Precomposing both interpretations with their ordered input comparisons
preserves and reflects the square for any map on the output. -/
private theorem input_square_iff {I J : Type u} (g : I → J) {E F : J → S.Modules}
    (m : ∀ j, E j ⟶ F j) {Γ : List I} {Δ : List J} (e : Γ.map g = Δ)
    {X Y : S.Modules} (a : tensorModules E Δ ⟶ X) (b : tensorModules F Δ ⟶ Y)
    (o : X ⟶ Y) :
    ((atInputs g E e).hom ≫ a) ≫ o =
        tensorModulesMap (fun i => m (g i)) Γ ≫ (atInputs g F e).hom ≫ b ↔
      a ≫ o = tensorModulesMap m Δ ≫ b := by
  rw [← Category.assoc (tensorModulesMap (fun i => m (g i)) Γ),
    natural g m e, Category.assoc, Category.assoc]
  exact cancel_epi (atInputs g E e).hom

variable {A B : Whole S U} (m : Maps (decompose A).carrier (decompose B).carrier)

/-- The square for a total operation can be checked in its own declaration scope. -/
theorem total_iff (f : Total U) :
    (rules S P (.total f.val)).Pres
      (X := cut (inside f.property) (decompose A).carrier)
      (Y := cut (inside f.property) (decompose B).carrier)
      ((decompose A).value _ f.property) ((decompose B).value _ f.property)
      (fun s h => m s (inside f.property h)) ↔
      (TensorDomains.original A.obj).obj.total f ≫
        (m _ ((signature U).totalArity f).output.property).hom =
      tensorModulesMap (fun s : SortName U => (m s.val s.property).hom)
        ((signature U).totalArity f).inputs ≫ (TensorDomains.original B.obj).obj.total f :=
  input_square_iff (includeSort (inside f.property))
    (E := TensorDomains.carrier A.obj) (F := TensorDomains.carrier B.obj)
    (fun s => (m s.val s.property).hom)
    (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity ⟨f.val, retained _⟩))
    ((TensorDomains.original A.obj).obj.total f) ((TensorDomains.original B.obj).obj.total f)
    (m _ ((signature U).totalArity f).output.property).hom

/-- The same comparison detects preservation of each multilinear quantity. -/
theorem quantity_iff (q : Quantity U) :
    (rules S P (.quantity q.val)).Pres
      (X := cut (inside q.property) (decompose A).carrier)
      (Y := cut (inside q.property) (decompose B).carrier)
      ((decompose A).value _ q.property) ((decompose B).value _ q.property)
      (fun s h => m s (inside q.property h)) ↔
      (TensorDomains.original A.obj).obj.quantity q ≫
        (m _ ((signature U).quantityArity q).output.property).hom =
      tensorModulesMap (fun s : SortName U => (m s.val s.property).hom)
        ((signature U).quantityArity q).inputs ≫ (TensorDomains.original B.obj).obj.quantity q :=
  input_square_iff (includeSort (inside q.property))
    (E := TensorDomains.carrier A.obj) (F := TensorDomains.carrier B.obj)
    (fun s => (m s.val s.property).hom)
    (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity ⟨q.val, retained _⟩))
    ((TensorDomains.original A.obj).obj.quantity q) ((TensorDomains.original B.obj).obj.quantity q)
    (m _ ((signature U).quantityArity q).output.property).hom

end SHIGURE.TensorBridge
