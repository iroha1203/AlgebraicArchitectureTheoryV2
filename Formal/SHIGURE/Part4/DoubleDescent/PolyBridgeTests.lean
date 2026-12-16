import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeSquare

/-! # Preservation of total operations and quantities in the declaration comparison -/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
open SheafBridge (includeSort inclusion)

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}
  {A B : Whole r b S U} (m : Maps (decompose A).carrier (decompose B).carrier)

/-- The all-test square for a total operation can be checked in the declaration scope. -/
theorem total_iff (f : Total U) :
    (rules S P r b (.total f.val)).Pres
      (X := cut (inside f.property) (decompose A).carrier)
      (Y := cut (inside f.property) (decompose B).carrier)
      ((decompose A).value _ f.property) ((decompose B).value _ f.property)
      (fun s h => m s (inside f.property h)) ↔
      (A.str.total f).comp
        (SheafNaturalMap.ofModuleHom (m _ ((signature U).totalArity f).output.property).hom) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap
        (fun s : SortName U => (m s.val s.property).hom)
        ((signature U).totalArity f).inputs)).comp (B.str.total f) :=
  square_iff (totalIso A f) (totalIso B f) _ _
    (m _ ((signature U).totalArity f).output.property).hom
    (natural (includeSort (inside f.property)) (E := A.str.carrier) (F := B.str.carrier)
      (fun s => (m s.val s.property).hom)
      (congrArg Arity.inputs ((inclusion (inside f.property)).totalArity
        ⟨f.val, SheafBridge.retained _⟩)))
    ⟨A.str.total f, A.bounded.1 f⟩ ⟨B.str.total f, B.bounded.1 f⟩
    (inputs_finiteLocallyFree _ (fun s => bundle A (includeSort (inside f.property) s)))
    (polynomialInputModule_finiteLocallyFree A.str.carrier _ (fun s => (A.carrierRank s).1))
    (A.carrierRank ((signature U).totalArity f).output).1
    (inputs_finiteLocallyFree _ (fun s => bundle B (includeSort (inside f.property) s)))
    (polynomialInputModule_finiteLocallyFree B.str.carrier _ (fun s => (B.carrierRank s).1))
    (B.carrierRank ((signature U).totalArity f).output).1

/-- The all-test square for a quantity can be checked in the declaration scope. -/
theorem quantity_iff (q : Quantity U) :
    (rules S P r b (.quantity q.val)).Pres
      (X := cut (inside q.property) (decompose A).carrier)
      (Y := cut (inside q.property) (decompose B).carrier)
      ((decompose A).value _ q.property) ((decompose B).value _ q.property)
      (fun s h => m s (inside q.property h)) ↔
      (A.str.quantity q).comp
        (SheafNaturalMap.ofModuleHom (m _ ((signature U).quantityArity q).output.property).hom) =
      (SheafNaturalMap.ofModuleHom (polynomialInputModuleMap
        (fun s : SortName U => (m s.val s.property).hom)
        ((signature U).quantityArity q).inputs)).comp (B.str.quantity q) :=
  square_iff (quantityIso A q) (quantityIso B q) _ _
    (m _ ((signature U).quantityArity q).output.property).hom
    (natural (includeSort (inside q.property)) (E := A.str.carrier) (F := B.str.carrier)
      (fun s => (m s.val s.property).hom)
      (congrArg Arity.inputs ((inclusion (inside q.property)).quantityArity
        ⟨q.val, SheafBridge.retained _⟩)))
    ⟨A.str.quantity q, A.bounded.2 q⟩ ⟨B.str.quantity q, B.bounded.2 q⟩
    (inputs_finiteLocallyFree _ (fun s => bundle A (includeSort (inside q.property) s)))
    (polynomialInputModule_finiteLocallyFree A.str.carrier _ (fun s => (A.carrierRank s).1))
    (A.carrierRank ((signature U).quantityArity q).output).1
    (inputs_finiteLocallyFree _ (fun s => bundle B (includeSort (inside q.property) s)))
    (polynomialInputModule_finiteLocallyFree B.str.carrier _ (fun s => (B.carrierRank s).1))
    (B.carrierRank ((signature U).quantityArity q).output).1

end SHIGURE.PolyBridge
