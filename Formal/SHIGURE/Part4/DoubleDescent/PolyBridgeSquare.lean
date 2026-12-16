import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeRead

/-! # Comparing the all-test preservation equations of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl
open SheafBridge (includeSort inclusion)

universe u
variable {S : Scheme.{u}} {I J O I' J' O' : S.Modules} {n : ℕ}

/-- Test the retyped operation at an arbitrary point. -/
theorem readValue_app (e : I ≅ J) (hI : IsFiniteLocallyFreeModule I)
    (hJ : IsFiniteLocallyFreeModule J) (hO : IsFiniteLocallyFreeModule O)
    (a : Bounded J O n) (T : Scheme.{u}) (p : T ⟶ S) (x : ModulePoint I p) :
    (readValue e hI hJ hO a).val.app T p x =
      a.val.app T p (x ≫ (Scheme.Modules.pullback p).map e.hom) := rfl

/-- Changing the input twice by opposite isomorphisms recovers the operation. -/
theorem readValue_twice (e : I ≅ J) (hI : IsFiniteLocallyFreeModule I)
    (hJ : IsFiniteLocallyFreeModule J) (hO : IsFiniteLocallyFreeModule O)
    (a : Bounded I O n) :
    readValue e hI hJ hO (readValue e.symm hJ hI hO a) = a := by
  apply Subtype.ext
  apply SheafNaturalMap.ext
  intro T p x
  rw [readValue_app, readValue_app, Iso.symm_hom, Category.assoc,
    Iso.map_hom_inv_id, Category.comp_id]

/-- The declaration equation is precisely the equality of natural maps
required by the coefficient category on a single primitive. -/
theorem square_iff (e : I ≅ J) (e' : I' ≅ J')
    (f : I ⟶ I') (g : J ⟶ J') (o : O ⟶ O') (comm : f ≫ e'.hom = e.hom ≫ g)
    (a : Bounded J O n) (b : Bounded J' O' n)
    (hI : IsFiniteLocallyFreeModule I) (hJ : IsFiniteLocallyFreeModule J)
    (hO : IsFiniteLocallyFreeModule O) (hI' : IsFiniteLocallyFreeModule I')
    (hJ' : IsFiniteLocallyFreeModule J') (hO' : IsFiniteLocallyFreeModule O') :
    Square (readValue e hI hJ hO a) (readValue e' hI' hJ' hO' b) f o ↔
      a.val.comp (SheafNaturalMap.ofModuleHom o) =
        (SheafNaturalMap.ofModuleHom g).comp b.val := by
  have apply_comm (T : Scheme.{u}) (p : T ⟶ S) (x : ModulePoint I p) :
      (x ≫ (Scheme.Modules.pullback p).map f) ≫ (Scheme.Modules.pullback p).map e'.hom =
      (x ≫ (Scheme.Modules.pullback p).map e.hom) ≫ (Scheme.Modules.pullback p).map g := by
    rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, comm,
      CategoryTheory.Functor.map_comp]
  constructor
  · intro h
    apply SheafNaturalMap.ext
    intro T p y
    have k := h T p (y ≫ (Scheme.Modules.pullback p).map e.inv)
    rw [readValue_app, readValue_app, apply_comm, Category.assoc y, Iso.map_inv_hom_id,
      Category.comp_id] at k
    exact k
  · intro h T p x
    rw [readValue_app, readValue_app, apply_comm]
    exact congrArg (fun u => u.app T p (x ≫ (Scheme.Modules.pullback p).map e.hom)) h

end SHIGURE.PolyBridge
