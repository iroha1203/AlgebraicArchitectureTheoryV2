import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheaf
import Formal.SHIGURE.Part1.StructureCategory

/-! # Transport of arithmetic across linear isomorphisms on one test scheme -/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {X T T' : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

namespace SheafPolynomialStructure

variable {Y : Scheme.{u}} {A : SheafPolynomialStructure X sig} {B : SheafPolynomialStructure Y sig}
  {g : T ⟶ X} {f : T ⟶ Y} (c : k →+* Γ(X, ⊤)) (d : k →+* Γ(Y, ⊤))
  {Δ : List sig.SortType} {s : sig.SortType}

/-- An isomorphism induced by actual module morphisms preserves and reflects every Law
when the two maps of scalars agree on the test. No inverse linearity hypothesis is needed. -/
theorem satisfies_iff_testIso (e : A.toStructure T g ≅ B.toStructure T f)
    (a : ∀ t, (Scheme.Modules.pullback g).obj (A.carrier t) ⟶
      (Scheme.Modules.pullback f).obj (B.carrier t))
    (ha : ∀ t (x : ModulePoint (A.carrier t) g), e.hom.onSort t x = x ≫ a t)
    (hc : ∀ r, g.appTop.hom (c r) = f.appTop.hom (d r))
    (L : PolynomialLaw k sig Δ s) :
    (A.arithmetic c g).Satisfies L ↔ (B.arithmetic d f).Satisfies L := by
  have top (t) (x : ModulePoint (A.carrier t) g) :
      modulePointTopEquiv (B.carrier t) f (e.hom.onSort t x) =
        ((a t).val.app (op ⊤)).hom (modulePointTopEquiv (A.carrier t) g x) := by
    rw [ha, modulePointTopEquiv_apply, modulePointTopEquiv_apply]
    rfl
  have values (x : Assignment (A.toStructure T g).carrier Δ) (p : PolynomialTerm k sig Δ s) :
      e.hom.onSort s ((A.arithmetic c g).value x p) =
        (B.arithmetic d f).value (x.map e.hom.onSort) p := by
    apply CarrierArithmetic.value_map
    · intro t
      apply (modulePointTopEquiv (B.carrier t) f).injective
      rw [top, arithmetic_zero, arithmetic_zero, map_zero]
    · intro t x y
      apply (modulePointTopEquiv (B.carrier t) f).injective
      rw [top, arithmetic_add, arithmetic_add, top, top, map_add]
    · intro t r x
      apply (modulePointTopEquiv (B.carrier t) f).injective
      rw [top, arithmetic_scale, arithmetic_scale, top, map_smul, hc]
  constructor
  · intro h y
    have he := congrArg (e.hom.onSort s) (h (y.map e.inv.onSort))
    have hy : (y.map e.inv.onSort).map e.hom.onSort = y := Structure.assignment_hom_inv e.symm y
    rw [values, values, hy] at he
    exact he
  · intro h x
    apply (Structure.isoComponent e s).injective
    exact (values x L.left).trans ((h _).trans (values x L.right).symm)

end SheafPolynomialStructure
end SHIGURE.PolynomialRealizations
