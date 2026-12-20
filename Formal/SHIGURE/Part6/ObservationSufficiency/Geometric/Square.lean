import Formal.SHIGURE.Part5.Numbering.NumberLaurent
import Formal.SHIGURE.Part5.Numbering.NumberLine

/-! # The squaring morphism of the multiplicative group in Example 20.11

## Implementation notes

Use the two Laurent presentations of Example D.10 in Part V. The source
and target are both the actual punctured affine line. The comparison
isomorphism with the quadratic root scheme is used over the target, so
the fibers below are fibers of the squaring morphism itself.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.Diagnostic.Numbering SHIGURE.FiniteRoot
universe u
variable (k : Type u) [Field k]

/-- The multiplicative group scheme in its Laurent coordinates. -/
abbrev torus : Scheme.{u} := Spec (.of (LaurentPolynomial k))

/-- The squaring map, with z on the source and t on the target. -/
def square : torus k ⟶ torus k := Spec.map (ofHom (laurentSquare k))

/-- The source and target are the affine line with the origin removed. -/
theorem punctured : IsOpenImmersion (puncturedLine k) ∧
    Set.range (puncturedLine k) = (PrimeSpectrum.basicOpen (X : k[X])).carrier :=
  ⟨isOpenImmersion_puncturedLine k, range_puncturedLine k⟩

/-- Squaring preserves the structure morphism to the base field. -/
theorem square_over :
    square k ≫ Spec.map (ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)) =
      Spec.map (ofHom (LaurentPolynomial.C : k →+* LaurentPolynomial k)) := by
  rw [square, ← Spec.map_comp, ← ofHom_comp]
  exact congrArg (fun f => Spec.map (ofHom f)) (RingHom.ext (laurentSquare_C k))

/-- Pulling the target coordinate back along squaring gives z². -/
theorem square_parameter :
    (Spec.preimage (square k)).hom (parameter k) = parameter k ^ 2 := by
  rw [square, Spec.preimage_map]
  exact laurentSquare_parameter k

/-- Transfer the quadratic presentation to the genuine squaring map at
every test scheme, without restricting its points to field-valued ones. -/
def rootFiber {T : Scheme.{u}} (x : T ⟶ torus k) :
    Fiber x (square k) ≃ Fiber x (projection (radical (parameter k))) where
  toFun := push x _ (radicalLaurentIso k).hom (radicalLaurentIso_projection k)
  invFun := push x _ (radicalLaurentIso k).inv (by
    rw [square, ← radicalLaurentIso_projection, Iso.inv_hom_id_assoc])
  left_inv y := Subtype.ext (by rw [push_val, push_val, Category.assoc,
    Iso.hom_inv_id, Category.comp_id])
  right_inv y := Subtype.ext (by rw [push_val, push_val, Category.assoc,
    Iso.inv_hom_id, Category.comp_id])

end SHIGURE.Query.Geometric
