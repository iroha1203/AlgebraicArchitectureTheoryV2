import Formal.SHIGURE.Part6.ObservationSufficiency.Geometric.Square

/-! # Affine solutions of the square-root problem in Example 20.11

## Implementation notes

The root algebra is used through the affine-points equivalence of
Part V. Its coordinate is then identified with the Laurent coordinate of
the lifted point. This obtains both directions on any affine test scheme,
including a nonreduced one.
-/

noncomputable section
namespace SHIGURE.Query.Geometric
open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.Diagnostic.Numbering
universe u
variable (k : Type u) [Field k] {A : Type u} [CommRing A]
  (b : LaurentPolynomial k →+* A) (x : Spec (.of A) ⟶ torus k)
  (hb : Spec.map (ofHom b) = x)

/-- Every affine test scheme reads the fiber as the square roots of the
given value of t, including their lift to morphisms of schemes. -/
def roots : Fiber x (square k) ≃ {z : A // z ^ 2 = b (parameter k)} :=
  (rootFiber k x).trans ((affinePoints (radical (parameter k)) b x hb).trans
    (Equiv.subtypeEquiv (Equiv.refl A) (fun z => radical_eval₂ _ b z)))

/-- The equivalence reads exactly the source coordinate z of the lift. -/
theorem roots_apply (y : Fiber x (square k)) :
    (roots k b x hb y).val = (Spec.preimage y.val).hom (parameter k) := by
  change (Spec.preimage (y.val ≫ Spec.map (ofHom (radicalLaurentEquiv k).toRingHom))).hom
    (AdjoinRoot.root (radical (parameter k))) = _
  rw [Spec.preimage_comp, Spec.preimage_map]
  exact congrArg (Spec.preimage y.val).hom (radicalLaurentEquiv_root k)

/-- A coordinate on the invertible locus is automatically a unit. -/
theorem roots_unit (y : Fiber x (square k)) : IsUnit (roots k b x hb y).val := by
  rw [roots_apply]
  exact (parameter_unit k).map _

include hb in
/-- Square-root existence on an affine test scheme is equivalent to the
existence of a lift through the actual squaring morphism. -/
theorem lift_iff : Nonempty (Fiber x (square k)) ↔ ∃ z : A, z ^ 2 = b (parameter k) := by
  rw [(roots k b x hb).nonempty_congr, nonempty_subtype]

end SHIGURE.Query.Geometric
