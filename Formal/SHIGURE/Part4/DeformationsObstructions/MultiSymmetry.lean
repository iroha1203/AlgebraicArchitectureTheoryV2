import Formal.SHIGURE.Part4.DeformationsObstructions.MultiForms

/-! # Symmetry in the monomial induction of Setting 12.15

Only the commutative ring laws of the coefficient field are used. The
linearity and symmetry hypotheses below come from the induction on the
polynomial. No choice of a direction or coordinate is needed for constants.
-/

namespace SHIGURE.Mixed.Terms
universe u v
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)
variable {F G : Terms ι k}

/-- Form API for Setting 12.15. The constant case uses only the zero laws. -/
private theorem zero_form : Form (fun _ : ι → k => (0 : k)) where
  add _ _ := (zero_add 0).symm
  scale r _ := (mul_zero r).symm

/-- Form API for Setting 12.15. Combine the two linearity hypotheses
when adding contributions to the same coefficient. -/
private theorem Form.sum {f g : (ι → k) → k} (h : Form f) (j : Form g) :
    Form (fun x => f x + g x) where
  add x y := (congrArg₂ (· + ·) (h.add x y) (j.add x y)).trans
    (add_add_add_comm (f x) (f y) (g x) (g y))
  scale r x := (congrArg₂ (· + ·) (h.scale r x) (j.scale r x)).trans
    (mul_add r (f x) (g x)).symm

/-- Form API for Setting 12.15. A fixed factor preserves the linearity
of an earlier coefficient supplied by induction. -/
private theorem Form.mulRight {f : (ι → k) → k} (h : Form f) (c : k) :
    Form (fun x => f x * c) where
  add x y := (congrArg (· * c) (h.add x y)).trans (add_mul (f x) (f y) c)
  scale r x := (congrArg (· * c) (h.scale r x)).trans (mul_assoc r (f x) c)

/-- Form API for Setting 12.15. When the new coordinate supplies the
varying direction, its contribution is linear by the pointwise operations. -/
private theorem coordinate_form (i : ι) (c : k) : Form (fun x : ι → k => c * x i) where
  add x y := mul_add c (x i) (y i)
  scale r x := mul_left_comm c r (x i)

/-- Setting 12.15, base case for Terms.empty. All positive degrees
vanish for constants over any commutative ring. -/
theorem empty_symmetric : (empty ι k).Symmetric where
  swap _ _ := rfl
  left _ _ _ := rfl
  right _ _ _ := rfl
  first := zero_form
  second _ := zero_form
  third _ _ := zero_form

/-- Setting 12.15, addition step for Terms.plus. Both symmetry
hypotheses are supplied by the polynomial induction. -/
theorem Symmetric.plus (h : F.Symmetric) (g : G.Symmetric) : (F.plus G).Symmetric where
  swap u v := congrArg₂ (· + ·) (h.swap u v) (g.swap u v)
  left u v w := congrArg₂ (· + ·) (h.left u v w) (g.left u v w)
  right u v w := congrArg₂ (· + ·) (h.right u v w) (g.right u v w)
  first := h.first.sum g.first
  second v := (h.second v).sum (g.second v)
  third v w := (h.third v w).sum (g.third v w)

/-- Setting 12.15, multiplication step for Terms.nextTerm. The induction
hypothesis handles the old factors. Swapping directions permutes the terms
in which the new coordinate supplies one of those directions. -/
theorem Symmetric.nextTerm (h : F.Symmetric) (i : ι) : (F.nextTerm a p i).Symmetric where
  swap u v := by
    simp only [Terms.nextTerm]
    rw [h.swap u v, add_comm (F.d u * v i) (F.d v * u i)]
  left u v w := by
    simp only [Terms.nextTerm]
    rw [h.swap u v, h.left u v w, add_right_comm (F.b v u * w i) (F.b u w * v i)]
  right u v w := by
    simp only [Terms.nextTerm]
    rw [h.swap v w, h.right u v w, add_comm (F.b u v * w i) (F.b u w * v i)]
  first := (coordinate_form i (aeval a p)).sum (h.first.mulRight (a i))
  second v := ((h.first.mulRight (v i)).sum (coordinate_form i (F.d v))).sum
    ((h.second v).mulRight (a i))
  third v w := ((((h.second v).mulRight (w i)).sum ((h.second w).mulRight (v i))).sum
    (coordinate_form i (F.b v w))).sum ((h.third v w).mulRight (a i))

end SHIGURE.Mixed.Terms
