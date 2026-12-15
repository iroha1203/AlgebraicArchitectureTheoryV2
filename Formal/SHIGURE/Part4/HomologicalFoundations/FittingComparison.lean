import Formal.SHIGURE.Part4.HomologicalFoundations.MinorEquiv
import Formal.SHIGURE.Part4.HomologicalFoundations.MinorStabilize

/-!
# Independence of the chosen presentation (Appendix C.9, Lemma C.11)

Implementation notes. Stabilize each free cover by the other free module.
A lift in each direction gives two coordinate changes comparing the projections
with the sum of the two covers. This works over the zero ring as well.
-/

noncomputable section
namespace SHIGURE.Fitting

universe u v w x y z
variable {R : Type u} [CommRing R] {M : Type z} [AddCommGroup M] [Module R M]
  {m : Type v} {n : Type w} {a : Type x} {b : Type y}
  [Fintype m] [Fintype a]
  {p : (m → R) →ₗ[R] M} {q : (a → R) →ₗ[R] M}

/-- C.11, identify two covers after adding the missing generators on each side. -/
theorem compare_covers (hp : Function.Surjective p) (hq : Function.Surjective q) :
    ∃ e : ((m → R) × (a → R)) ≃ₗ[R] ((a → R) × (m → R)),
      ∀ v, q (e v).1 = p v.1 := by
  obtain ⟨f, hf⟩ := Module.projective_lifting_property p q hp
  obtain ⟨g, hg⟩ := Module.projective_lifting_property q p hq
  let s := (LinearEquiv.refl R _).skewProd (LinearEquiv.refl R _) f
  let t := (LinearEquiv.refl R _).skewProd (LinearEquiv.refl R _) g
  let c := LinearEquiv.prodComm R (m → R) (a → R)
  refine ⟨c.trans (s.symm.trans (c.symm.trans (t.trans c))), fun v => ?_⟩
  have hf' (y) : p (f y) = q y := DFunLike.congr_fun hf y
  have hg' (x) : q (g x) = p x := DFunLike.congr_fun hg x
  change q (v.2 + g (v.1 - f v.2)) = p v.1
  rw [map_add, hg', map_sub, hf', add_sub_cancel]

/-- Lemma C.11. Two arbitrary finite free presentations of M yield the same
Fitting ideal, independently of both index sets and both chosen maps to M. -/
theorem presentation_independent [Fintype n] [Fintype b]
    {D : Matrix m n R} {E : Matrix a b R}
    (hp : Function.Surjective p) (hd : Function.Exact D.mulVecLin p)
    (hq : Function.Surjective q) (he : Function.Exact E.mulVecLin q) (i : ℕ) :
    ofMatrix D i = ofMatrix E i := by
  obtain ⟨m', n', hm', hn', D', f, hcard, hd', hi⟩ := stabilize hd a
  obtain ⟨a', b', ha', hb', E', g, hcard', he', hj⟩ := stabilize he m
  obtain ⟨e, h⟩ := compare_covers hp hq
  let p' := p.comp ((LinearMap.fst R _ _).comp f.toLinearMap)
  let q' := q.comp ((LinearMap.fst R _ _).comp g.toLinearMap)
  rw [← hi i, ← hj i, ofMatrix_eq_minors, ofMatrix_eq_minors, hcard, hcard', Nat.add_comm (Fintype.card a)]
  apply minors_of_equiv (p := p') (q := q') hd' he' (f.trans (e.trans g.symm))
  intro v
  change q (g (g.symm (e (f v)))).1 = p (f v).1
  rw [LinearEquiv.apply_symm_apply, h]

end SHIGURE.Fitting
