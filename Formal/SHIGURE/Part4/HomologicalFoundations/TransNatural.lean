import Formal.SHIGURE.Part4.HomologicalFoundations.TransSequence

/-! # Naturality in both levels of a tower of augmented algebras (C.1) -/

namespace SHIGURE.Transitivity
open KaehlerDifferential
variable {k P Q P' Q' : Type*} (A : Type*)
  [CommRing k] [CommRing P] [CommRing Q] [CommRing P'] [CommRing Q'] [CommRing A]
  [Algebra k P] [Algebra k Q] [Algebra P Q] [IsScalarTower k P Q]
  [Algebra k P'] [Algebra k Q'] [Algebra P' Q'] [IsScalarTower k P' Q']
  [Algebra P A] [Algebra Q A] [IsScalarTower P Q A]
  [Algebra P' A] [Algebra Q' A] [IsScalarTower P' Q' A]
  (u : P →ₐ[k] P') (v : Q →ₐ[k] Q')
  (hu : ∀ p, algebraMap P' A (u p) = algebraMap P A p)
  (hv : ∀ q, algebraMap Q' A (v q) = algebraMap Q A q)
  (sq : ∀ p, v (algebraMap P Q p) = algebraMap P' Q' (u p))

include sq in
/-- The first square commutes for an arbitrary map of augmented towers. -/
theorem fromBase_natural :
    (onForms A (RingHom.id k) v.toRingHom v.commutes hv).comp (fromBase k P Q A) =
      (fromBase k P' Q' A).comp (onForms A (RingHom.id k) u.toRingHom u.commutes hu) := by
  apply forms_ext
  intro a y
  simp only [LinearMap.comp_apply, fromBase_tmul, onForms_tmul, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, sq]

omit [Algebra P A] [IsScalarTower P Q A] [Algebra P' A] [IsScalarTower P' Q' A] in
/-- The projection is natural even when the relative base changes. -/
theorem toRelative_natural :
    (onForms A u.toRingHom v.toRingHom sq hv).comp (toRelative k P Q A) =
      (toRelative k P' Q' A).comp (onForms A (RingHom.id k) v.toRingHom v.commutes hv) := by
  apply forms_ext
  intro a y
  simp only [LinearMap.comp_apply, toRelative_tmul, onForms_tmul]

end SHIGURE.Transitivity

namespace SHIGURE.Transitivity
variable {k l m P Q R : Type*} (A : Type*)
  [CommRing k] [CommRing l] [CommRing m] [CommRing P] [CommRing Q] [CommRing R] [CommRing A]
  [Algebra k P] [Algebra l Q] [Algebra m R] [Algebra P A] [Algebra Q A] [Algebra R A]

/-- The identity square acts by the identity on forms. -/
theorem onForms_id :
    onForms A (RingHom.id k) (RingHom.id P) (fun _ => rfl) (fun _ => rfl) = LinearMap.id := by
  apply forms_ext
  intro a y
  rw [onForms_tmul]
  rfl

/-- Composition of squares over a common augmentation acts by composition. -/
theorem onForms_comp (g : k →+* l) (f : P →+* Q)
    (h : ∀ x, f (algebraMap k P x) = algebraMap l Q (g x))
    (ha : ∀ y, algebraMap Q A (f y) = algebraMap P A y)
    (g' : l →+* m) (f' : Q →+* R)
    (h' : ∀ x, f' (algebraMap l Q x) = algebraMap m R (g' x))
    (ha' : ∀ y, algebraMap R A (f' y) = algebraMap Q A y) :
    (onForms A g' f' h' ha').comp (onForms A g f h ha) =
      onForms A (g'.comp g) (f'.comp f)
        (fun x => (congrArg f' (h x)).trans (h' (g x))) (fun y => (ha' (f y)).trans (ha y)) := by
  apply forms_ext
  intro a y
  simp only [LinearMap.comp_apply, onForms_tmul, RingHom.comp_apply]

end SHIGURE.Transitivity
