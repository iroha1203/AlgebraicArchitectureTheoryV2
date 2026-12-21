import Formal.SHIGURE.Part2.AffineFoundations
import Formal.SHIGURE.Part7.UniformPolynomialFiniteness.SafetyBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Subobject.Basic

/-! # Affine closed subschemes and their pullbacks

## Implementation notes

We use the absolute Γ–Spec adjunction of Appendix B with an arbitrary source
scheme. This detects factorization through quotient schemes without imposing
an affineness hypothesis on the source. We apply the spectrum functor to
pushouts in the category of commutative rings so the construction also gives
the pullback property on tests by nonaffine schemes.
-/

namespace SHIGURE.PolynomialDynamics

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- The closed affine subscheme cut out by the equations in an ideal. -/
def quotientι (I : Ideal A) : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- The arrow of a quotient is a closed immersion, even for nonradical ideals. -/
instance quotientι_closed (I : Ideal A) : IsClosedImmersion (quotientι I) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- An arrow to an affine scheme factors through the closed subscheme exactly
when the corresponding ring map annihilates its defining ideal. -/
theorem quotientι_lift_iff (I : Ideal A) {T : Scheme.{u}} (z : T ⟶ Spec (CommRingCat.of A)) :
    (∃ t, t ≫ quotientι I = z) ↔ I ≤ RingHom.ker (specGlobalHom z).hom := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [quotientι, specGlobalHom_postcomp, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    exact (quotient_factor_iff _ _).mp ⟨_, rfl, fun _ ht => Ideal.Quotient.ringHom_ext ht⟩
  · intro h
    obtain ⟨t, ht, _⟩ := (quotient_factor_iff _ _).mpr h
    refine ⟨specGlobalHom.symm (CommRingCat.ofHom t), specGlobalHom.injective ?_⟩
    rw [quotientι, specGlobalHom_postcomp, Equiv.apply_symm_apply]
    exact CommRingCat.hom_ext ht

/-- The factorization criterion in the subobject order, used to compute intersections. -/
theorem subobject_le_quotient_iff (Z : Subobject (Spec (CommRingCat.of A))) (I : Ideal A) :
    Z ≤ Subobject.mk (quotientι I) ↔ I ≤ RingHom.ker (specGlobalHom Z.arrow).hom := by
  rw [← quotientι_lift_iff]
  exact ⟨fun h => ⟨Subobject.ofLEMk _ _ h, Subobject.ofLEMk_comp h⟩,
    fun ⟨t, ht⟩ => Subobject.le_mk_of_comm t ht⟩

/-- On an affine test scheme the criterion uses the ring map of the point directly. -/
theorem quotientι_test_iff (I : Ideal A) (φ : A →+* B) :
    (∃ t, t ≫ quotientι I = Spec.map (CommRingCat.ofHom φ)) ↔ I ≤ RingHom.ker φ := by
  rw [← quotient_factor_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨g, rfl⟩ := Spec.map_surjective t
    rw [quotientι, ← Spec.map_comp, Spec.map_inj] at ht
    have e : g.hom.comp (Ideal.Quotient.mk I) = φ := congrArg CommRingCat.Hom.hom ht
    exact ⟨_, e, fun _ he => Ideal.Quotient.ringHom_ext (he.trans e.symm)⟩
  · rintro ⟨t, rfl, _⟩
    exact ⟨Spec.map (CommRingCat.ofHom t), (Spec.map_comp _ _).symm⟩

/-- Testing only against reduced rings cannot distinguish an affine scheme
from the closed subscheme defined by the radical. This applies to all field-valued points. -/
theorem quotientι_radical_test_iff [IsReduced B] (I : Ideal A) (φ : A →+* B) :
    (∃ t, t ≫ quotientι I.radical = Spec.map (CommRingCat.ofHom φ)) ↔
      ∃ t, t ≫ quotientι I = Spec.map (CommRingCat.ofHom φ) := by
  rw [quotientι_test_iff, quotientι_test_iff]
  refine ⟨fun h => le_trans Ideal.le_radical h, ?_⟩
  intro h p hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hp
  have e := RingHom.mem_ker.mp (h hn)
  rw [map_pow] at e
  exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, e⟩)

/-- If a self-map of affine space restricts to a self-map of a scheme over it,
the equations of that scheme are preserved by pullback. -/
theorem map_ker_le_of_lift {T : Scheme.{u}} (z : T ⟶ Spec (CommRingCat.of A))
    (f : A →+* A) (t : T ⟶ T) (ht : t ≫ z = z ≫ Spec.map (CommRingCat.ofHom f)) :
    Ideal.map f (RingHom.ker (specGlobalHom z).hom) ≤ RingHom.ker (specGlobalHom z).hom := by
  have e := congrArg specGlobalHom ht
  rw [specGlobalHom_precomp, specGlobalHom_postcomp] at e
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  have he := congrArg CommRingCat.Hom.hom e
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at he
  rw [← he]
  intro x hx
  exact RingHom.mem_ker.mpr ((congrArg (Scheme.Γ.map t.op).hom
    (RingHom.mem_ker.mp hx)).trans (map_zero _))

/-- A commutative square of ring maps induces a commutative square of affine schemes. -/
theorem spec_square (f : A →+* B) (g : A →+* C) (i : B →+* D) (j : C →+* D)
    (hc : i.comp f = j.comp g) :
    Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom g) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hc]

/-- A pushout of the coordinate rings represents the pullback on arbitrary test schemes. -/
theorem spec_pullback (f : A →+* B) (g : A →+* C) (i : B →+* D) (j : C →+* D)
    (hc : i.comp f = j.comp g)
    (h : ∀ (T : Type u) [CommRing T] (r : B →+* T) (s : C →+* T),
      r.comp f = s.comp g → ∃! t : D →+* T, t.comp i = r ∧ t.comp j = s) :
    IsPullback (Spec.map (CommRingCat.ofHom i)) (Spec.map (CommRingCat.ofHom j))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g)) := by
  apply isPullback_SpecMap_of_isPushout
  refine ⟨⟨CommRingCat.hom_ext hc⟩, ?_⟩
  refine ⟨PushoutCocone.isColimitAux' _ fun s => ?_⟩
  have hu := h _ s.inl.hom s.inr.hom (congrArg CommRingCat.Hom.hom s.condition)
  refine ⟨CommRingCat.ofHom hu.exists.choose, CommRingCat.hom_ext hu.exists.choose_spec.1,
    CommRingCat.hom_ext hu.exists.choose_spec.2, ?_⟩
  intro m h₁ h₂
  exact CommRingCat.hom_ext (hu.unique
    ⟨congrArg CommRingCat.Hom.hom h₁, congrArg CommRingCat.Hom.hom h₂⟩ hu.exists.choose_spec)

/-- The scheme-theoretic inverse image of a quotient is cut out by the extended ideal. -/
theorem quotientι_pullback (f : A →+* B) (I : Ideal A) (J : Ideal B) (h : Ideal.map f I = J) :
    IsPullback (Spec.map (CommRingCat.ofHom (quotientChange f I J h))) (quotientι J)
      (quotientι I) (Spec.map (CommRingCat.ofHom f)) :=
  spec_pullback _ _ _ _ (quotientChange_comp_mk f I J h)
    (fun _ _ r s => quotient_pushout f I J h r s)

end

end SHIGURE.PolynomialDynamics
