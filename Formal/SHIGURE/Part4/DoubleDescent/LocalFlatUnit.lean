import Formal.SHIGURE.Part4.DoubleDescent.LocalFlatData

/-! # Unit conditions in Definition 10.7

The quotient by a principal ideal tests whether its generator is a unit.
Faithfully flat extension detects the vanishing of the quotient because
contraction recovers the original ideal.
-/

namespace SHIGURE.LocalFlat

universe u v
variable {k : Type u} [CommRing k] (R : Type v) [CommRing R] [Algebra k R]

/-- The quotient test of Definition 10.7 applies to each scalar in the coefficient ring. -/
theorem isUnit_iff_quotient_subsingleton (g : k) :
    IsUnit g ↔ Subsingleton (k ⧸ Ideal.span ({g} : Set k)) :=
  Ideal.span_singleton_eq_top.symm.trans Ideal.Quotient.subsingleton_iff.symm

/-- Restriction preserves the unit condition of Definition 10.7 along every coefficient map. -/
theorem isUnit_map {g : k} (hg : IsUnit g) : IsUnit (algebraMap k R g) :=
  hg.map (algebraMap k R)

/-- Faithful flatness in Definition 10.7 detects vanishing for quotients by arbitrary ideals. -/
theorem quotient_subsingleton_iff [Module.FaithfullyFlat k R] (I : Ideal k) :
    Subsingleton (R ⧸ I.map (algebraMap k R)) ↔ Subsingleton (k ⧸ I) := by
  rw [Ideal.Quotient.subsingleton_iff, Ideal.Quotient.subsingleton_iff]
  constructor
  · intro h
    rw [← I.comap_map_eq_self_of_faithfullyFlat (B := R), h, Ideal.comap_top]
  · intro h
    rw [h, Ideal.map_top]

/-- A faithfully flat coefficient change detects the primitive unit test of Definition 10.7. -/
theorem isUnit_map_iff [Module.FaithfullyFlat k R] (g : k) :
    IsUnit (algebraMap k R g) ↔ IsUnit g := by
  rw [isUnit_iff_quotient_subsingleton, isUnit_iff_quotient_subsingleton]
  simpa only [Ideal.map_span, Set.image_singleton] using
    quotient_subsingleton_iff R (Ideal.span ({g} : Set k))

end SHIGURE.LocalFlat
