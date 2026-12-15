import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedDifferential

/-!
# Kähler differentials in degree zero of the full cotangent complex (C.1)

Implementation notes. The degree-zero part of the second comparison in
C.1 works for every commutative k-algebra. Use the conormal sequence of
the standard presentation directly, so that the comparison is a chain
map independent of any choice of polynomial generators of A.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The degree-zero projection in C.1 evaluates polynomial differentials in A. -/
def differentialProjection : (full A).X 0 ⟶ ModuleCat.of A Ω[A⁄k] :=
  ModuleCat.ofHom ((presentation A 0).toKaehler.comp (zeroEquiv A).toLinearMap)

/-- Every relation in the conormal sequence of C.1 lifts to a normalized
one-form, giving exactness at the source of `differentialProjection`. -/
theorem differentialProjection_exact :
    Function.Exact ((full A).d 1 0).hom (differentialProjection A).hom := by
  intro x
  refine ((presentation A 0).exact_cotangentComplex_toKaehler (zeroEquiv A x)).trans ?_
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨w, rfl⟩ := toRelation_surjective A r
    exact ⟨w, (zeroEquiv A).injective ((toRelation_d A w).symm.trans hr)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨toRelation A w, toRelation_d A w⟩

/-- The comparison of C.1 from the full complex to the differentials of A
concentrated in degree zero, defined over any commutative base ring. -/
def toDifferentials : full A ⟶ (ChainComplex.single₀ _).obj (ModuleCat.of A Ω[A⁄k]) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨differentialProjection A,
    ModuleCat.hom_ext (differentialProjection_exact A).linearMap_comp_eq_zero⟩

/-- The comparison in C.1 induces the conormal projection on zero-chains. -/
theorem toDifferentials_zero : (toDifferentials A).f 0 = differentialProjection A := by
  simp only [toDifferentials, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

/-- The comparison in C.1 identifies zeroth homology with Kähler
differentials for every commutative k-algebra. -/
theorem toDifferentials_at_zero : QuasiIsoAt (toDifferentials A) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
      ModuleCat.epi_iff_surjective]
    dsimp only [HomologicalComplex.shortComplexFunctor']
    rw [toDifferentials_zero]
    exact ⟨differentialProjection_exact A,
      (presentation A 0).toKaehler_surjective.comp (zeroEquiv A).surjective⟩
  all_goals rfl

end SHIGURE.Cotangent
