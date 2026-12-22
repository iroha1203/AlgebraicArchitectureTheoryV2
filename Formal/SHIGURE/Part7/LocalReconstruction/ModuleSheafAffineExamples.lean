import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafExamples
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorGluing
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentExamples

/-! # Testing affine restrictions and quasi-coherence (Theorem 22.2a)

## Implementation notes

Both comparisons on the product scheme pass every linear test on
individual opens. A single inclusion of affine opens distinguishes them.
On the integer scheme both section tables come from actual module sheaves.
The restriction at two detects the obstruction to quasi-coherence of the
skyscraper with rational fiber.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent FunctionGraph

/-- The zero family on the affine basis commutes with all restrictions. -/
def zeroAffine (X : Scheme.{u}) : AffineMaps (line X) (line X) where
  app _ := 0
  natural _ _ h _ := ((line X).val.map (homOfLE h).op).hom.map_zero.symm

/-- All three descriptions of the zero morphism agree on every scheme. -/
theorem affine_zero_test (X : Scheme.{u}) :
    Commutes (zeroOutputs X) ∧ (zeroAffine X).glue = 0 ∧
      ∀ (U : X.affineOpens) (x : Γ(X, U.1)),
        (zeroAffine X).app U x = value (zeroOutputs X U.1) x := by
  refine ⟨(zero_test X).1.natural, affine_hom_ext ?_, fun U x =>
    ((zero_test X).2 U.1 x).symm⟩
  exact fun U x => (zeroAffine X).glue_apply U x

/-- Over the product scheme the incompatible outputs cannot be specified
even by a compatible comparison restricted to its affine basis. -/
theorem affine_top_test (R : Type u) [CommRing R] [Nontrivial R] :
    let X := Spec (CommRingCat.of (R × R))
    ¬ Commutes (topOutputs X) ∧
      ¬ ∃ d : AffineMaps (line X) (line X), ∀ (U : X.affineOpens) (x : Γ(X, U.1)),
        d.app U x = value (topOutputs X U.1) x := by
  classical
  let X := Spec (CommRingCat.of (R × R))
  let T : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let V : X.affineOpens := ⟨PrimeSpectrum.basicOpen ((1, 0) : R × R),
    IsAffineOpen.Spec_basicOpen (R := CommRingCat.of (R × R)) (1, 0)⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have hx : PrimeSpectrum.comap (RingHom.fst R R) z ∈ V.1 := by
    change (1 : R) ∉ z.asIdeal
    exact fun h => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hy : PrimeSpectrum.comap (RingHom.snd R R) z ∉ V.1 := by
    change ¬ ((0 : R) ∉ z.asIdeal)
    exact fun h => h (Ideal.zero_mem _)
  haveI : Nonempty V.1 := ⟨⟨_, hx⟩⟩
  have hv : V.1 ≠ ⊤ := fun h => hy (h.symm ▸ (show
    PrimeSpectrum.comap (RingHom.snd R R) z ∈ (⊤ : X.Opens) from trivial))
  refine ⟨top_incompatible X V.1 hv, ?_⟩
  rintro ⟨d, hd⟩
  let i : V.1 ⟶ T.1 := homOfLE le_top
  have small (x : Γ(X, V.1)) : d.app V x = (0 : Γ(X, V.1)) := by
    rw [hd, show topOutputs X V.1 = zeroOutputs X V.1 from if_neg hv]
    exact (zero_test X).2 V.1 x
  have big : d.app T (1 : Γ(X, T.1)) = (1 : Γ(X, T.1)) := by
    rw [hd, show topOutputs X T.1 = ofFun id from if_pos rfl]
    exact value_ofFun id _
  have e := d.natural T V le_top (1 : Γ(X, T.1))
  rw [small, big] at e
  have eq : (0 : Γ(X, V.1)) = 1 := e.trans (X.presheaf.map i.op).hom.map_one
  exact zero_ne_one eq

/-- Constant output equal to one on each open of the same line. -/
def oneOutputs (X : Scheme.{u}) : Outputs (read (line X)) (read (line X)) :=
  fun U => ofFun (fun _ => (1 : Γ(X, U)))

/-- Restriction alone passes the constant output. Scalar multiplication
by zero rules it out as a linear comparison on every nonempty scheme. -/
theorem constant_test (X : Scheme.{u}) [Nonempty X] :
    Commutes (oneOutputs X) ∧ ¬ Preserves (oneOutputs X) := by
  constructor
  · intro U V i x
    simp only [oneOutputs, read, value_ofFun]
    exact (X.presheaf.map i.op).hom.map_one.symm
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
    have e := (h.linear ⊤).smul 0 (0 : Γ(X, ⊤))
    simp only [oneOutputs, value_ofFun] at e
    have he := ModuleGraphs.Data.read_smul (sections (line X) ⊤) (0 : Γ(X, ⊤)) (1 : Γ(X, ⊤))
    exact (one_ne_zero : (1 : Γ(X, ⊤)) ≠ 0) (e.trans (he.trans (zero_smul _ _)))

namespace LocalizationTest

/-- The two module sheaves live on the same integer spectrum. -/
abbrev base := Spec (CommRingCat.of ℤ)

/-- The regular module of the structure algebra. -/
abbrev regular : base.Modules := algebraUnderlyingModule (Under.mk (𝟙 base.sheaf))

/-- The skyscraper module at the prime two from Appendix B. -/
abbrev skyscraper : base.Modules :=
  algebraUnderlyingModule RelativeSpecExamples.skyscraperAlgebraAtTwo

/-- The two section tables differ at the principal localization test.
Both are still legitimate tables of sheaves with exact round trips. -/
theorem quasi_test :
    QuasiCoherent (read regular) ∧ ¬ QuasiCoherent (read skyscraper) ∧
      assemble (read regular) = regular ∧ assemble (read skyscraper) = skyscraper := by
  rw [quasiCoherent_read, quasiCoherent_read]
  refine ⟨QuasiCoherentExamples.structureAlgebra_quasiCoherent, ?_,
    assemble_read _, assemble_read _⟩
  exact fun h => QuasiCoherentExamples.skyscraper_not_affineCover
    ((isQuasiCoherentModule_iff_affineCover _).mp h)

/-- The same pair tests both full-subcategory properties of the
quasi-coherent reconstruction. -/
theorem quasi_subcategory_test :
    (quasiModules base regular ∧ quasiTables base (read regular)) ∧
      (¬ quasiModules base skyscraper ∧ ¬ quasiTables base (read skyscraper)) :=
  ⟨⟨(quasiCoherent_read _).mp quasi_test.1, quasi_test.1⟩,
    ⟨fun h => quasi_test.2.1 ((quasiCoherent_read _).mpr h), quasi_test.2.1⟩⟩

end LocalizationTest

end SHIGURE.Reconstruction.ModuleSheaf
