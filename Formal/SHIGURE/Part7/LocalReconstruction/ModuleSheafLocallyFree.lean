import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafQuasiCoherent
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphRank
import Formal.SHIGURE.Part2.Schemes.ConstantRank

/-! # Finite local freeness and prescribed rank on section tables

## Implementation notes

On each affine open the mode 1 principal-localization tests concern its
own sections. Appendix B identifies them with any associated module
presentation on the same open. The definitions ask for the existence of
suitable principal charts on each affine open. They require no choice
of a cover, frame or basis of global sections.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory SchemeDescent CoefficientDescent ModuleGraphs

variable {X Y : Scheme.{u}}

/-- The finite locally free condition for variable rank. -/
def LocallyFree (A : Table X) : Prop :=
  QuasiCoherent A ∧ ∀ U : X.affineOpens,
    FiniteLocallyFree Γ(X, U.1) (A.localData U.1).assemble

/-- Localizations have the prescribed rank on a finite principal cover of
each affine open. The chart choices occur only under quantifiers. -/
def Rank (n : ℕ) (A : Table X) : Prop :=
  QuasiCoherent A ∧ ∀ U : X.affineOpens, Local.HasRank (A.localData U.1) n

/-- A presentation over one affine open can be replaced by its actual
sections via the natural identification from Appendix B. -/
theorem finite_sections_iff (A : Table X) (U : X.affineOpens) :
    HasFiniteLocallyFreeOn (assemble A) U.property ↔
      HasTildeOn (assemble A) U.property ∧
        FiniteLocallyFree Γ(X, U.1) (A.localData U.1).assemble := by
  constructor
  · rintro ⟨N, hN, ⟨e⟩⟩
    exact ⟨⟨N, ⟨e⟩⟩, finiteLocallyFree_of_moduleIso (R := Γ(X, U.1))
      (affinePresentationSectionsIso U.property (assemble A) N e) hN⟩
  · rintro ⟨⟨N, ⟨e⟩⟩, h⟩
    exact ⟨N, finiteLocallyFree_of_moduleIso (R := Γ(X, U.1))
      (affinePresentationSectionsIso U.property (assemble A) N e).symm h, ⟨e⟩⟩

/-- The finite local freeness test recovers the actual sheaf condition. -/
theorem locallyFree_iff (A : Table X) :
    LocallyFree A ↔ IsFiniteLocallyFreeModule (assemble A) := by
  rw [isFiniteLocallyFreeModule_iff_on_affineOpens]
  constructor
  · rintro ⟨h, h'⟩ U
    exact (finite_sections_iff A U).mpr ⟨(quasiCoherent_iff A).mp h U, h' U⟩
  · intro h
    exact ⟨(quasiCoherent_iff A).mpr (fun U => ((finite_sections_iff A U).mp (h U)).1),
      fun U => ((finite_sections_iff A U).mp (h U)).2⟩

/-- Stalk ranks are independent of which presentation is used for the
associated sheaf on the affine chart. -/
theorem rank_sections_iff (A : Table X) (U : X.affineOpens) (n : ℕ)
    (h : HasTildeOn (assemble A) U.property) :
    HasConstantRankOn (assemble A) U.property n ↔
      ∀ p : PrimeSpectrum Γ(X, U.1), Module.rankAtStalk (A.localData U.1).assemble p = n := by
  obtain ⟨N, ⟨e⟩⟩ := h
  let a : N ≅ (A.localData U.1).assemble :=
    affinePresentationSectionsIso U.property (assemble A) N e
  exact hasConstantRankOn_iff n (A.localData U.1).assemble
    ((tilde.functor Γ(X, U.1)).mapIso a.symm ≪≫ e)

/-- The finite principal-cover tests on sections are equivalent to
the finite locally free condition of Definition 6.1 at the prescribed rank. -/
theorem rank_iff (A : Table X) (n : ℕ) :
    Rank n A ↔ IsFiniteLocallyFreeOfRank (assemble A) n := by
  constructor
  · rintro ⟨h, charts⟩
    have s := fun U : X.affineOpens => (Local.hasRank_iff _ n).mp (charts U)
    exact ⟨(locallyFree_iff A).mp ⟨h, fun U => (s U).1⟩,
      fun U => (rank_sections_iff A U n ((quasiCoherent_iff A).mp h U)).mpr (s U).2⟩
  · rintro ⟨finite, ranks⟩
    obtain ⟨h, localFinite⟩ := (locallyFree_iff A).mpr finite
    exact ⟨h, fun U => (Local.hasRank_iff _ n).mpr ⟨localFinite U,
      (rank_sections_iff A U n ((quasiCoherent_iff A).mp h U)).mp (ranks U)⟩⟩

/-- Pullback preserves the finite local freeness test even at varying rank. -/
theorem LocallyFree.pullback {A : Table X} (h : LocallyFree A) (f : Y ⟶ X) :
    LocallyFree ((ModuleSheaf.pullback f).obj A) := by
  rw [locallyFree_iff, assemble_pullback]
  exact ((locallyFree_iff A).mp h).pullback

/-- Pullback along any scheme map retains the specified rank. -/
theorem Rank.pullback {A : Table X} {n : ℕ} (h : Rank n A) (f : Y ⟶ X) :
    Rank n ((ModuleSheaf.pullback f).obj A) := by
  rw [rank_iff, assemble_pullback]
  exact ((rank_iff A n).mp h).pullback

/-- Full categories of finite locally free carriers, allowing varying rank. -/
def locallyFreeIso (X : Scheme.{u}) :
    Cat.of (ObjectProperty.FullSubcategory (IsFiniteLocallyFreeModule (X := X))) ≅
      Cat.of (ObjectProperty.FullSubcategory (LocallyFree (X := X))) :=
  ReadingFunctor.restrictIso (A := assembly X) (P := LocallyFree)
    (Q := IsFiniteLocallyFreeModule) locallyFree_iff read assemble_read
    (fullyFaithful X) read_assemble

/-- A fixed-rank version of the equivalence. No basis or cover is recorded
by either full subcategory. -/
def rankIso (X : Scheme.{u}) (n : ℕ) :
    Cat.of (ObjectProperty.FullSubcategory (fun M : X.Modules => IsFiniteLocallyFreeOfRank M n)) ≅
      Cat.of (ObjectProperty.FullSubcategory (Rank (X := X) n)) :=
  ReadingFunctor.restrictIso (A := assembly X) (P := Rank n)
    (Q := fun M => IsFiniteLocallyFreeOfRank M n) (fun A => rank_iff A n)
    read assemble_read (fullyFaithful X) read_assemble

end SHIGURE.Reconstruction.ModuleSheaf
