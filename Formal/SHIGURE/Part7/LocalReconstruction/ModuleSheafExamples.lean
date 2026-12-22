import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafLocallyFree
import Formal.SHIGURE.Part2.Schemes.ConstantRankExamples
import Mathlib.AlgebraicGeometry.Properties

/-! # Why a comparison of section tables must commute with restrictions

## Implementation notes

On the same rank-one structure sheaf we compare the zero arrow and
a family which is the identity only on the whole space. Every individual
component of the latter is linear. Restriction to one component of the
spectrum of a product ring rules out a sheaf map.

On the same spectrum the first factor is finite projective. Its second
idempotent acts by zero, so it cannot be a nonzero free module.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory FunctionGraph ModuleGraphs

/-- The actual rank-one module used for both tests. -/
def line (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- All outputs of the zero map of the structure sheaf. -/
def zeroOutputs (X : Scheme.{u}) : Outputs (read (line X)) (read (line X)) :=
  fun U => ofFun (fun _ => Data.zero (Data.read (sections (line X) U)))

/-- The zero family passes both the linear and restriction tests and reads
the actual zero morphism on every open. -/
theorem zero_test (X : Scheme.{u}) :
    Preserves (zeroOutputs X) ∧
    ∀ (U : X.Opens) (x : Γ(X, U)),
      value (zeroOutputs X U) x = (0 : line X ⟶ line X).app U x := by
  constructor
  · constructor
    · exact fun U => Local.zero_preserves ((read (line X)).localData U) ((read (line X)).localData U)
    · intro U V i x
      simp only [read, zeroOutputs, value_ofFun]
      exact (Data.read_zero (sections (line X) U)).trans
        (((line X).val.map i.op).hom.map_zero.symm.trans
          (congrArg (fun z : sections (line X) V => (line X).val.map i.op z)
            (Data.read_zero (sections (line X) V))).symm)
  · exact fun U x => (value_ofFun _ x).trans (Data.read_zero (sections (line X) U))

/-- An endomorphism on each open separately. -/
def topOutputs (X : Scheme.{u}) : Outputs (read (line X)) (read (line X)) := by
  classical
  exact fun U => if U = ⊤ then ofFun id else zeroOutputs X U

/-- Every component is linear, including on the empty open. -/
theorem top_linear (X : Scheme.{u}) (U : X.Opens) :
    Local.Preserves ((read (line X)).localData U) ((read (line X)).localData U)
      (topOutputs X U) := by
  classical
  unfold topOutputs
  split
  · exact (Local.identity _).property
  · exact (zero_test X).1.linear U

/-- Restricting the unit section detects the failure of naturality. -/
theorem top_incompatible (X : Scheme.{u}) (U : X.Opens) [Nonempty U] (hU : U ≠ ⊤) :
    ¬ Commutes (topOutputs X) := by
  classical
  intro h
  let i : U ⟶ ⊤ := homOfLE le_top
  have e := h i (1 : Γ(X, ⊤))
  have left : topOutputs X U = zeroOutputs X U := by unfold topOutputs; rw [if_neg hU]
  have right : topOutputs X ⊤ = ofFun id := by unfold topOutputs; rw [if_pos rfl]
  rw [left, right, value_ofFun] at e
  simp only [zeroOutputs, read, value_ofFun] at e
  have : (0 : Γ(X, U)) = 1 := (Data.read_zero (sections (line X) U)).symm.trans
    (e.trans (X.presheaf.map i.op).hom.map_one)
  exact zero_ne_one this

/-- On the spectrum of two copies of any nonzero ring, all the pointwise
linear tests pass and no sheaf comparison can have these outputs. -/
theorem product_test (R : Type u) [CommRing R] [Nontrivial R] :
    let X := Spec (CommRingCat.of (R × R))
    (∀ U, Local.Preserves ((read (line X)).localData U) ((read (line X)).localData U)
      (topOutputs X U)) ∧ ¬ Preserves (topOutputs X) := by
  let X := Spec (CommRingCat.of (R × R))
  let U : X.Opens := PrimeSpectrum.basicOpen ((1, 0) : R × R)
  obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  let x := PrimeSpectrum.comap (RingHom.fst R R) z
  let y := PrimeSpectrum.comap (RingHom.snd R R) z
  have hx : x ∈ U := by
    change (1 : R) ∉ z.asIdeal
    exact fun h => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hy : y ∉ U := by
    change ¬ ((0 : R) ∉ z.asIdeal)
    exact fun h => h (Ideal.zero_mem _)
  haveI : Nonempty U := ⟨⟨x, hx⟩⟩
  have proper : U ≠ ⊤ := fun h => hy (h.symm ▸ (show y ∈ (⊤ : X.Opens) from trivial))
  exact ⟨top_linear X, fun h => top_incompatible X U proper h.natural⟩

open SchemeDescent CoefficientDescent

/-- The first factor, as a module over the product ring. -/
def firstFactor (R : Type u) [CommRing R] : ModuleCat.{u} (R × R) :=
  (ModuleCat.restrictScalars (RingHom.fst R R)).obj (ModuleCat.of R R)

/-- The two coordinate maps exhibit the first factor as a direct summand
of the regular module over the product. -/
theorem firstFactor_finite (R : Type u) [CommRing R] :
    FiniteLocallyFree (R × R) (firstFactor R) := by
  let p : (R × R) →ₗ[R × R] firstFactor R :=
    { toFun := Prod.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let i : firstFactor R →ₗ[R × R] R × R :=
    { toFun := fun x => (x, 0)
      map_add' := fun _ _ => Prod.ext rfl (zero_add (0 : R)).symm
      map_smul' := fun a _ => Prod.ext rfl (mul_zero a.2).symm }
  exact finiteLocallyFree_iff_finite_projective.mpr
    ⟨Module.Finite.of_surjective p (fun x => ⟨i x, rfl⟩),
      Module.Projective.of_split i p (LinearMap.ext fun _ => rfl)⟩

/-- The nonzero second idempotent kills every element of this nonzero
module, while a nonzero free module has faithful scalar action. -/
theorem firstFactor_notFree (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Module.Free (R × R) (firstFactor R) := by
  intro h
  letI : Nontrivial (firstFactor R) := inferInstanceAs (Nontrivial R)
  have e : ((0, 1) : R × R) = (0, 0) :=
    eq_of_smul_eq_smul fun _ : firstFactor R => rfl
  exact one_ne_zero (congrArg Prod.snd e)

/-- Its associated sheaf is finite locally free and admits no global
finite frame of any rank. -/
theorem firstFactor_sheaf (R : Type u) [CommRing R] [Nontrivial R] :
    let S := CommRingCat.of (R × R)
    let M := (tilde.functor S).obj (firstFactor R)
    IsFiniteLocallyFreeModule M ∧
      ∀ n, IsEmpty (M ≅ (tilde.functor S).obj (finiteFreeModule S n)) := by
  let S := CommRingCat.of (R × R)
  refine ⟨(affineTilde_finiteLocallyFree_iff (R := S) _).mpr (firstFactor_finite R), ?_⟩
  intro n
  refine ⟨fun e => firstFactor_notFree R ?_⟩
  let a := (tilde.fullyFaithfulFunctor (R := S)).preimageIso e
  letI : Module.Free S (finiteFreeModule S n) := Module.Free.of_basis (Pi.basisFun S (Fin n))
  exact Module.Free.of_equiv a.symm.toLinearEquiv

/-- Actual sheaf morphisms cannot implement the individually linear
outputs in the product test. -/
theorem product_no_map (R : Type u) [CommRing R] [Nontrivial R] :
    let X := Spec (CommRingCat.of (R × R))
    ¬ ∃ g : line X ⟶ line X, ∀ (U : X.Opens) (x : Γ(X, U)),
      g.app U x = value (topOutputs X U) x := by
  intro X
  rintro ⟨g, hg⟩
  have e : ((reading X).map g).val = topOutputs X :=
    funext fun U => FunctionGraph.ext fun x => (reading_map_apply g U x).trans (hg U x)
  apply (product_test R).2
  exact e ▸ ((reading X).map g).property

/-- The nonfree finite locally free carrier passes the table tests, and
assembly recovers the original sheaf without any global frame. -/
theorem nonfree_reconstruction (R : Type u) [CommRing R] [Nontrivial R] :
    let S := CommRingCat.of (R × R)
    let M := (tilde.functor S).obj (firstFactor R)
    LocallyFree (read M) ∧ assemble (read M) = M ∧
      ∀ n, IsEmpty (M ≅ (tilde.functor S).obj (finiteFreeModule S n)) := by
  refine ⟨?_, assemble_read _, (firstFactor_sheaf R).2⟩
  rw [locallyFree_iff, assemble_read]
  exact (firstFactor_sheaf R).1

/-- Over the rationals the same line table passes rank one and fails rank zero. -/
theorem rank_test :
    let S := CommRingCat.of ℚ
    let M := (tilde.functor S).obj (finiteFreeModule S 1)
    Rank 1 (read M) ∧ ¬ Rank 0 (read M) := by
  dsimp only
  rw [rank_iff, rank_iff, assemble_read]
  exact ⟨SchemeDescent.Examples.finiteFreeAffine_isFiniteLocallyFreeOfRank _ _,
    SchemeDescent.Examples.rationalRankOne_not_rankZero⟩

/-- Quasi-coherence by itself permits an infinite free carrier. -/
theorem infinite_test :
    let M := (tilde.functor (CommRingCat.of ℚ)).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))
    QuasiCoherent (read M) ∧ ¬ LocallyFree (read M) := by
  dsimp only
  rw [quasiCoherent_read, locallyFree_iff, assemble_read]
  exact ⟨isQuasiCoherentModule_of_tilde _ ⟨_, ⟨Iso.refl _⟩⟩,
    SchemeDescent.Examples.rationalInfiniteTilde_not_finiteLocallyFree⟩

end SHIGURE.Reconstruction.ModuleSheaf
