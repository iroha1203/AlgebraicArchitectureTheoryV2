import Formal.SHIGURE.Part2.MinimalScheme.LinearLaws
import Formal.SHIGURE.Part2.MinimalRing.IntegerExample

/-!
# Concrete rank-one scheme systems

Setting 23.7 and Lemma 23.8 are tested on the same nonzero rank-one
sheaf over `Spec ℤ`. Identity input and observation give a minimal
system; replacing either map by zero destroys minimality. Multiplication
by two gives the integer observation from the mathematical text.

## Implementation notes

All systems below use the actual free module sheaf and actual sheaf
morphisms. Individual word duals form the dual observation coproduct.
The coefficient comparison with the associated sheaf is used to detect
nonzero maps and the integer counterexample.
-/

namespace SHIGURE.MinimalScheme.Examples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules SHIGURE.SchemeDescent SHIGURE.Minimal

noncomputable section

/-- The example has one sort and no named unary operations. -/
def NoOperation (_ _ : Unit) : Type := Empty

/-- Abstract summand inclusion avoids reducing the concrete sheaf when selecting its colimit. -/
private def sumInclusion {X : Scheme.{0}} {J : Type} (F : J → X.Modules) (j : J) : F j ⟶ ∐ F := Sigma.ι F j

/-- The abstract inclusion reads its defining component under coproduct descent. -/
private theorem sumInclusion_desc {X : Scheme.{0}} {J : Type} (F : J → X.Modules)
    {N : X.Modules} (f : ∀ j, F j ⟶ N) (j : J) :
    sumInclusion F j ≫ Sigma.desc f = f j := Sigma.ι_desc f j

/-- A coproduct descent with zero components is zero, for abstract sheaves. -/
private theorem sum_desc_zero {X : Scheme.{0}} {J : Type} (F : J → X.Modules)
    {N : X.Modules} (f : ∀ j, F j ⟶ N) (h : ∀ j, f j = 0) : Sigma.desc f = 0 := by
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_desc, h j, comp_zero]

/-- Abstract product projection keeps concrete sheaf objects opaque to limit inference. -/
private def productProjection {X : Scheme.{0}} {J : Type} (F : J → X.Modules) (j : J) :
    (∏ᶜ F) ⟶ F j := Pi.π F j

/-- Abstract product projection reads the defining component. -/
private theorem lift_productProjection {X : Scheme.{0}} {J : Type} (F : J → X.Modules)
    {N : X.Modules} (f : ∀ j, N ⟶ F j) (j : J) :
    Pi.lift f ≫ productProjection F j = f j := Pi.lift_π f j

/-- The fold of an abstract constant family of actual sheaves. -/
private def sumFold {X : Scheme.{0}} {J : Type} (M : X.Modules) : (∐ fun _ : J => M) ⟶ M :=
  Sigma.desc (fun _ => 𝟙 M)

/-- Abstract coproduct descent respects componentwise equality. -/
private theorem sum_desc_congr {X : Scheme.{0}} {J : Type} (F : J → X.Modules)
    {N : X.Modules} (f g : ∀ j, F j ⟶ N) (h : ∀ j, f j = g j) :
    Sigma.desc f = Sigma.desc g := by
  exact congrArg (fun k => Sigma.desc k) (funext h)

/-- An abstract product lift with zero components is the actual zero morphism. -/
private theorem product_lift_zero {X : Scheme.{0}} {J : Type} (F : J → X.Modules)
    {N : X.Modules} (f : ∀ j, N ⟶ F j) (h : ∀ j, f j = 0) : Pi.lift f = 0 := by
  apply Pi.hom_ext
  intro j
  rw [Pi.lift_π, h j, zero_comp]

/-- Rank-one sheaf systems with prescribed actual input and observation maps. -/
def rankOneSystem (X : Scheme.{0}) (i o : freeModule X 1 ⟶ freeModule X 1) :
    LinearSystem X NoOperation (fun _ => 1) (fun _ => 1) where
  carrier _ := freeModule X 1
  input _ := i
  operation e := nomatch e
  observe _ := o

/-- There is only the empty typed path in the no-operation system. -/
private theorem evaluate_rankOneSystem (X : Scheme.{0}) (i o : freeModule X 1 ⟶ freeModule X 1)
    {s t : Unit} (w : Word NoOperation s t) : evaluate (rankOneSystem X i o) w = 𝟙 _ := by
  induction w with
  | nil => rfl
  | snoc w e _ => exact nomatch e

/-- Every prescribed free sheaf has its stated rank, using affine tilde presentations. -/
theorem freeModule_hasRank (X : Scheme.{0}) (n : ℕ) :
    IsFiniteLocallyFreeOfRank (freeModule X n) n := by
  refine ⟨freeModule_isFiniteLocallyFree X n, fun U => ?_⟩
  refine ⟨ModuleCat.of Γ(X, U.1) (ULift (Fin n) →₀ Γ(X, U.1)), ⟨?_⟩, fun p => ?_⟩
  · exact tildeFinsupp (ULift (Fin n)) ≪≫
      (freeModulePullbackIso U.property.fromSpec n).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app (freeModule X n)).symm
  · letI : Nontrivial Γ(X, U.1) := p.nontrivial
    simp [Module.rankAtStalk_eq_finrank_of_free]

/-- All rank-one fixtures have the same actual rank-one carrier. -/
theorem rankOneSystem_hasRanks (X : Scheme.{0}) (i o : freeModule X 1 ⟶ freeModule X 1) :
    HasRanks (rankOneSystem X i o) (fun _ => 1) := fun _ => freeModule_hasRank X 1

/-- Identity input and identity observation satisfy both all-word surjectivity conditions. -/
theorem identity_isMinimal (X : Scheme.{0}) :
    IsMinimal (rankOneSystem X (𝟙 _) (𝟙 _)) := by
  constructor
  · intro s
    have h : sumInclusion (fun w : InputWord NoOperation s => freeModule X 1)
        ⟨s, Word.nil s⟩ ≫ allWordReachMap (rankOneSystem X (𝟙 _) (𝟙 _)) s = 𝟙 _ := by
      simp [allWordReachMap, sumInclusion_desc, rankOneSystem]
    haveI : Epi (sumInclusion (fun w : InputWord NoOperation s => freeModule X 1)
        ⟨s, Word.nil s⟩ ≫ allWordReachMap (rankOneSystem X (𝟙 _) (𝟙 _)) s) := by rw [h]; infer_instance
    exact epi_of_epi (sumInclusion (fun w : InputWord NoOperation s => freeModule X 1) ⟨s, Word.nil s⟩) _
  · intro s
    have h : sumInclusion (fun w : OutputWord NoOperation s => dualModule (X := X) (freeModule X 1))
        ⟨s, Word.nil s⟩ ≫ allWordDualObservationMap (rankOneSystem X (𝟙 _) (𝟙 _)) s = 𝟙 _ := by
      simp [allWordDualObservationMap, sumInclusion_desc, rankOneSystem]
    haveI : Epi (sumInclusion (fun w : OutputWord NoOperation s => dualModule (X := X) (freeModule X 1))
        ⟨s, Word.nil s⟩ ≫ allWordDualObservationMap (rankOneSystem X (𝟙 _) (𝟙 _)) s) := by rw [h]; infer_instance
    exact epi_of_epi (sumInclusion (fun w : OutputWord NoOperation s => dualModule (X := X) (freeModule X 1)) ⟨s, Word.nil s⟩) _

/-- The common concrete base scheme is the integer spectrum. -/
abbrev integerScheme : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- Its rank-one coordinate sheaf is the actual associated sheaf of the integer module. -/
def integerCoordinateIso : freeModule integerScheme 1 ≅ tilde (R := CommRingCat.of ℤ) (ModuleCat.of ℤ ℤ) :=
  freeModuleSheafAffineIso (CommRingCat.of ℤ) 1 ≪≫
    (tilde.functor (CommRingCat.of ℤ)).mapIso (LinearEquiv.funUnique (Fin 1) ℤ ℤ).toModuleIso

/-- Nonzero coefficient rings give nonzero actual rank-one sheaves, detected on global sections. -/
private theorem spectrum_identity_ne_zero (R : CommRingCat.{0}) [Nontrivial R] :
    (𝟙 (freeModule (Spec R) 1)) ≠ 0 := by
  intro h
  have hs := congrArg (fun f => (f.val.app (Opposite.op (⊤ : (Spec R).Opens))).hom) h
  let e := freeModuleSectionsEquivOnOpen (Spec R) ⊤ 1
  have hv := LinearMap.congr_fun hs (e.symm (fun _ => 1))
  change e.symm (fun _ => 1) = 0 at hv
  have hh := congrArg e hv
  have hh' : (fun _ : Fin 1 => (1 : Γ(Spec R, ⊤))) = 0 := by
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using hh
  have hz : (1 : Γ(Spec R, ⊤)) = 0 := congrFun hh' 0
  have hR := congrArg (Scheme.ΓSpecIso R).hom hz
  simp only [map_one, map_zero, one_ne_zero] at hR

/-- The common integer rank-one carrier is nonzero, detected on actual global sections. -/
theorem integer_identity_ne_zero : (𝟙 (freeModule integerScheme 1)) ≠ 0 :=
  spectrum_identity_ne_zero (CommRingCat.of ℤ)

/-- Transport a nonzero identity across an actual sheaf isomorphism. -/
private theorem identity_ne_zero_of_iso {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (hN : (𝟙 N) ≠ 0) : (𝟙 M) ≠ 0 := by
  intro hM
  apply hN
  calc
    _ = e.inv ≫ (𝟙 M) ≫ e.hom := by simp
    _ = 0 := by rw [hM]; simp

/-- A zero morphism onto a nonzero sheaf cannot be an epimorphism. -/
private theorem zero_not_epi {X : Scheme.{0}} {M N : X.Modules} (hN : (𝟙 N) ≠ 0) :
    ¬ Epi (0 : M ⟶ N) := by
  intro h
  letI := h
  apply hN
  apply (cancel_epi (0 : M ⟶ N)).1
  simp

/-- Zero input makes actual all-word reachability zero. -/
theorem zeroInput_reach (o : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) (s : Unit) :
    allWordReachMap (rankOneSystem integerScheme 0 o) s = 0 := by
  apply Sigma.hom_ext (C := integerScheme.Modules)
  intro w
  simp [allWordReachMap, rankOneSystem]

/-- The same nonzero rank-one carrier with zero input is not minimal. -/
theorem zeroInput_not_isMinimal (o : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) :
    ¬ IsMinimal (rankOneSystem integerScheme 0 o) := by
  intro h
  have hr := h.1 ()
  rw [zeroInput_reach] at hr
  exact zero_not_epi integer_identity_ne_zero hr

/-- Zero observation makes the coproduct of individual word duals zero. -/
theorem zeroObservation_dual (i : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) (s : Unit) :
    allWordDualObservationMap (rankOneSystem integerScheme i 0) s = 0 := by
  apply sum_desc_zero (X := integerScheme)
    (fun w : OutputWord NoOperation s => dualModule (X := integerScheme) (freeModule integerScheme 1))
  intro w
  simp [rankOneSystem, dualMap_zero]

/-- The dual rank-one sheaf is nonzero, by its actual finite-free dual comparison. -/
theorem integer_dual_identity_ne_zero : (𝟙 (dualModule (X := integerScheme) (freeModule integerScheme 1))) ≠ 0 := by
  intro h
  apply integer_identity_ne_zero
  calc
    _ = (freeModuleDualIso integerScheme 1).inv ≫ 𝟙 _ ≫
        (freeModuleDualIso integerScheme 1).hom := by simp
    _ = 0 := by rw [h]; simp

/-- The same nonzero rank-one carrier with zero observation is not minimal. -/
theorem zeroObservation_not_isMinimal (i : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) :
    ¬ IsMinimal (rankOneSystem integerScheme i 0) := by
  intro h
  have ho := h.2 ()
  rw [zeroObservation_dual] at ho
  exact zero_not_epi integer_dual_identity_ne_zero ho

/-- No-operation names form a finite family, as required by Lemma 23.8. -/
instance noOperation_finite (s t : Unit) : Finite (NoOperation s t) :=
  inferInstanceAs (Finite Empty)

/-- The rank-one integer fixture does not satisfy a rank-zero claim. -/
theorem rankOneSystem_not_hasRanks_zero (i o : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) :
    ¬ HasRanks (rankOneSystem integerScheme i o) (fun _ => 0) := by
  intro h
  let U : integerScheme.affineOpens := ⟨⊤, isAffineOpen_top integerScheme⟩
  obtain ⟨N, ⟨e⟩, ranks⟩ := (rankOneSystem_hasRanks integerScheme i o ()).2 U
  let p : PrimeSpectrum Γ(integerScheme, ⊤) :=
    (⟨⊥, inferInstance⟩ : PrimeSpectrum ℤ).comap (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom
  have hz := (h ()).2 U |>.rank N e p
  have ho := ranks p
  have bad : (1 : ℕ) = 0 := ho.symm.trans hz
  exact Nat.one_ne_zero bad

/-- The identity fixture satisfies the actual finite-word stalk condition at every point. -/
theorem identity_minimalAt (x : integerScheme) :
    MinimalAt (rankOneSystem integerScheme (𝟙 _) (𝟙 _)) 0 x := by
  simpa using (isMinimal_iff_forall_minimalAt
    (rankOneSystem integerScheme (𝟙 _) (𝟙 _)) (fun _ => 1)
    (rankOneSystem_hasRanks integerScheme (𝟙 _) (𝟙 _)) (by simp)).mp
      (identity_isMinimal integerScheme) x

/-- The zero-input fixture fails the actual finite-word stalk condition at some point. -/
theorem zeroInput_exists_not_minimalAt :
    ∃ x : integerScheme, ¬ MinimalAt (rankOneSystem integerScheme 0 (𝟙 _)) 0 x := by
  classical
  by_contra h
  have hall : ∀ x : integerScheme, MinimalAt (rankOneSystem integerScheme 0 (𝟙 _)) 0 x := by
    simpa using h
  have hm := (isMinimal_iff_forall_minimalAt
    (rankOneSystem integerScheme 0 (𝟙 _)) (fun _ => 1)
    (rankOneSystem_hasRanks integerScheme 0 (𝟙 _)) (by simp)).mpr (by simpa using hall)
  exact zeroInput_not_isMinimal (𝟙 _) hm

/-- Lemma 23.8 gives actual local retractions for the positive integer fixture. -/
theorem identity_observation_locallySplit :
    IsLocallySplitMono (boundedObservationMap
      (rankOneSystem integerScheme (𝟙 _) (𝟙 _)) () 0) := by
  simpa using (identity_isMinimal integerScheme).observation_locallySplit
    (rankOneSystem_hasRanks integerScheme (𝟙 _) (𝟙 _)) (by simp) ()

/-- The residue characteristic-two spectrum used for actual scheme pullback. -/
abbrev binaryScheme : Scheme.{0} := Spec (CommRingCat.of (ZMod 2))

/-- Reduction modulo two is the actual morphism of spectra induced by the ring map. -/
def reductionModTwo : binaryScheme ⟶ integerScheme :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- Every structure-ring section on the binary spectrum has characteristic two. -/
private theorem binary_section_two (U : binaryScheme.Opens) : (2 : Γ(binaryScheme, U)) = 0 := by
  have ht : (2 : Γ(binaryScheme, ⊤)) = 0 := by
    have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).inv
      (show (2 : ZMod 2) = 0 by decide)
    simpa only [map_ofNat, map_zero] using h
  have h := congrArg (binaryScheme.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ht
  simpa only [map_ofNat, map_zero] using h

/-- Doubling the identity of any actual sheaf on the binary spectrum is zero. -/
private theorem binary_double_identity (M : binaryScheme.Modules) : (𝟙 M) + (𝟙 M) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change x + x = 0
  rw [← two_smul Γ(binaryScheme, U) x, binary_section_two U, zero_smul]

/-- The integer observation is multiplication by two on the actual coordinate sheaf. -/
def integerTwice : freeModule integerScheme 1 ⟶ freeModule integerScheme 1 := (𝟙 _) + (𝟙 _)

/-- The actual scheme pullback of the integer observation is zero. -/
theorem integerTwice_pullback_zero :
    (Scheme.Modules.pullback reductionModTwo).map integerTwice = 0 := by
  change (Scheme.Modules.pullback reductionModTwo).map ((𝟙 _) + (𝟙 _)) = 0
  rw [Functor.map_add, CategoryTheory.Functor.map_id]
  exact binary_double_identity _

/-- Actual pullback also kills the dual of the integer observation. -/
theorem integerTwice_dual_pullback_zero :
    (Scheme.Modules.pullback reductionModTwo).map (dualMap integerTwice) = 0 := by
  rw [integerTwice, dualMap_add, dualMap_id, Functor.map_add, CategoryTheory.Functor.map_id]
  exact binary_double_identity _

/-- The integer dual observation is not an epimorphism: its actual binary pullback is zero. -/
theorem integerTwice_dual_not_epi : ¬ Epi (dualMap integerTwice) := by
  intro h
  letI := h
  let F := Scheme.Modules.pullback reductionModTwo
  have hepi : Epi (F.map (dualMap integerTwice)) := F.map_epi _
  rw [integerTwice_dual_pullback_zero] at hepi
  let e : F.obj (dualModule (X := integerScheme) (freeModule integerScheme 1)) ≅
      freeModule binaryScheme 1 :=
    F.mapIso (freeModuleDualIso integerScheme 1) ≪≫ freeModulePullbackIso reductionModTwo 1
  exact zero_not_epi (identity_ne_zero_of_iso e
    (spectrum_identity_ne_zero (CommRingCat.of (ZMod 2)))) hepi

/-- Injective coefficient maps induce monomorphisms of actual associated sheaves. -/
private theorem tilde_map_mono {R : CommRingCat.{0}} {M N : ModuleCat R}
    (f : M ⟶ N) (hf : Function.Injective f.hom) : Mono (C := (Spec R).Modules) (tilde.map f) := by
  constructor
  intro P g h w
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  apply Subtype.ext
  funext p
  apply LocalizedModule.map_injective p.1.asIdeal.primeCompl f.hom hf
  have hw := congrArg (fun k : P ⟶ tilde N => ((k.val.app (Opposite.op U)) a).1 p) w
  exact hw

/-- Monicity of an injective coefficient map survives actual coordinate isomorphisms. -/
private theorem conjugate_tilde_mono {R : CommRingCat.{0}} {M N : ModuleCat R}
    {P Q : (Spec R).Modules} (e : P ≅ tilde M) (k : Q ≅ tilde N)
    (f : M ⟶ N) (hf : Function.Injective f.hom) :
    Mono (e.hom ≫ tilde.map f ≫ k.inv) := by
  letI := tilde_map_mono f hf
  infer_instance

/-- Conjugating twice the identity respects the actual sheaf coordinates. -/
private theorem conjugate_double {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) :
    e.hom ≫ ((𝟙 N) + (𝟙 N)) ≫ e.inv = (𝟙 M) + (𝟙 M) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Iso.hom_inv_id]

/-- The sheaf observation agrees with tilde of the original integer linear map. -/
theorem integerTwice_eq_tilde :
    integerTwice = integerCoordinateIso.hom ≫
      tilde.map (ModuleCat.ofHom MinimalRing.IntegerExample.twice) ≫ integerCoordinateIso.inv := by
  have hc : ModuleCat.ofHom MinimalRing.IntegerExample.twice =
      (𝟙 (ModuleCat.of ℤ ℤ)) + (𝟙 (ModuleCat.of ℤ ℤ)) := by
    apply ModuleCat.hom_ext
    change MinimalRing.IntegerExample.twice = LinearMap.id + LinearMap.id
    apply LinearMap.ext
    intro x
    exact two_smul ℤ x
  rw [hc, tilde.map_add, tilde.map_id]
  exact (conjugate_double integerCoordinateIso).symm

/-- Multiplication by two is monic on the actual integer coordinate sheaf. -/
theorem integerTwice_mono : Mono integerTwice := by
  rw [integerTwice_eq_tilde]
  exact conjugate_tilde_mono integerCoordinateIso integerCoordinateIso
    (ModuleCat.ofHom MinimalRing.IntegerExample.twice) MinimalRing.IntegerExample.twice_injective

/-- The integer system has identity input, no named operations, and observation two. -/
def integerSystem := rankOneSystem integerScheme (𝟙 _) integerTwice

/-- The actual all-word observation is monic, since its empty-word projection is monic. -/
theorem integerSystem_observation_mono : Mono (allWordObservationMap integerSystem ()) := by
  let π := productProjection
    (fun w : OutputWord NoOperation () => freeModule integerScheme 1) ⟨(), Word.nil ()⟩
  have he : allWordObservationMap integerSystem () ≫ π = integerTwice := by
    simp [π, allWordObservationMap, lift_productProjection, integerSystem, rankOneSystem]
  haveI : Mono (allWordObservationMap integerSystem () ≫ π) := by
    rw [he]
    exact integerTwice_mono
  exact mono_of_mono (allWordObservationMap integerSystem ()) π

/-- Every finite-word observation of the integer example is monic, including bound zero. -/
theorem integerSystem_boundedObservation_mono (d : ℕ) :
    Mono (boundedObservationMap integerSystem () d) := by
  let w : ShortOutputWord NoOperation () d := ⟨⟨(), Word.nil ()⟩, by simp [Word.length]⟩
  let π := productProjection
    (fun _ : ShortOutputWord NoOperation () d => freeModule integerScheme 1) w
  have he : boundedObservationMap integerSystem () d ≫ π = integerTwice := by
    simp [π, boundedObservationMap, lift_productProjection, integerSystem, rankOneSystem, w]
  haveI : Mono (boundedObservationMap integerSystem () d ≫ π) := by
    rw [he]
    exact integerTwice_mono
  exact mono_of_mono (boundedObservationMap integerSystem () d) π

/-- Constant coproduct descent factors through its fold map, for abstract sheaves. -/
private theorem constant_desc_factor {X : Scheme.{0}} {J : Type} (M N : X.Modules) (f : M ⟶ N) :
    Sigma.desc (fun _ : J => f) = sumFold (J := J) M ≫ f := by
  apply Sigma.hom_ext
  intro j
  simp [sumFold]

/-- No-operation word duals are the actual individual observation duals. -/
private theorem rankOneSystem_dual_factor (X : Scheme.{0}) (i o : freeModule X 1 ⟶ freeModule X 1)
    (s : Unit) :
    allWordDualObservationMap (rankOneSystem X i o) s =
      sumFold (J := OutputWord NoOperation s) (dualModule (X := X) (freeModule X 1)) ≫
        dualMap o := by
  rw [← constant_desc_factor]
  apply sum_desc_congr (X := X)
    (fun _ : OutputWord NoOperation s => dualModule (X := X) (freeModule X 1))
  intro w
  rw [evaluate_rankOneSystem]
  simp [rankOneSystem]

/-- Monicity of the actual observation does not imply minimality in the integer example. -/
theorem integerSystem_not_isMinimal : ¬ IsMinimal integerSystem := by
  intro h
  have hd := h.2 ()
  change Epi (allWordDualObservationMap (rankOneSystem integerScheme (𝟙 _) integerTwice) ()) at hd
  rw [rankOneSystem_dual_factor] at hd
  letI := hd
  exact integerTwice_dual_not_epi (epi_of_epi
    (sumFold (J := OutputWord NoOperation ()) (dualModule (X := integerScheme) (freeModule integerScheme 1)))
    (dualMap integerTwice))

/-- The actual abelian-group stalk map of a zero sheaf morphism is zero. -/
private theorem moduleStalk_map_zero {X : Scheme.{0}} (x : X) (M N : X.Modules) :
    (moduleStalkFunctor X x).map (0 : M ⟶ N) = 0 := by
  change (TopCat.Presheaf.stalkFunctor Ab x).map ((toPresheaf X).map (0 : M ⟶ N)) = 0
  apply TopCat.Presheaf.stalk_hom_ext M.presheaf
  intro U hxU
  rw [TopCat.Presheaf.stalkFunctor_map_germ]
  change (0 : Γ(M, U) ⟶ Γ(N, U)) ≫ N.presheaf.germ U x hxU = M.presheaf.germ U x hxU ≫ 0
  simp

/-- A locally split zero map forces its actual source sheaf to be zero. -/
private theorem identity_zero_of_zero_locallySplit {X : Scheme.{0}} {M N : X.Modules}
    (h : IsLocallySplitMono (0 : M ⟶ N)) : (𝟙 M) = 0 := by
  have hepi : Epi (0 : M ⟶ M) := epi_of_moduleStalk_epi _ (fun x => by
    obtain ⟨U, hxU, r, hr⟩ := h x
    change (0 : M.restrict U.ι ⟶ N.restrict U.ι) ≫ r = 𝟙 _ at hr
    rw [zero_comp] at hr
    let y : U := ⟨x, hxU⟩
    let G := moduleStalkFunctor U y
    let e : G.obj (M.restrict U.ι) ≅ (moduleStalkFunctor X x).obj M :=
      (restrictStalkNatIso U.ι y).app M
    have hlocal := congrArg G.map hr
    rw [moduleStalk_map_zero, CategoryTheory.Functor.map_id] at hlocal
    have hz : (𝟙 ((moduleStalkFunctor X x).obj M)) = 0 := by
      calc
        _ = e.inv ≫ 𝟙 _ ≫ e.hom := by simp
        _ = 0 := by rw [← hlocal]; simp
    rw [moduleStalk_map_zero, ← hz]
    infer_instance)
  letI := hepi
  apply (cancel_epi (0 : M ⟶ M)).1
  simp

/-- The zero observation on the same nonzero rank-one sheaf admits no local splitting. -/
theorem zeroObservation_not_locallySplit :
    ¬ IsLocallySplitMono (0 : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) :=
  fun h => integer_identity_ne_zero (identity_zero_of_zero_locallySplit h)

/-- Zero observation makes every actual finite-word observation map zero. -/
theorem zeroObservation_bounded_zero (d : ℕ) :
    boundedObservationMap (rankOneSystem integerScheme (𝟙 _) 0) () d = 0 := by
  apply product_lift_zero (X := integerScheme)
    (fun _ : ShortOutputWord NoOperation () d => freeModule integerScheme 1)
  intro w
  simp [rankOneSystem]

/-- The actual finite-word map of the zero-observation fixture has no local splitting. -/
theorem zeroObservation_bounded_not_locallySplit (d : ℕ) :
    ¬ IsLocallySplitMono (boundedObservationMap (rankOneSystem integerScheme (𝟙 _) 0) () d) := by
  rw [zeroObservation_bounded_zero]
  exact fun h => integer_identity_ne_zero (identity_zero_of_zero_locallySplit h)

/-- A genuine written linear Law requires the observation at the unique sort to vanish. -/
def zeroObservationLaws : LinearLawPresentation ℤ NoOperation where
  Index := Unit
  law _ := {
    source := .state ()
    target := .output ()
    left := .observe ()
    right := .zero }

/-- The zero-observation fixture satisfies its actual written equation on every affine open. -/
theorem zeroObservation_satisfiesLinearLaws :
    SatisfiesLinearLaws zeroObservationLaws (𝟙 integerScheme)
      (rankOneSystem integerScheme (𝟙 _) 0) := by
  rw [satisfiesLinearLaws_iff_sheaf]
  intro i
  rfl

/-- The identity-observation fixture fails that same written equation on the nonzero sheaf. -/
theorem identity_not_satisfiesLinearLaws :
    ¬ SatisfiesLinearLaws zeroObservationLaws (𝟙 integerScheme)
      (rankOneSystem integerScheme (𝟙 _) (𝟙 _)) := by
  intro h
  have he := (satisfiesLinearLaws_iff_sheaf _ _ _).mp h ()
  exact integer_identity_ne_zero he

end
end SHIGURE.MinimalScheme.Examples
