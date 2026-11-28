import Formal.SHIGURE.Part2.MinimalScheme.GeometryCore

/-!
# Actual classification of minimal realizations

The classifier is built through the Grassmann quotient, short-reachability
open, operation equations, observation bundle, written Laws, and final
finite-observation open. Each comparison is an actual system isomorphism.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules SHIGURE.Minimal SHIGURE.SchemeDescent
open scoped BigOperators

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u}
variable {X Y : Scheme.{u}} {p q : S → ℕ}
variable {k : Type u} [CommRing k] [Fintype S] [∀ s t, Finite (Op s t)]

/-- An actual epimorphism is the cokernel of its actual kernel subobject. -/
private def sheafQuotientKernelIso {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    cokernel (Subobject.mk (kernel.ι f)).arrow ≅ N :=
  cokernel.mapIso (f := (Subobject.mk (kernel.ι f)).arrow) (kernel.ι f)
    (Subobject.underlyingIso (kernel.ι f)) (Iso.refl M)
    (by simpa only [Category.comp_id] using
      (Subobject.underlyingIso_hom_comp_eq_mk (kernel.ι f)).symm) ≪≫
    (cokernelIsCokernel (kernel.ι f)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))

/-- The actual cokernel recovery retains its original quotient projection. -/
@[reassoc] private theorem sheafQuotientKernelIso_π {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    cokernel.π (Subobject.mk (kernel.ι f)).arrow ≫ (sheafQuotientKernelIso f).hom = f := by
  simp only [sheafQuotientKernelIso, Iso.trans_hom, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc_assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (kernel.ι f))
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair f 0))) WalkingParallelPair.one

/-- The named free coordinates carry exactly the actual input-word reach map. -/
def inputCoordinateReachMap (A : LinearSystem X Op p q) (s : S) (d : ℕ) :
    coordinateSheaf X (MinimalRing.InputCoordinate (Op := Op) p s d) ⟶ A.carrier s :=
  (inputCoordinateSheafIso X Op p s d).inv ≫ boundedWordReachMap A s d

/-- Actual minimality makes the one-step longer word quotient an epimorphism. -/
theorem inputCoordinateReachMap_epi (A : LinearSystem X Op p q) (n : S → ℕ)
    (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s) (hminimal : IsMinimal A) (s : S) :
    Epi (inputCoordinateReachMap A s (wordBound n + 1)) := by
  have shortEpi := ((isMinimal_iff_bounded A n hrank hpositive).mp hminimal).1 s
  letI := shortEpi
  have composite : Epi (boundedInputInclusion X Op p s (Nat.le_succ (wordBound n)) ≫
      boundedWordReachMap A s (wordBound n + 1)) := by
    rw [boundedInputInclusion_reach]
    exact shortEpi
  letI := composite
  letI : Epi (boundedWordReachMap A s (wordBound n + 1)) :=
    epi_of_epi (boundedInputInclusion X Op p s (Nat.le_succ (wordBound n))) _
  dsimp only [inputCoordinateReachMap]
  infer_instance

/-- A minimal realization determines its actual kernel point of the long-word quotient Grassmannian. -/
def minimalGrassmannPoint (A : LinearSystem X Op p q) (n : S → ℕ)
    (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s) (hminimal : IsMinimal A) (s : S) :
    GrassmannPoint X (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) := by
  letI := inputCoordinateReachMap_epi A n hrank hpositive hminimal s
  exact ⟨Subobject.mk (kernel.ι (inputCoordinateReachMap A s (wordBound n + 1))),
    (hrank s).ofIso (sheafQuotientKernelIso (inputCoordinateReachMap A s (wordBound n + 1))).symm⟩

/-- The actual pulled Grassmann quotient of a minimal system is its original carrier. -/
def minimalGrassmannQuotientIso (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    (Scheme.Modules.pullback ((grassmannHomEquiv k
      (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) T).symm
        (minimalGrassmannPoint A n hrank hpositive hminimal s)).left).obj
      (grassmannUniversalQuotient k (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)) ≅
        A.carrier s := by
  letI := inputCoordinateReachMap_epi A n hrank hpositive hminimal s
  exact grassmannHomEquivSymmQuotientIso k
    (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) T
      (minimalGrassmannPoint A n hrank hpositive hminimal s) ≪≫
    sheafQuotientKernelIso (inputCoordinateReachMap A s (wordBound n + 1))

/-- The quotient-carrier comparison retains the actual input-word columns. -/
@[reassoc] theorem minimalGrassmannQuotientIso_projection (n : S → ℕ)
    (T : Over (Spec (CommRingCat.of k))) (A : LinearSystem T.left Op p q)
    (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s) (hminimal : IsMinimal A) (s : S) :
    grassmannProjectionPullback k (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) T
      ((grassmannHomEquiv k (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) T).symm
        (minimalGrassmannPoint A n hrank hpositive hminimal s)) ≫
      (minimalGrassmannQuotientIso n T A hrank hpositive hminimal s).hom =
    inputCoordinateReachMap A s (wordBound n + 1) := by
  letI := inputCoordinateReachMap_epi A n hrank hpositive hminimal s
  rw [minimalGrassmannQuotientIso, Iso.trans_hom, ← Category.assoc,
    grassmannHomEquivSymmQuotientIso_projection]
  exact sheafQuotientKernelIso_π (inputCoordinateReachMap A s (wordBound n + 1))

/-- Quotient-kernel normalization retains the actual input, operations, and observations by carrier transport. -/
def normalizedMinimalSystem (A : LinearSystem X Op p q) (n : S → ℕ)
    (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s) (hminimal : IsMinimal A) :
    LinearSystem X Op p q := by
  letI : ∀ s, Epi (inputCoordinateReachMap A s (wordBound n + 1)) :=
    inputCoordinateReachMap_epi A n hrank hpositive hminimal
  exact LinearSystem.transportCarriers A
    (fun s => sheafQuotientKernelIso (inputCoordinateReachMap A s (wordBound n + 1)))

/-- The normalization is canonically isomorphic to the original actual minimal realization. -/
def normalizedMinimalSystemIso (A : LinearSystem X Op p q) (n : S → ℕ)
    (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s) (hminimal : IsMinimal A) :
    normalizedMinimalSystem A n hrank hpositive hminimal ≅ A := by
  letI : ∀ s, Epi (inputCoordinateReachMap A s (wordBound n + 1)) :=
    inputCoordinateReachMap_epi A n hrank hpositive hminimal
  exact LinearSystem.transportCarriersIso A
    (fun s => sheafQuotientKernelIso (inputCoordinateReachMap A s (wordBound n + 1)))

/-- The actual long-word quotient kernels classify a minimal system on the Grassmann product. -/
def minimalGrassmannMap (n : S → ℕ)
    (T : Over (Spec (CommRingCat.of k))) (A : LinearSystem T.left Op p q)
    (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s) (hminimal : IsMinimal A) :
    T ⟶ grassmannProduct k Op p n :=
  Pi.lift (fun s => (grassmannHomEquiv k
    (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) T).symm
      (minimalGrassmannPoint A n hrank hpositive hminimal s))

/-- The product-classifying map pulls its actual universal states back to the original carriers. -/
def minimalGrassmannStateIso (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    (Scheme.Modules.pullback (minimalGrassmannMap n T A hrank hpositive hminimal).left).obj
      (grassmannState k Op p n s) ≅ A.carrier s := by
  let f := minimalGrassmannMap n T A hrank hpositive hminimal
  let factors := fun t => grassmannian k
    (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)
  let π := (Pi.π factors s).left
  let Q := grassmannUniversalQuotient k
    (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s)
  have triangle : f ≫ Pi.π factors s =
      (grassmannHomEquiv k (MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)) (n s) T).symm
        (minimalGrassmannPoint A n hrank hpositive hminimal s) := Pi.lift_π _ s
  have leftTriangle := congrArg (fun z : T ⟶ factors s => z.left) triangle
  exact modulePullbackFactorIso f.left π _ leftTriangle Q
    (minimalGrassmannQuotientIso n T A hrank hpositive hminimal s)

/-- The product-state comparison identifies the actual long universal quotient with the original long reach map. -/
theorem minimalGrassmannStateIso_longProjection (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    boundedInputMapPullback (minimalGrassmannMap n T A hrank hpositive hminimal).left
      Op p s (wordBound n + 1) (grassmannLongProjection k Op p n s) ≫
      (minimalGrassmannStateIso n T A hrank hpositive hminimal s).hom =
    boundedWordReachMap A s (wordBound n + 1) := by
  let f := minimalGrassmannMap n T A hrank hpositive hminimal
  let factors := fun t => grassmannian k
    (MinimalRing.InputCoordinate (Op := Op) p t (wordBound n + 1)) (n t)
  let π := (Pi.π factors s).left
  let J := MinimalRing.InputCoordinate (Op := Op) p s (wordBound n + 1)
  let Q := grassmannUniversalQuotient k J (n s)
  let q₀ := grassmannUniversalProjection k J (n s)
  let K := minimalGrassmannPoint A n hrank hpositive hminimal s
  let fₛ := (grassmannHomEquiv k J (n s) T).symm K
  have triangle : f ≫ Pi.π factors s = fₛ := Pi.lift_π _ s
  have leftTriangle := congrArg (fun z : T ⟶ factors s => z.left) triangle
  let c := Scheme.Modules.pullbackComp f.left π
  let d := Scheme.Modules.pullbackCongr leftTriangle
  let e := minimalGrassmannQuotientIso n T A hrank hpositive hminimal s
  have candidate : coordinateMapPullback fₛ.left q₀ ≫ e.hom =
      inputCoordinateReachMap A s (wordBound n + 1) :=
    minimalGrassmannQuotientIso_projection n T A hrank hpositive hminimal s
  exact inputCoordinateProjection_pullback_comp_eq f.left π fₛ.left leftTriangle Op p s
    (wordBound n + 1) q₀ e (boundedWordReachMap A s (wordBound n + 1)) candidate

/-- The same comparison also retains the actual short-word quotient. -/
theorem minimalGrassmannStateIso_shortProjection (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    boundedInputMapPullback (minimalGrassmannMap n T A hrank hpositive hminimal).left
      Op p s (wordBound n) (grassmannShortProjection k Op p n s) ≫
      (minimalGrassmannStateIso n T A hrank hpositive hminimal s).hom =
    boundedWordReachMap A s (wordBound n) := by
  exact boundedReachComparison_restrict (minimalGrassmannMap n T A hrank hpositive hminimal).left A s (Nat.le_succ _)
    (grassmannLongProjection k Op p n s) (minimalGrassmannStateIso n T A hrank hpositive hminimal s)
    (minimalGrassmannStateIso_longProjection n T A hrank hpositive hminimal s)

/-- Actual minimality makes the pulled product short quotient surjective. -/
theorem minimalGrassmannShortProjection_epi (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    Epi ((Scheme.Modules.pullback (minimalGrassmannMap n T A hrank hpositive hminimal).left).map
      (grassmannShortProjection k Op p n s)) := by
  have short := ((isMinimal_iff_bounded A n hrank hpositive).mp hminimal).1 s
  have composite : Epi (boundedInputMapPullback (minimalGrassmannMap n T A hrank hpositive hminimal).left
      Op p s (wordBound n) (grassmannShortProjection k Op p n s) ≫
      (minimalGrassmannStateIso n T A hrank hpositive hminimal s).hom) := by
    rw [minimalGrassmannStateIso_shortProjection]
    exact short
  letI : Epi ((boundedInputModulePullbackIso
      (minimalGrassmannMap n T A hrank hpositive hminimal).left Op p s (wordBound n)).inv ≫
      (Scheme.Modules.pullback (minimalGrassmannMap n T A hrank hpositive hminimal).left).map
        (grassmannShortProjection k Op p n s) ≫
      (minimalGrassmannStateIso n T A hrank hpositive hminimal s).hom) := composite
  have last : Epi ((Scheme.Modules.pullback (minimalGrassmannMap n T A hrank hpositive hminimal).left).map
      (grassmannShortProjection k Op p n s) ≫
      (minimalGrassmannStateIso n T A hrank hpositive hminimal s).hom) :=
    epi_of_epi (boundedInputModulePullbackIso
      (minimalGrassmannMap n T A hrank hpositive hminimal).left Op p s (wordBound n)).inv _
  exact (epi_comp_iff_of_isIso _ _).mp last

/-- The actual Grassmann classifier of a minimal system lies in the short-reachability open. -/
theorem minimalGrassmannMap_range_shortReach (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    Set.range (minimalGrassmannMap n T A hrank hpositive hminimal).left ⊆ shortReachOpen k Op p n := by
  let f := minimalGrassmannMap n T A hrank hpositive hminimal
  rintro y ⟨x, rfl⟩
  change ∀ s, Epi ((moduleStalkFunctor _ (f.left x)).map (grassmannShortProjection k Op p n s))
  intro s
  have source := (boundedInputModule_isFiniteLocallyFree (Op := Op) (grassmannProduct k Op p n).left p s (wordBound n)).quasiCoherent
  have target := (grassmannState_rank k Op p n s).1
  letI := minimalGrassmannShortProjection_epi n T A hrank hpositive hminimal s
  exact (epi_pullback_stalk_iff f.left _ source target x).mp
    (epi_moduleStalk_of_epi _ (source.pullback (f := f.left))
      (target.pullback (f := f.left)).quasiCoherent x)

/-- The actual Grassmann classifier has its uniquely determined lift to the short-reachability open. -/
def minimalShortReachMap (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) : T ⟶ shortReachSpace k Op p n := by
  let f := minimalGrassmannMap n T A hrank hpositive hminimal
  let h : Set.range f.left ⊆ Set.range (shortReachOpen k Op p n).ι := by
    rw [Scheme.Opens.range_ι]
    exact minimalGrassmannMap_range_shortReach n T A hrank hpositive hminimal
  refine Over.homMk (IsOpenImmersion.lift (shortReachOpen k Op p n).ι f.left h) ?_
  change IsOpenImmersion.lift (shortReachOpen k Op p n).ι f.left h ≫
    ((shortReachOpen k Op p n).ι ≫ (grassmannProduct k Op p n).hom) = T.hom
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  exact Over.w f

/-- The short-reachability lift retains its actual product-classifying morphism. -/
theorem minimalShortReachMap_fac (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    (minimalShortReachMap n T A hrank hpositive hminimal).left ≫ (shortReachOpen k Op p n).ι =
      (minimalGrassmannMap n T A hrank hpositive hminimal).left := by
  dsimp only [minimalShortReachMap]
  exact IsOpenImmersion.lift_fac _ _ _

/-- The actual short-reachability classifier identifies its pulled states with the given system. -/
def minimalShortReachStateIso (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    (Scheme.Modules.pullback (minimalShortReachMap n T A hrank hpositive hminimal).left).obj
      (shortReachState k Op p n s) ≅ A.carrier s :=
  modulePullbackFactorIso ((minimalShortReachMap n T A hrank hpositive hminimal).left) (shortReachOpen k Op p n).ι ((minimalGrassmannMap n T A hrank hpositive hminimal).left)
    (minimalShortReachMap_fac n T A hrank hpositive hminimal) (grassmannState k Op p n s)
    (minimalGrassmannStateIso n T A hrank hpositive hminimal s)

/-- The short-reachability lift retains the actual long-word quotient columns. -/
theorem minimalShortReachStateIso_longProjection (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    boundedInputMapPullback (minimalShortReachMap n T A hrank hpositive hminimal).left
      Op p s (wordBound n + 1) (shortReachLongProjection k Op p n s) ≫
      (minimalShortReachStateIso n T A hrank hpositive hminimal s).hom =
    boundedWordReachMap A s (wordBound n + 1) := by
  exact boundedInputMapPullback_comp_congr_eq ((minimalShortReachMap n T A hrank hpositive hminimal).left) (shortReachOpen k Op p n).ι ((minimalGrassmannMap n T A hrank hpositive hminimal).left)
    (minimalShortReachMap_fac n T A hrank hpositive hminimal) Op p s (wordBound n + 1)
    (grassmannLongProjection k Op p n s) (minimalGrassmannStateIso n T A hrank hpositive hminimal s)
    (boundedWordReachMap A s (wordBound n + 1)) (minimalGrassmannStateIso_longProjection n T A hrank hpositive hminimal s)

/-- The short-reachability lift retains the actual short-word quotient columns. -/
theorem minimalShortReachStateIso_shortProjection (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    boundedInputMapPullback (minimalShortReachMap n T A hrank hpositive hminimal).left
      Op p s (wordBound n) (shortReachProjection k Op p n s) ≫
      (minimalShortReachStateIso n T A hrank hpositive hminimal s).hom =
    boundedWordReachMap A s (wordBound n) := by
  exact boundedReachComparison_restrict (minimalShortReachMap n T A hrank hpositive hminimal).left A s (Nat.le_succ _)
    (shortReachLongProjection k Op p n s) (minimalShortReachStateIso n T A hrank hpositive hminimal s)
    (minimalShortReachStateIso_longProjection n T A hrank hpositive hminimal s)

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Actual short and long reach comparisons kill the pulled kernel-operation composite. -/
private theorem wordQuotient_kernel_operation_vanish (g : Y ⟶ X) (A : LinearSystem Y Op p q)
    {s t : S} (e : Op s t) (d : ℕ) {Q Q' : X.Modules}
    (r : boundedInputModule X Op p s d ⟶ Q)
    (l : boundedInputModule X Op p t (d + 1) ⟶ Q')
    (es : (Scheme.Modules.pullback g).obj Q ≅ A.carrier s)
    (et : (Scheme.Modules.pullback g).obj Q' ≅ A.carrier t)
    (hr : boundedInputMapPullback g Op p s d r ≫ es.hom = boundedWordReachMap A s d)
    (hl : boundedInputMapPullback g Op p t (d + 1) l ≫ et.hom = boundedWordReachMap A t (d + 1)) :
    (Scheme.Modules.pullback g).map (kernel.ι r ≫ boundedInputExtend X Op p e d ≫ l) = 0 := by
  let F := Scheme.Modules.pullback g
  let bs := boundedInputModulePullbackIso g Op p s (d)
  let bt := boundedInputModulePullbackIso g Op p t (d + 1)
  have extend : F.map (boundedInputExtend _ Op p e (d)) =
      bs.hom ≫ boundedInputExtend Y Op p e (d) ≫ bt.inv := by
    apply (cancel_epi bs.inv).1
    simpa only [Iso.inv_hom_id_assoc] using
      (boundedInputExtend_pullback g Op p e (d)).symm
  have long : bt.inv ≫ F.map (l) ≫ et.hom =
      boundedWordReachMap A t (d + 1) :=
    hl
  have short : bs.inv ≫ F.map (r) ≫ es.hom =
      boundedWordReachMap A s (d) :=
    hr
  apply (cancel_mono et.hom).1
  change F.map (kernel.ι (r) ≫
    boundedInputExtend _ Op p e (d) ≫ l) ≫ et.hom = 0 ≫ et.hom
  rw [F.map_comp, F.map_comp, extend]
  simp only [Category.assoc, zero_comp]
  rw [long, boundedInputExtend_reach, ← short]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_comp_assoc, kernel.condition, F.map_zero, zero_comp]


/-- A minimal system satisfies the actual kernel-operation equations on its short-reach classifier. -/
theorem minimalShortReachMap_kernelOperationMap (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) {s t : S} (e : Op s t) :
    (Scheme.Modules.pullback (minimalShortReachMap n T A hrank hpositive hminimal).left).map
      (kernelOperationMap k Op p n e) = 0 := by
  exact wordQuotient_kernel_operation_vanish (minimalShortReachMap n T A hrank hpositive hminimal).left
    A e (wordBound n) (shortReachProjection k Op p n s) (shortReachLongProjection k Op p n t)
    (minimalShortReachStateIso n T A hrank hpositive hminimal s)
    (minimalShortReachStateIso n T A hrank hpositive hminimal t)
    (minimalShortReachStateIso_shortProjection n T A hrank hpositive hminimal s)
    (minimalShortReachStateIso_longProjection n T A hrank hpositive hminimal t)

/-- The kernel-operation equations give the actual factorization of a minimal system. -/
def minimalOperationMap (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) : T.left ⟶ (operationZeroSpace k Op p n).left :=
  (Classical.choice ((operationZeroSpace_factor_iff k Op p n T.left
    (minimalShortReachMap n T A hrank hpositive hminimal).left).mpr
      (fun _ _ e => minimalShortReachMap_kernelOperationMap n T A hrank hpositive hminimal e))).left

/-- The equation-locus factorization retains its actual short-reachability morphism. -/
theorem minimalOperationMap_fac (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    minimalOperationMap n T A hrank hpositive hminimal ≫ (operationZeroSpace k Op p n).hom =
      (minimalShortReachMap n T A hrank hpositive hminimal).left :=
  Over.w (Classical.choice ((operationZeroSpace_factor_iff k Op p n T.left
    (minimalShortReachMap n T A hrank hpositive hminimal).left).mpr
      (fun _ _ e => minimalShortReachMap_kernelOperationMap n T A hrank hpositive hminimal e)))

/-- The equation-locus classifier retains the actual quotient carriers of the realization. -/
def minimalOperationStateIso (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    (Scheme.Modules.pullback (minimalOperationMap n T A hrank hpositive hminimal)).obj
      (operationState k Op p n s) ≅ A.carrier s :=
  modulePullbackFactorIso (minimalOperationMap n T A hrank hpositive hminimal) (operationZeroSpace k Op p n).hom ((minimalShortReachMap n T A hrank hpositive hminimal).left)
    (minimalOperationMap_fac n T A hrank hpositive hminimal) (shortReachState k Op p n s)
    (minimalShortReachStateIso n T A hrank hpositive hminimal s)

/-- The operation-equation classifier retains every actual short-word quotient column. -/
theorem minimalOperationStateIso_shortProjection (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    boundedInputMapPullback (minimalOperationMap n T A hrank hpositive hminimal)
      Op p s (wordBound n) (operationShortProjection k Op p n s) ≫
      (minimalOperationStateIso n T A hrank hpositive hminimal s).hom =
    boundedWordReachMap A s (wordBound n) := by
  exact boundedInputMapPullback_comp_congr_eq (minimalOperationMap n T A hrank hpositive hminimal) (operationZeroSpace k Op p n).hom ((minimalShortReachMap n T A hrank hpositive hminimal).left)
    (minimalOperationMap_fac n T A hrank hpositive hminimal) Op p s (wordBound n)
    (shortReachProjection k Op p n s) (minimalShortReachStateIso n T A hrank hpositive hminimal s)
    (boundedWordReachMap A s (wordBound n)) (minimalShortReachStateIso_shortProjection n T A hrank hpositive hminimal s)

/-- The operation-equation classifier retains every actual long-word quotient column. -/
theorem minimalOperationStateIso_longProjection (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    boundedInputMapPullback (minimalOperationMap n T A hrank hpositive hminimal)
      Op p s (wordBound n + 1) (operationLongProjection k Op p n s) ≫
      (minimalOperationStateIso n T A hrank hpositive hminimal s).hom =
    boundedWordReachMap A s (wordBound n + 1) := by
  exact boundedInputMapPullback_comp_congr_eq (minimalOperationMap n T A hrank hpositive hminimal) (operationZeroSpace k Op p n).hom ((minimalShortReachMap n T A hrank hpositive hminimal).left)
    (minimalOperationMap_fac n T A hrank hpositive hminimal) Op p s (wordBound n + 1)
    (shortReachLongProjection k Op p n s) (minimalShortReachStateIso n T A hrank hpositive hminimal s)
    (boundedWordReachMap A s (wordBound n + 1)) (minimalShortReachStateIso_longProjection n T A hrank hpositive hminimal s)

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Actual reach comparisons identify an operation descended through the actual short quotient. -/
private theorem wordQuotient_operation_comm (g : Y ⟶ X) (A : LinearSystem Y Op p q)
    {s t : S} (e : Op s t) (d : ℕ) {Q Q' : X.Modules}
    (r₀ : boundedInputModule X Op p s d ⟶ Q) [Epi r₀]
    (l₀ : boundedInputModule X Op p t (d + 1) ⟶ Q') (u : Q ⟶ Q')
    (hd : r₀ ≫ u = boundedInputExtend X Op p e d ≫ l₀)
    (es : (Scheme.Modules.pullback g).obj Q ≅ A.carrier s)
    (et : (Scheme.Modules.pullback g).obj Q' ≅ A.carrier t)
    (hr : boundedInputMapPullback g Op p s d r₀ ≫ es.hom = boundedWordReachMap A s d)
    (hl : boundedInputMapPullback g Op p t (d + 1) l₀ ≫ et.hom = boundedWordReachMap A t (d + 1)) :
    (Scheme.Modules.pullback g).map u ≫ et.hom = es.hom ≫ A.operation e := by
  let F := Scheme.Modules.pullback g
  let r := boundedInputMapPullback g Op p s (d) (r₀)
  let l := boundedInputMapPullback g Op p t (d + 1) (l₀)
  letI : Epi r := by dsimp only [r, boundedInputMapPullback]; infer_instance
  have descend : r ≫ F.map (u) =
      boundedInputExtend Y Op p e (d) ≫ l := by
    change ((boundedInputModulePullbackIso g Op p s (d)).inv ≫
      F.map (r₀)) ≫ F.map (u) =
      boundedInputExtend Y Op p e (d) ≫
        ((boundedInputModulePullbackIso g Op p t (d + 1)).inv ≫
          F.map (l₀))
    rw [Category.assoc, ← F.map_comp, hd,
      F.map_comp, ← Category.assoc, ← boundedInputExtend_pullback, Category.assoc]
  apply (cancel_epi r).1
  change r ≫ F.map (u) ≫ et.hom = r ≫ es.hom ≫ A.operation e
  rw [← Category.assoc, descend, Category.assoc,
    hl, ← Category.assoc,
    hr, boundedInputExtend_reach]


/-- The actual classifier identifies the descended operation with the given operation. -/
theorem minimalOperationStateIso_operation (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) {s t : S} (e : Op s t) :
    (Scheme.Modules.pullback (minimalOperationMap n T A hrank hpositive hminimal)).map
      (inducedOperation k Op p n e) ≫
      (minimalOperationStateIso n T A hrank hpositive hminimal t).hom =
    (minimalOperationStateIso n T A hrank hpositive hminimal s).hom ≫ A.operation e := by
  letI := shortReachProjection_epi k Op p n s
  letI : Epi (operationShortProjection k Op p n s) := by
    dsimp only [operationShortProjection]
    infer_instance
  exact wordQuotient_operation_comm (minimalOperationMap n T A hrank hpositive hminimal)
    A e (wordBound n) (operationShortProjection k Op p n s) (operationLongProjection k Op p n t)
    (inducedOperation k Op p n e) (operationShortProjection_inducedOperation k Op p n e)
    (minimalOperationStateIso n T A hrank hpositive hminimal s)
    (minimalOperationStateIso n T A hrank hpositive hminimal t)
    (minimalOperationStateIso_shortProjection n T A hrank hpositive hminimal s)
    (minimalOperationStateIso_longProjection n T A hrank hpositive hminimal t)

/-- Actual short reach comparisons identify the empty-word input of a quotient. -/
private theorem wordQuotient_input_comm (g : Y ⟶ X) (A : LinearSystem Y Op p q) (s : S) (d : ℕ)
    {Q : X.Modules} (r : boundedInputModule X Op p s d ⟶ Q)
    (es : (Scheme.Modules.pullback g).obj Q ≅ A.carrier s)
    (hr : boundedInputMapPullback g Op p s d r ≫ es.hom = boundedWordReachMap A s d) :
    (freeModulePullbackIso g (p s)).inv ≫ (Scheme.Modules.pullback g).map
      (Sigma.ι (fun w : ShortInputWord Op s d => freeModule X (p w.1.1))
        ⟨⟨s, Word.nil s⟩, Nat.zero_le _⟩ ≫ r) ≫ es.hom = A.input s := by
  have column := congrArg (fun z =>
    Sigma.ι (fun w : ShortInputWord Op s d => freeModule Y (p w.1.1))
      ⟨⟨s, Word.nil s⟩, Nat.zero_le _⟩ ≫ z) hr
  simp only [boundedInputMapPullback, Category.assoc, boundedInputModulePullbackIso_inv_ι_assoc,
    ι_boundedWordReachMap, evaluate_nil, Category.comp_id] at column
  simpa only [Functor.map_comp, Category.assoc] using column


/-- The actual classifier identifies the empty-word input with the given input. -/
theorem minimalOperationStateIso_input (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    (freeModulePullbackIso (minimalOperationMap n T A hrank hpositive hminimal) (p s)).inv ≫
      (Scheme.Modules.pullback (minimalOperationMap n T A hrank hpositive hminimal)).map
        (inducedInput k Op p n s) ≫
      (minimalOperationStateIso n T A hrank hpositive hminimal s).hom = A.input s := by
  exact wordQuotient_input_comm (minimalOperationMap n T A hrank hpositive hminimal) A s (wordBound n)
    (operationShortProjection k Op p n s) (minimalOperationStateIso n T A hrank hpositive hminimal s)
    (minimalOperationStateIso_shortProjection n T A hrank hpositive hminimal s)

/-- The actual output maps select a point of the observation bundle over the operation classifier. -/
def minimalObservationPoint (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    Over.mk (minimalOperationMap n T A hrank hpositive hminimal) ⟶ observationBundle k Op p q n :=
  (observationBundleHomEquiv k Op p q n T.left (minimalOperationMap n T A hrank hpositive hminimal)).symm
    (fun s => (minimalOperationStateIso n T A hrank hpositive hminimal s).hom ≫ A.observe s)

/-- The actual observation-bundle classifier of a minimal realization. -/
def minimalObservationMap (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) : T.left ⟶ (observationBundle k Op p q n).left :=
  (minimalObservationPoint n T A hrank hpositive hminimal).left

/-- The chosen observation point lies over its actual operation classifier. -/
theorem minimalObservationMap_fac (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    minimalObservationMap n T A hrank hpositive hminimal ≫ (observationBundle k Op p q n).hom =
      minimalOperationMap n T A hrank hpositive hminimal :=
  Over.w (minimalObservationPoint n T A hrank hpositive hminimal)

/-- The observation classifier retains the actual quotient carriers of the realization. -/
def minimalObservationStateIso (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) (s : S) :
    (Scheme.Modules.pullback (minimalObservationMap n T A hrank hpositive hminimal)).obj
      ((Scheme.Modules.pullback (observationBundle k Op p q n).hom).obj (operationState k Op p n s)) ≅
        A.carrier s :=
  modulePullbackFactorIso (minimalObservationMap n T A hrank hpositive hminimal) (observationBundle k Op p q n).hom (minimalOperationMap n T A hrank hpositive hminimal)
    (minimalObservationMap_fac n T A hrank hpositive hminimal) (operationState k Op p n s)
    (minimalOperationStateIso n T A hrank hpositive hminimal s)

/-- The observation classifier retains the actual coefficient morphism. -/
theorem minimalObservationMap_base (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    minimalObservationMap n T A hrank hpositive hminimal ≫ (observationBundle k Op p q n).hom ≫
      (operationZeroSpace k Op p n).hom ≫ (shortReachSpace k Op p n).hom = T.hom := by
  rw [← Category.assoc, ← Category.assoc, minimalObservationMap_fac,
    minimalOperationMap_fac]
  exact Over.w (minimalShortReachMap n T A hrank hpositive hminimal)

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- An established actual input comparison is retained through a factored pullback. -/
private theorem fixedInputMapPullback_factor_eq {Z : Scheme.{u}}
    (f : Y ⟶ X) (g : X ⟶ Z) (h : Y ⟶ Z) (triangle : f ≫ g = h)
    (m : ℕ) {Q : Z.Modules} {M : Y.Modules} (r : freeModule Z m ⟶ Q)
    (e : (Scheme.Modules.pullback h).obj Q ≅ M) (v : freeModule Y m ⟶ M)
    (he : (freeModulePullbackIso h m).inv ≫ (Scheme.Modules.pullback h).map r ≫ e.hom = v) :
    ((freeModulePullbackIso f m).inv ≫
      (Scheme.Modules.pullback f).map ((freeModulePullbackIso g m).inv ≫ (Scheme.Modules.pullback g).map r)) ≫
      (modulePullbackFactorIso f g h triangle Q e).hom = v := by
  simpa only [Category.assoc] using (fixedInputMapPullback_factor f g h triangle m r e).trans he

/-- The actual observation classifier preserves every primitive input and operation. -/
def minimalObservationSystemIso (n : S → ℕ) (T : Over (Spec (CommRingCat.of k)))
    (A : LinearSystem T.left Op p q) (hrank : HasRanks A n) (hpositive : 0 < ∑ s, n s)
    (hminimal : IsMinimal A) :
    pullbackSystem (minimalObservationMap n T A hrank hpositive hminimal)
      (observationSystem k Op p q n) ≅ A := by
  apply LinearSystem.isoMk (minimalObservationStateIso n T A hrank hpositive hminimal)
  · intro s
    exact fixedInputMapPullback_factor_eq (minimalObservationMap n T A hrank hpositive hminimal)
      (observationBundle k Op p q n).hom (minimalOperationMap n T A hrank hpositive hminimal)
      (minimalObservationMap_fac n T A hrank hpositive hminimal) (p s) (inducedInput k Op p n s)
      (minimalOperationStateIso n T A hrank hpositive hminimal s) (A.input s)
      (minimalOperationStateIso_input n T A hrank hpositive hminimal s)
  · intro s t e
    exact modulePullbackFactorIso_comm (minimalObservationMap n T A hrank hpositive hminimal)
      (observationBundle k Op p q n).hom (minimalOperationMap n T A hrank hpositive hminimal)
      (minimalObservationMap_fac n T A hrank hpositive hminimal) (inducedOperation k Op p n e) (A.operation e)
      (minimalOperationStateIso n T A hrank hpositive hminimal s)
      (minimalOperationStateIso n T A hrank hpositive hminimal t)
      (minimalOperationStateIso_operation n T A hrank hpositive hminimal e)
  · intro s
    have universal := observationBundleHomEquiv_universal k Op p q n T.left
      (minimalOperationMap n T A hrank hpositive hminimal)
      (minimalObservationPoint n T A hrank hpositive hminimal) s
    have point : observationBundleHomEquiv k Op p q n T.left
        (minimalOperationMap n T A hrank hpositive hminimal)
        (minimalObservationPoint n T A hrank hpositive hminimal) s =
      (minimalOperationStateIso n T A hrank hpositive hminimal s).hom ≫ A.observe s :=
      congrFun ((observationBundleHomEquiv k Op p q n T.left
        (minimalOperationMap n T A hrank hpositive hminimal)).apply_symm_apply _) s
    rw [point] at universal
    simpa only [minimalObservationStateIso, modulePullbackFactorIso, Iso.trans_hom, Category.assoc]
      using universal.symm

/-- Written Laws give the actual closed-locus factorization of the observation classifier. -/
def minimalLawPoint (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    Over.mk (minimalObservationMap n T A.obj A.property.1 hpositive A.property.2.2) ⟶
      linearLawSpace P p q n :=
  Classical.choice ((linearLawSpace_factor_iff P p q n T.left
    (minimalObservationMap n T A.obj A.property.1 hpositive A.property.2.2)).mpr (by
    have base := minimalObservationMap_base n T A.obj A.property.1 hpositive A.property.2.2
    change minimalObservationMap n T A.obj A.property.1 hpositive A.property.2.2 ≫
      observationBaseMap k Op p q n = T.hom at base
    rw [base]
    exact LinearSystem.satisfiesLinearLaws_of_iso P T.hom
      (minimalObservationSystemIso n T A.obj A.property.1 hpositive A.property.2.2).symm A.property.2.1))

/-- The actual classifier on the written-Law zero scheme. -/
def minimalLawMap (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) : T.left ⟶ (linearLawSpace P p q n).left :=
  (minimalLawPoint P p q n hpositive T A).left

/-- The Law factorization retains its actual observation-bundle morphism. -/
theorem minimalLawMap_fac (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    minimalLawMap P p q n hpositive T A ≫ (linearLawSpace P p q n).hom =
      minimalObservationMap n T A.obj A.property.1 hpositive A.property.2.2 :=
  Over.w (minimalLawPoint P p q n hpositive T A)

/-- The Law classifier retains the actual coefficient morphism. -/
theorem minimalLawMap_base (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    minimalLawMap P p q n hpositive T A ≫ lawBaseMap P p q n = T.hom := by
  change minimalLawMap P p q n hpositive T A ≫
    (linearLawSpace P p q n).hom ≫ observationBaseMap k Op p q n = T.hom
  rw [← Category.assoc, minimalLawMap_fac]
  exact minimalObservationMap_base n T A.obj A.property.1 hpositive A.property.2.2

/-- The Law classifier recovers the actual given input-operation-observation system. -/
def minimalLawSystemIso (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    pullbackSystem (minimalLawMap P p q n hpositive T A) (lawSystem P p q n) ≅ A.obj :=
  LinearSystem.pullbackCompIso (linearLawSpace P p q n).hom (minimalLawMap P p q n hpositive T A)
      (observationSystem k Op p q n) ≪≫
    eqToIso (congrArg (fun g => pullbackSystem g (observationSystem k Op p q n))
      (minimalLawMap_fac P p q n hpositive T A)) ≪≫
    minimalObservationSystemIso n T A.obj A.property.1 hpositive A.property.2.2

/-- Actual minimality puts the Law classifier in the finite dual-observation open. -/
theorem minimalLawMap_range_dualObservation (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    Set.range (minimalLawMap P p q n hpositive T A) ⊆ dualObservationOpen P p q n := by
  have hminimal := LinearSystem.isMinimal_of_iso (minimalLawSystemIso P p q n hpositive T A).symm
    A.property.2.2
  have pointwise := (isMinimal_pullback_iff (lawSystem P p q n) n (lawSystem_ranks P p q n)
    hpositive (minimalLawMap P p q n hpositive T A)).mp hminimal
  rintro y ⟨x, rfl⟩
  exact (pointwise x).2

/-- The actual Grassmann-and-equations classifier of every minimal realization. -/
def minimalFamilyClassifyingMap (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) : T ⟶ minimalScheme P p q n := by
  let f := minimalLawMap P p q n hpositive T A
  let h : Set.range f ⊆ Set.range (dualObservationOpen P p q n).ι := by
    rw [Scheme.Opens.range_ι]
    exact minimalLawMap_range_dualObservation P p q n hpositive T A
  refine Over.homMk (IsOpenImmersion.lift (dualObservationOpen P p q n).ι f h) ?_
  change IsOpenImmersion.lift (dualObservationOpen P p q n).ι f h ≫
    ((dualObservationOpen P p q n).ι ≫ lawBaseMap P p q n) = T.hom
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  exact minimalLawMap_base P p q n hpositive T A

/-- The final open lift retains its actual Law-space morphism. -/
theorem minimalFamilyClassifyingMap_fac (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    (minimalFamilyClassifyingMap P p q n hpositive T A).left ≫ (dualObservationOpen P p q n).ι =
      minimalLawMap P p q n hpositive T A := by
  dsimp only [minimalFamilyClassifyingMap]
  exact IsOpenImmersion.lift_fac _ _ _

/-- Pulling back the actual universal system along the constructed classifier recovers the realization. -/
def minimalFamilyClassifyingIso (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k)))
    (A : MinimalRealization P p q n T.hom) :
    pullbackSystem (minimalFamilyClassifyingMap P p q n hpositive T A).left
      (universalMinimalSystem P p q n) ≅ A.obj :=
  LinearSystem.pullbackCompIso (dualObservationOpen P p q n).ι
      (minimalFamilyClassifyingMap P p q n hpositive T A).left (lawSystem P p q n) ≪≫
    eqToIso (congrArg (fun g => pullbackSystem g (lawSystem P p q n))
      (minimalFamilyClassifyingMap_fac P p q n hpositive T A)) ≪≫
    minimalLawSystemIso P p q n hpositive T A

/-- Every actual minimal realization is in the essential image of universal pullback. -/
theorem universalPullbackFunctor_essSurj (P : LinearLawPresentation k Op) (p q n : S → ℕ)
    (hpositive : 0 < ∑ s, n s) (T : Over (Spec (CommRingCat.of k))) :
    (universalPullbackFunctor P p q n hpositive T).EssSurj where
  mem_essImage A := ⟨Discrete.mk (minimalFamilyClassifyingMap P p q n hpositive T A.of),
    ⟨Core.isoMk ((minimalRealizationProperty (p := p) (q := q) P n T.hom).isoMk
      (minimalFamilyClassifyingIso P p q n hpositive T A.of))⟩⟩

end

end SHIGURE.MinimalScheme
