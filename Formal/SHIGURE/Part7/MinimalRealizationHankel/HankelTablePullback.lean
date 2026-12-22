import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelImagePullback
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelUniqueness

/-!
# Change of coefficients for a proposed Hankel table

The two Hankel maps are natural under arbitrary scheme pullback, even
before the table has passed any of the tests. Under Condition 1 of
Theorem 23.10, kernels and images of the unshifted maps are the
corresponding objects of the table after the change of coefficients.

## Implementation notes

The input comparison uses the short-word coproduct from Part 2.
For outputs the additive pullback functor preserves the finite product.
The two comparisons retain each named coordinate and therefore compare
the entries of both Hankel maps directly.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal SHIGURE.SchemeDescent

noncomputable section

universe u

variable {X Y : Scheme.{u}} {S : Type u} {Op : S → S → Type u}
variable [Fintype S] [∀ s t, Finite (Op s t)] {p q n : S → ℕ} {d : ℕ}

/-- The output comparison preserves the original short-word factors. -/
def boundedOutputModulePullbackIso (g : Y ⟶ X) (Op : S → S → Type u)
    [∀ s t, Finite (Op s t)] (q : S → ℕ) (s : S) (d : ℕ) :
    (Scheme.Modules.pullback g).obj (boundedOutputModule X Op q s d) ≅
      boundedOutputModule Y Op q s d := by
  let F := Scheme.Modules.pullback g
  let D := fun v : ShortOutputWord Op s d => freeModule X (q v.1.1)
  exact asIso (piComparison F D) ≪≫
    Pi.mapIso (fun v : ShortOutputWord Op s d => freeModulePullbackIso g (q v.1.1))

/-- Each output coordinate of the canonical comparison is its original
projection transported into the new free port. -/
@[reassoc] theorem boundedOutputModulePullbackIso_π (g : Y ⟶ X) (s : S)
    (v : ShortOutputWord Op s d) :
    (boundedOutputModulePullbackIso g Op q s d).hom ≫ wordRow Y q v =
      (Scheme.Modules.pullback g).map (wordRow X q v) ≫ (freeModulePullbackIso g (q v.1.1)).hom := by
  change (piComparison (Scheme.Modules.pullback g)
      (fun v : ShortOutputWord Op s d => freeModule X (q v.1.1)) ≫
      Limits.Pi.map (fun v : ShortOutputWord Op s d => (freeModulePullbackIso g (q v.1.1)).hom)) ≫
        wordRow Y q v = _
  rw [Category.assoc, Pi.map_π, piComparison_comp_π_assoc]

/-- The bounded observation map commutes with every change of the test
scheme. This is the output counterpart of the bounded reach comparison. -/
theorem boundedObservationMap_pullback (g : Y ⟶ X) (A : LinearSystem X Op p q)
    (s : S) (d : ℕ) :
    boundedObservationMap (pullbackSystem g A) s d =
      (Scheme.Modules.pullback g).map (boundedObservationMap A s d) ≫
        (boundedOutputModulePullbackIso g Op q s d).hom := by
  apply Pi.hom_ext
  intro v
  rw [boundedObservationMap_π, Category.assoc, boundedOutputModulePullbackIso_π,
    ← Functor.map_comp_assoc, boundedObservationMap_π A s d v, evaluate_pullbackSystem,
    Functor.map_comp, Category.assoc]
  rfl

namespace HankelTable

variable (a : HankelTable X Op p q d) (g : Y ⟶ X)

/-- Transport a map between the short-word modules, keeping the input
and output labels. The two sorts may be different. -/
def pullbackWordMap (g : Y ⟶ X) {s t : S}
    (z : boundedInputModule X Op p s d ⟶ boundedOutputModule X Op q t d) :
    boundedInputModule Y Op p s d ⟶ boundedOutputModule Y Op q t d :=
  (boundedInputModulePullbackIso g Op p s d).inv ≫
    (Scheme.Modules.pullback g).map z ≫ (boundedOutputModulePullbackIso g Op q t d).hom

/-- The named components of a transported map are the pullbacks of the
original components in the given free input and output ports. -/
theorem pullbackWordMap_component {s t : S}
    (z : boundedInputModule X Op p s d ⟶ boundedOutputModule X Op q t d)
    (w : ShortInputWord Op s d) (v : ShortOutputWord Op t d) :
    wordColumn Y p w ≫ pullbackWordMap g z ≫ wordRow Y q v =
      (freeModulePullbackIso g (p w.1.1)).inv ≫
        (Scheme.Modules.pullback g).map (wordColumn X p w ≫ z ≫ wordRow X q v) ≫
          (freeModulePullbackIso g (q v.1.1)).hom := by
  rw [pullbackWordMap, Category.assoc, Category.assoc, boundedOutputModulePullbackIso_π,
    boundedInputModulePullbackIso_inv_ι_assoc g Op p s d w, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc]

/-- Naturality of the unshifted map requires no minor or realization
condition on the table. -/
theorem hankelMap_pullback (s : S) :
    (a.pullback g).hankelMap s = pullbackWordMap g (a.hankelMap s) := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc, (a.pullback g).hankelMap_component,
    pullbackWordMap_component, a.hankelMap_component]
  rfl

/-- The map with a named operation inserted is natural as well. -/
theorem shiftedHankelMap_pullback {s t : S} (e : Op s t) :
    (a.pullback g).shiftedHankelMap e = pullbackWordMap g (a.shiftedHankelMap e) := by
  apply Sigma.hom_ext
  intro w
  apply Pi.hom_ext
  intro v
  rw [Category.assoc, Category.assoc, (a.pullback g).shiftedHankelMap_component,
    pullbackWordMap_component, a.shiftedHankelMap_component]
  rfl

/-- The actual kernel of the entrywise pullback table is the pullback
of the original kernel, with its inclusion into the word coproduct. -/
theorem kernel_pullback (hm : a.Minors n) (s : S) :
    let F := Scheme.Modules.pullback g
    ∃ e : F.obj (kernel (a.hankelMap s)) ≅ kernel ((a.pullback g).hankelMap s),
      e.hom ≫ kernel.ι ((a.pullback g).hankelMap s) =
        F.map (kernel.ι (a.hankelMap s)) ≫ (boundedInputModulePullbackIso g Op p s d).hom := by
  let F := Scheme.Modules.pullback g
  let i := boundedInputModulePullbackIso g Op p s d
  let o := boundedOutputModulePullbackIso g Op q s d
  letI := (a.kernels_images_pullback hm g s).1
  have sq : F.map (a.hankelMap s) ≫ o.hom = i.hom ≫ (a.pullback g).hankelMap s := by
    rw [a.hankelMap_pullback, pullbackWordMap, Iso.hom_inv_id_assoc]
  refine ⟨asIso (kernelComparison (a.hankelMap s) F) ≪≫
    kernel.mapIso _ _ i o sq, ?_⟩
  rw [Iso.trans_hom, asIso_hom, kernel.mapIso_hom, Category.assoc, kernel.lift_ι,
    ← Category.assoc, kernelComparison_comp_ι]

/-- The state sheaf of the entrywise pullback table is canonically the
pullback of the given state sheaf, with its quotient and inclusion. -/
theorem state_pullback (hm : a.Minors n) (s : S) :
    let F := Scheme.Modules.pullback g
    ∃ e : F.obj (a.state s) ≅ (a.pullback g).state s,
      (boundedInputModulePullbackIso g Op p s d).inv ≫ F.map (a.projection s) ≫ e.hom =
        (a.pullback g).projection s ∧
      e.hom ≫ (a.pullback g).inclusion s =
        F.map (a.inclusion s) ≫ (boundedOutputModulePullbackIso g Op q s d).hom := by
  let F := Scheme.Modules.pullback g
  let i := boundedInputModulePullbackIso g Op p s d
  let o := boundedOutputModulePullbackIso g Op q s d
  letI : Mono (F.map (a.inclusion s)) := HankelChart.mono_image_pullback _ _ _ (hm s) g
  have he : (i.inv ≫ F.map (a.projection s)) ≫ (F.map (a.inclusion s) ≫ o.hom) =
      (a.pullback g).projection s ≫ (a.pullback g).inclusion s := by
    rw [Category.assoc, ← F.map_comp_assoc, projection_inclusion, projection_inclusion,
      a.hankelMap_pullback]
    rfl
  obtain ⟨e, he₁, he₂⟩ := compare_image_factors _ _ _ _ he
  exact ⟨e, (Category.assoc _ _ _).symm.trans he₁, he₂⟩

/-- Condition 1 is stable under arbitrary pullback, even before the
candidate passes the shift or Law tests. The pulled-back factorization
has the same rank and dual surjectivity by Part 2. -/
theorem Minors.pullback {a : HankelTable X Op p q d} (hm : a.Minors n) (g : Y ⟶ X) :
    (a.pullback g).Minors n := by
  intro s
  let F := Scheme.Modules.pullback g
  let i := boundedInputModulePullbackIso g Op p s d
  let o := boundedOutputModulePullbackIso g Op q s d
  obtain ⟨hr, hd⟩ := a.minors_iff_image.mp hm s
  letI := hd
  have hn : IsFiniteLocallyFreeModule (boundedOutputModule X Op q s d) :=
    HankelChart.frame_finite (outputFrame X Op q s d)
  letI : Epi (dualMap (F.map (a.inclusion s))) :=
    epi_of_epi_fac (dualModulePullbackIso_naturality g (a.inclusion s) hr.1 hn).symm
  letI : Epi (dualMap o.hom) := epi_of_epi_fac
    (show dualMap o.inv ≫ dualMap o.hom = 𝟙 _ from by
      rw [← dualMap_comp, Iso.hom_inv_id, dualMap_id])
  letI : Epi (dualMap (F.map (a.inclusion s) ≫ o.hom)) := by
    rw [dualMap_comp]
    infer_instance
  have hf := HankelChart.minorCondition_of_factors (inputFrame Y Op p s d)
    (outputFrame Y Op q s d) (i.inv ≫ F.map (a.projection s))
      (F.map (a.inclusion s) ≫ o.hom) (hr.pullback (f := g))
  rw [Category.assoc, ← F.map_comp_assoc, projection_inclusion] at hf
  rw [a.hankelMap_pullback]
  exact hf

/-- On the pulled-back images the pulled-back operation has exactly
the prescribed shifted matrix. This uses only the shift test. -/
theorem pullback_operation_fac (h : a.Shifts) {s t : S} (z : Op s t) :
    let F := Scheme.Modules.pullback g
    ((boundedInputModulePullbackIso g Op p s d).inv ≫ F.map (a.projection s)) ≫
        F.map (h.operation z) ≫ F.map (a.inclusion t) ≫
          (boundedOutputModulePullbackIso g Op q t d).hom =
      (a.pullback g).shiftedHankelMap z := by
  rw [a.shiftedHankelMap_pullback, pullbackWordMap, ← h.operation_fac]
  simp only [Functor.map_comp, Category.assoc]

/-- The kernel and image test is stable for every coefficient change
once the images have the specified ranks. No Law is required. -/
theorem Shifts.pullback {a : HankelTable X Op p q d} (h : a.Shifts)
    (hm : a.Minors n) (g : Y ⟶ X) : (a.pullback g).Shifts := by
  let F := Scheme.Modules.pullback g
  refine (a.pullback g).shifts_of_factorization (E := fun s => F.obj (a.state s))
    (fun s => (boundedInputModulePullbackIso g Op p s d).inv ≫ F.map (a.projection s))
    (fun s => F.map (a.inclusion s) ≫ (boundedOutputModulePullbackIso g Op q s d).hom)
    (fun {_ _} z => F.map (h.operation z)) (fun s => by infer_instance) ?_ ?_
    (fun {_ _} z => a.pullback_operation_fac g h z)
  · intro s
    letI : Mono (F.map (a.inclusion s)) := HankelChart.mono_image_pullback _ _ _ (hm s) g
    infer_instance
  · intro s
    rw [a.hankelMap_pullback, pullbackWordMap, ← projection_inclusion]
    simp only [Functor.map_comp, Category.assoc]
    rfl

/-- For any cutoff, not only the minimality bound, the image construction
commutes with arbitrary coefficient changes as an actual system. In
particular the induced operations are identified on overlaps. -/
def reconstructPullbackIso (hm : a.Minors n) (h : a.Shifts) :
    pullbackSystem g (a.reconstruct h) ≅ (a.pullback g).reconstruct (h.pullback hm g) := by
  let F := Scheme.Modules.pullback g
  choose e hin hout using fun s => a.state_pullback g hm s
  refine LinearSystem.isoMk e ?_ ?_ ?_
  · intro s
    apply input_comm_of_reach (d := d)
    rw [boundedWordReachMap_pullback, reach_reconstruct, reach_reconstruct, Category.assoc]
    exact hin s
  · intro s t z
    change F.map (h.operation z) ≫ (e t).hom = (e s).hom ≫ (h.pullback hm g).operation z
    apply (cancel_mono ((a.pullback g).inclusion t)).1
    apply (cancel_epi ((boundedInputModulePullbackIso g Op p s d).inv ≫
      F.map (a.projection s))).1
    rw [Category.assoc _ (e t).hom, hout t, a.pullback_operation_fac g h,
      Category.assoc (e s).hom, ← Category.assoc _ (e s).hom,
      Category.assoc _ (F.map (a.projection s)), hin s, (h.pullback hm g).operation_fac]
  · intro s
    apply observe_comm_of_observation (d := d)
    rw [boundedObservationMap_pullback, observation_reconstruct, observation_reconstruct]
    exact hout s


end HankelTable

end

end SHIGURE.MinimalScheme
