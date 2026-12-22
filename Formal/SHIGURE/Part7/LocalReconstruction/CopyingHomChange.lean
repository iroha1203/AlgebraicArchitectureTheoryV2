import Formal.SHIGURE.Part7.LocalReconstruction.CopyingHom

/-! # Coefficient changes on every copying map (Theorem 22.2a)

## Implementation notes

We restrict the actual sheaf morphism to the new test category, then read its
graph. Evaluation at each prime shows that this sends an idempotent to its
image under the ring homomorphism. Identity and composition hold on the
whole table, including zero coefficients that disappear from the support.
The last test uses all maps from a singleton to a two-state carrier. This
detects both empty spectra and disconnected nonempty spectra.
-/

namespace SHIGURE.Reconstruction.CopyingRows

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

universe u

noncomputable section

variable {R S D : Type u} [CommRing R] [CommRing S] [CommRing D] {X Y Z : Type u}

/-- Restrict the section graph along the structural map of the test schemes. -/
def pull (g : R →+* S) (d : SheafGraph (Split R X) (Split R Y)) :
    SheafGraph (Split S X) (Split S Y) :=
  SheafGraph.read ((Scheme.zariskiTopology.overMapPullback (Type u)
    (Spec.map (CommRingCat.ofHom g))).map (SheafGraph.assemble d))

/-- The new output is the old output on the same test with composite structural map. -/
theorem pull_value (g : R →+* S) (d : SheafGraph (Split R X) (Split R Y))
    (T : Over (Spec (CommRingCat.of S))) (a : LocallyConstant T.left X) :
    SheafGraph.value (pull g d) (op T) a =
      SheafGraph.value d (op ((Over.map (Spec.map (CommRingCat.ofHom g))).obj T)) a := by
  rw [pull, SheafGraph.value_read]
  rfl

/-- Theorem 22.2a. On the rows of (22.3), restriction is entrywise change of coefficients. -/
theorem rows_pull (g : R →+* S) (d : SheafGraph (Split R X) (Split R Y)) :
    rows S X Y (pull g d) = mapRows g (rows R X Y d) := by
  apply Subtype.ext
  funext x
  apply Finsupp.ext
  intro y
  apply idempotent_eq_of_basicOpen_iff ((rows S X Y (pull g d)).property x |>.1 y)
    ((mapRows g (rows R X Y d)).property x |>.1 y)
  intro p
  let T := Over.mk (𝟙 (Spec (CommRingCat.of S)))
  let U := (Over.map (Spec.map (CommRingCat.ofHom g))).obj T
  let a := LocallyConstant.const T.left x
  have h := output_iff (pull g d) T a p y
  rw [pull_value] at h
  exact h.symm.trans (output_iff d U a p y)

/-- Entrywise formula without any hypothesis that the support stays the same. -/
theorem rows_pull_apply (g : R →+* S) (d : SheafGraph (Split R X) (Split R Y))
    (x : X) (y : Y) :
    (rows S X Y (pull g d)).val x y = g ((rows R X Y d).val x y) := by
  rw [rows_pull]
  rfl

/-- The inverse row construction commutes with the same coefficient change. -/
theorem pull_of_rows (g : R →+* S) (d : CopyRows R X Y) :
    pull g ((rows R X Y).symm d) = (rows S X Y).symm (mapRows g d) := by
  apply (rows S X Y).injective
  rw [rows_pull, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The unit comparison is identity on all graph entries. -/
theorem pull_id (d : SheafGraph (Split R X) (Split R Y)) :
    pull (RingHom.id R) d = d := by
  apply (rows R X Y).injective
  rw [rows_pull]
  exact Subtype.ext (funext fun _ => Finsupp.ext fun _ => rfl)

/-- The compositor agrees with the restriction to the composite coefficient map. -/
theorem pull_comp (g : R →+* S) (h : S →+* D) (d : SheafGraph (Split R X) (Split R Y)) :
    pull h (pull g d) = pull (h.comp g) d := by
  apply (rows D X Y).injective
  rw [rows_pull, rows_pull, rows_pull]
  exact Subtype.ext (funext fun _ => Finsupp.ext fun _ => rfl)

/-- Composition of arbitrary graphs is preserved, including the off-diagonal entries. -/
theorem pull_graph_comp (g : R →+* S) (d : SheafGraph (Split R X) (Split R Y))
    (e : SheafGraph (Split R Y) (Split R Z)) :
    pull g (SheafGraph.comp d e) = SheafGraph.comp (pull g d) (pull g e) := by
  apply SheafGraph.ext
  intro U a
  rw [SheafGraph.value_comp, pull_value, pull_value, pull_value, SheafGraph.value_comp]

/-- The base output of a graph on one source state can be any locally constant label. -/
def select (l : LocallyConstant (Spec (CommRingCat.of R)) Y) :
    SheafGraph (Split R PUnit.{u + 1}) (Split R Y) :=
  (rows R _ _).symm ⟨fun _ => labelCoefficients l, fun _ => isCopyRow_labelCoefficients l⟩

/-- The inverse of (22.3) chooses the specified output on each clopen piece. -/
theorem select_value (l : LocallyConstant (Spec (CommRingCat.of R)) Y) (p : PrimeSpectrum R) :
    atPoint (S := Spec (CommRingCat.of R)) p
      (SheafGraph.value (select l) (op (Over.mk (𝟙 (Spec (CommRingCat.of R)))))
        (LocallyConstant.const _ PUnit.unit)) =
      l p := by
  apply (output_iff (select l) (Over.mk (𝟙 (Spec (CommRingCat.of R))))
    (LocallyConstant.const _ PUnit.unit) p (l p)).mpr
  rw [select, Equiv.apply_symm_apply]
  exact (mem_basicOpen_labelIdempotent l (l p) p).mpr rfl

/-- Testing just one input and two outputs already forces all locally constant
Boolean labels on the spectrum to be constant. -/
theorem preconnected_of_functions
    (h : Function.Surjective (fun f : PUnit.{u + 1} → ULift.{u} Bool =>
      SheafGraph.read (constantCarrierMap (Spec (CommRingCat.of R)) f))) :
    PreconnectedSpace (PrimeSpectrum R) := by
  apply preconnectedSpace_of_forall_constant
  intro f hf p q
  let l : LocallyConstant (Spec (CommRingCat.of R)) (ULift.{u} Bool) :=
    ⟨ULift.up ∘ f, ((IsLocallyConstant.iff_continuous f).mpr hf).comp ULift.up⟩
  obtain ⟨g, hg⟩ := h (select l)
  have hc (t : PrimeSpectrum R) : g PUnit.unit = l t := by
    have hv := select_value l t
    rw [← hg, SheafGraph.value_read] at hv
    exact hv
  exact congrArg ULift.down ((hc p).symm.trans (hc q))

/-- Empty spectra cannot even distinguish the two native outputs. -/
theorem nontrivial_of_functions
    (h : Function.Injective (fun f : PUnit.{u + 1} → ULift.{u} Bool =>
      SheafGraph.read (constantCarrierMap (Spec (CommRingCat.of R)) f))) :
    Nontrivial R := by
  by_contra hn
  letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hn
  letI := zeroRingRows (R := R) PUnit.{u + 1} (ULift.{u} Bool)
  have he : (fun _ : PUnit.{u + 1} => ULift.up.{u} false) = fun _ => ULift.up.{u} true :=
    h ((rows R _ _).injective (Subsingleton.elim _ _))
  exact Bool.false_ne_true (congrArg ULift.down (congrFun he PUnit.unit))

/-- Theorem 22.2a. Precisely the nonzero connected rings allow ordinary
state functions to recover every Hom, for all pairs of state sets. -/
theorem all_functions_iff (R : Type u) [CommRing R] :
    (∀ X Y : Type u, Function.Bijective (fun f : X → Y =>
      SheafGraph.read (constantCarrierMap (Spec (CommRingCat.of R)) f))) ↔
      Nontrivial R ∧ PreconnectedSpace (PrimeSpectrum R) := by
  constructor
  · intro h
    exact ⟨nontrivial_of_functions (h _ _).1, preconnected_of_functions (h _ _).2⟩
  · rintro ⟨h, hc⟩ X Y
    exact (functions R X Y).bijective

end

end SHIGURE.Reconstruction.CopyingRows
