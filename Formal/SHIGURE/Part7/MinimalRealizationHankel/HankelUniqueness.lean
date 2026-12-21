import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelFactors
import Formal.SHIGURE.Part2.MinimalScheme.GeometryCore
import Formal.SHIGURE.Part2.MinimalScheme.Examples

/-!
# Unique recovery of a minimal realization from bounded public words

Theorem 23.9 for the actual module sheaves and the written linear Laws
of Setting 23.7. The ambient category and the category of minimal
realizations, including their pullbacks, are those of Part 2.

## Implementation notes

We work with the epimorphism and monomorphism in the category of
module sheaves. This keeps the proof valid on nonreduced test schemes
and on vector bundles without a global basis. Global sections alone
need not preserve epimorphisms.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u v

variable {S : Type u} {Op : S → S → Type u} {X Y : Scheme.{u}}
variable {p q : S → ℕ} {A B : LinearSystem X Op p q}

/-- The forward implication of Theorem 23.9 holds for every morphism and every word. -/
theorem LinearSystem.Hom.publicWord_eq (f : LinearSystem.Hom A B)
    {s t : S} (w : Word Op s t) : publicWord A w = publicWord B w := by
  change A.input s ≫ evaluate A w ≫ A.observe t = B.input s ≫ evaluate B w ≫ B.observe t
  rw [← f.input_comm s, Category.assoc, ← f.evaluate_comm_assoc, f.observe_comm]

/-- A morphism preserves all the public data used in Theorem 23.10. -/
theorem LinearSystem.Hom.publicTable_eq (f : LinearSystem.Hom A B) (d : ℕ) :
    publicTable A d = publicTable B d := by
  apply HankelTable.ext
  intro s t w _
  exact f.publicWord_eq w

namespace RankOneHankel

open Examples

/-- A single epimorphic summand suffices, irrespective of the other words. -/
private theorem epi_of_empty_word {X : Scheme.{0}} {J : Type} {M : X.Modules}
    {F : J → X.Modules} {a : ∀ j, F j ⟶ M} (j : J) (h : Epi (a j)) :
    Epi (Sigma.desc a) := by
  letI := h
  exact epi_of_epi_fac (Sigma.ι_desc a j)

/-- In this family the empty word already supplies both all-word surjections of Setting 23.7. -/
theorem isMinimal (X : Scheme.{0}) (z : freeModule X 1 ⟶ freeModule X 1) :
    IsMinimal (system X z) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · unfold allWordReachMap
    apply epi_of_empty_word (⟨s, Word.nil s⟩ : InputWord Loop s)
    simp only [evaluate_nil, system, Category.id_comp]
    infer_instance
  · unfold allWordDualObservationMap
    apply epi_of_empty_word (⟨s, Word.nil s⟩ : OutputWord Loop s)
    simp only [evaluate_nil, system, Category.id_comp, dualMap_id]
    infer_instance

/-- A written Law, idempotence of the loop, common to the two rank-one examples. -/
def projector : LinearLawPresentation ℤ Loop where
  Index := Unit
  law _ :=
    let e : LinearExpression ℤ Loop (.state ()) (.state ()) := .operation ()
    ⟨.state (), .state (), .comp e e, e⟩

/-- Both test objects live in the Part 2 category with the same prescribed ranks and Law. -/
abbrev Family :=
  MinimalRealization projector (fun _ => 1) (fun _ => 1) (fun _ => 1) (𝟙 integerScheme)

/-- An actual idempotent on the integer line determines a minimal test object. -/
def realization (z : freeModule integerScheme 1 ⟶ freeModule integerScheme 1) (h : z ≫ z = z) :
    Family :=
  ⟨system integerScheme z, fun _ => freeModule_hasRank integerScheme 1,
    (satisfiesLinearLaws_iff_sheaf projector (𝟙 integerScheme) _).mpr (fun _ => h),
    isMinimal integerScheme z⟩

/-- The loop fixing the integer line. -/
def fixed : Family := realization (𝟙 _) (Category.id_comp _)

/-- The loop killing the integer line. -/
def killed : Family := realization 0 (by rw [zero_comp])

/-- Negating the state coordinate transports the written Law and both surjections. -/
def signed : Family := by
  let e := fun s => -(Iso.refl (fixed.obj.carrier s))
  let φ := LinearSystem.transportCarriersIso fixed.obj e
  exact ⟨LinearSystem.transportCarriers fixed.obj e, fixed.property.1,
    LinearSystem.satisfiesLinearLaws_of_iso _ _ φ.symm fixed.property.2.1,
    LinearSystem.isMinimal_of_iso φ.symm fixed.property.2.2⟩

/-- Positive test for Theorem 23.9. The input changes as a sheaf map, while the written
Law, the isomorphism and the table of Theorem 23.10 are retained. -/
theorem signed_publicTable :
    signed.obj.input () ≠ fixed.obj.input () ∧ Nonempty (signed ≅ fixed) ∧
      publicTable signed.obj 0 = publicTable fixed.obj 0 := by
  let φ : signed ≅ fixed := ObjectProperty.isoMk _
    (LinearSystem.transportCarriersIso fixed.obj (fun s => -(Iso.refl (fixed.obj.carrier s))))
  refine ⟨?_, ⟨φ⟩, signed_table integerScheme 0⟩
  change (𝟙 (freeModule integerScheme 1)) ≫ (-(𝟙 _)) ≠ 𝟙 _
  rw [Category.id_comp]
  intro h
  have hz : integerTwice = 0 := by
    change (𝟙 (freeModule integerScheme 1)) + (𝟙 _) = 0
    exact (congrArg (fun a => a + 𝟙 _) h.symm).trans (neg_add_cancel _)
  letI := integerTwice_mono
  apply integer_identity_ne_zero
  apply (cancel_mono integerTwice).1
  rw [hz, comp_zero, comp_zero]

/-- Negative test for Theorem 23.9 and the rank-one case of Example 23.11.
The empty word agrees, while the one-letter entry separates the two minimal objects. -/
theorem killed_publicTable :
    publicWord fixed.obj (.nil ()) = publicWord killed.obj (.nil ()) ∧
      publicTable fixed.obj 0 ≠ publicTable killed.obj 0 ∧ ¬ Nonempty (fixed ≅ killed) := by
  let w : Word Loop () () := .snoc (.nil ()) ()
  have hne : publicTable fixed.obj 0 ≠ publicTable killed.obj 0 := by
    intro h
    have e := congrArg (fun a : HankelTable integerScheme Loop (fun _ => 1) (fun _ => 1) 0 =>
      a.entry w (le_refl 1)) h
    change 𝟙 (freeModule integerScheme 1) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ (𝟙 _ ≫ 0) ≫ 𝟙 _ at e
    simp only [Category.id_comp, Category.comp_id] at e
    exact integer_identity_ne_zero e
  exact ⟨rfl, hne, fun ⟨φ⟩ => hne (φ.hom.hom.publicTable_eq 0)⟩

end RankOneHankel

/-- Pull back the proposed entries using the fixed free-coordinate
identifications of Setting 23.7. This requires no realization of the table. -/
def HankelTable.pullback {d : ℕ} (a : HankelTable X Op p q d) (f : Y ⟶ X) :
    HankelTable Y Op p q d where
  entry {s t} w hw :=
    (freeModulePullbackIso f (p s)).inv ≫ (Scheme.Modules.pullback f).map (a.entry w hw) ≫
      (freeModulePullbackIso f (q t)).hom

/-- Public maps are compatible with every change of the test scheme. -/
theorem publicWord_pullback (f : Y ⟶ X) (A : LinearSystem X Op p q)
    {s t : S} (w : Word Op s t) :
    publicWord (pullbackSystem f A) w =
      (freeModulePullbackIso f (p s)).inv ≫ (Scheme.Modules.pullback f).map (publicWord A w) ≫
        (freeModulePullbackIso f (q t)).hom := by
  let F := Scheme.Modules.pullback f
  change (pullbackSystem f A).input s ≫ evaluate (pullbackSystem f A) w ≫
      (pullbackSystem f A).observe t =
    _ ≫ F.map (A.input s ≫ evaluate A w ≫ A.observe t) ≫ _
  rw [evaluate_pullbackSystem, F.map_comp, F.map_comp, Category.assoc (F.map (A.input s)),
    Category.assoc (F.map (evaluate A w))]
  exact Category.assoc _ _ _

/-- Pulling back every specified table entry is the table of the pulled-back system. -/
theorem publicTable_pullback (f : Y ⟶ X) (A : LinearSystem X Op p q) (d : ℕ) :
    publicTable (pullbackSystem f A) d = (publicTable A d).pullback f := by
  apply HankelTable.ext
  intro s t w _
  exact publicWord_pullback f A w

/-- The unshifted and shifted Hankel maps together contain exactly the
bounded public table, including the longest admissible words. -/
theorem publicTable_eq_iff_hankel {d : ℕ} :
    publicTable A d = publicTable B d ↔
      (∀ s, hankelMap A s d = hankelMap B s d) ∧
        (∀ {s t} (e : Op s t), shiftedHankelMap A e d = shiftedHankelMap B e d) := by
  constructor
  · intro h
    constructor
    · intro s
      rw [← publicTable_hankelMap, ← publicTable_hankelMap, h]
    · intro s t e
      rw [← publicTable_shiftedHankelMap, ← publicTable_shiftedHankelMap, h]
  · rintro ⟨hf, hg⟩
    apply HankelTable.ext_of_hankel
    · intro s
      rw [publicTable_hankelMap, publicTable_hankelMap, hf]
    · intro s t e
      rw [publicTable_shiftedHankelMap, publicTable_shiftedHankelMap, hg]

variable {n : S → ℕ} [Fintype S]

/-- The word length in the table convention is exactly the length used in
Theorems 23.9 and 23.10 whenever the total rank is positive. -/
theorem publicTable_length (hpos : 0 < ∑ s, n s) :
    2 * wordBound n + 1 = 2 * (∑ s, n s) - 1 := by
  change 2 * ((∑ s, n s) - 1) + 1 = _
  omega

/-- Equality of tables is precisely equality on the specified public words. -/
theorem publicTable_eq_iff_bounded (hpos : 0 < ∑ s, n s) :
    publicTable A (wordBound n) = publicTable B (wordBound n) ↔
      ∀ {s t} (w : Word Op s t), w.length ≤ 2 * (∑ s, n s) - 1 →
        publicWord A w = publicWord B w := by
  rw [← publicTable_length hpos]
  constructor
  · intro h s t w hw
    exact congrArg (fun a : HankelTable X Op p q (wordBound n) => a.entry w hw) h
  · intro h
    apply HankelTable.ext
    exact fun w hw => h w hw

variable [∀ s t, Finite (Op s t)]

/-- The monomorphism used for the Hankel comparison follows from the local
splitting in Lemma 23.8, with the original dual-surjectivity hypothesis. -/
theorem IsMinimal.observation_mono (hr : HasRanks A n) (hpos : 0 < ∑ s, n s)
    (hm : IsMinimal A) (s : S) : Mono (boundedObservationMap A s (wordBound n)) :=
  mono_of_open_retractions (IsMinimal.observation_locallySplit hr hpos hm s)

/-- The inverse direction of Theorem 23.9 at the level of systems, before
transporting the written Laws. This form also applies to the image system
constructed from a table in Theorem 23.10. -/
def systemIsoOfTable (hr : HasRanks A n) (hr' : HasRanks B n)
    (hm : IsMinimal A) (hm' : IsMinimal B) (hpos : 0 < ∑ s, n s)
    (h : publicTable A (wordBound n) = publicTable B (wordBound n)) : A ≅ B := by
  letI (s : S) : Epi (boundedWordReachMap A s (wordBound n)) :=
    ((isMinimal_iff_bounded A n hr hpos).mp hm).1 s
  letI (s : S) : Epi (boundedWordReachMap B s (wordBound n)) :=
    ((isMinimal_iff_bounded B n hr' hpos).mp hm').1 s
  letI (s : S) : Mono (boundedObservationMap A s (wordBound n)) :=
    IsMinimal.observation_mono hr hpos hm s
  letI (s : S) : Mono (boundedObservationMap B s (wordBound n)) :=
    IsMinimal.observation_mono hr' hpos hm' s
  choose e hin hout using fun s => carrier_iso_of_publicTable h s
  exact LinearSystem.isoMk e (fun s => input_comm_of_reach (hin s))
    (fun {s t} a => operation_comm_of_publicTable h a (hin s) (hout t))
    (fun s => observe_comm_of_observation (hout s))

/-- The same comparison on the intersection of the two minimality opens of
Lemma 23.8, for an arbitrary test map into that intersection. -/
theorem iso_iff_bounded_on_minimalLocus (hr : HasRanks A n) (hr' : HasRanks B n)
    (hpos : 0 < ∑ s, n s) (f : Y ⟶ X)
    (hf : ∀ y : Y, f y ∈ minimalLocus A n hr hpos ⊓ minimalLocus B n hr' hpos) :
    Nonempty (pullbackSystem f A ≅ pullbackSystem f B) ↔
      ∀ {s t} (w : Word Op s t), w.length ≤ 2 * (∑ s, n s) - 1 →
        publicWord (pullbackSystem f A) w = publicWord (pullbackSystem f B) w := by
  rw [← publicTable_eq_iff_bounded hpos]
  have ha := (isMinimal_pullback_iff A n hr hpos f).mpr (fun y => (hf y).1)
  have hb := (isMinimal_pullback_iff B n hr' hpos f).mpr (fun y => (hf y).2)
  exact ⟨fun ⟨e⟩ => e.hom.publicTable_eq _,
    fun h => ⟨systemIsoOfTable (hr.pullback f) (hr'.pullback f) ha hb hpos h⟩⟩

variable {k : Type u} [CommRing k] {P : LinearLawPresentation k Op}
variable {b : X ⟶ Spec (CommRingCat.of k)}
variable (C D : MinimalRealization P p q n b)

/-- The canonical isomorphism of the two objects of the full category of
minimal realizations of the given Law presentation. -/
def minimalIsoOfTable (hpos : 0 < ∑ s, n s)
    (h : publicTable C.obj (wordBound n) = publicTable D.obj (wordBound n)) : C ≅ D :=
  ObjectProperty.isoMk _ (systemIsoOfTable C.property.1 D.property.1 C.property.2.2
    D.property.2.2 hpos h)

/-- Theorem 23.9, the exact public-word criterion for isomorphism. -/
theorem minimal_iso_iff_bounded (hpos : 0 < ∑ s, n s) :
    Nonempty (C ≅ D) ↔ ∀ {s t} (w : Word Op s t), w.length ≤ 2 * (∑ s, n s) - 1 →
      publicWord C.obj w = publicWord D.obj w := by
  rw [← publicTable_eq_iff_bounded hpos]
  exact ⟨fun ⟨e⟩ => e.hom.hom.publicTable_eq _, fun h => ⟨minimalIsoOfTable C D hpos h⟩⟩

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Uniqueness in Theorem 23.9 comes from actual all-word reachability. -/
theorem minimal_iso_unique (e e' : C ≅ D) : e = e' :=
  Iso.ext (Subsingleton.elim _ _)

omit [Fintype S] [∀ s t, Finite (Op s t)] in
/-- Every test-scheme change preserves equality of the given public tables. -/
theorem minimal_table_pullback {d : ℕ} (f : Y ⟶ X)
    (h : publicTable C.obj d = publicTable D.obj d) :
    publicTable ((minimalRealizationPullback P p q n f).obj C).obj d =
      publicTable ((minimalRealizationPullback P p q n f).obj D).obj d := by
  change publicTable (pullbackSystem f C.obj) d = publicTable (pullbackSystem f D.obj) d
  rw [publicTable_pullback, publicTable_pullback, h]

/-- Pulling back the unique comparison is the comparison made after arbitrary
change of coefficients. -/
theorem minimalIsoOfTable_pullback (hpos : 0 < ∑ s, n s) (f : Y ⟶ X)
    (h : publicTable C.obj (wordBound n) = publicTable D.obj (wordBound n)) :
    (minimalRealizationPullback P p q n f).mapIso (minimalIsoOfTable C D hpos h) =
      minimalIsoOfTable _ _ hpos (minimal_table_pullback C D f h) :=
  minimal_iso_unique _ _ _ _

/-- Gluing in Theorem 23.9. Local isomorphisms automatically agree on
overlaps. Their common bounded public values give a unique global comparison
whose restriction to every member of the cover is the given isomorphism. -/
theorem minimal_iso_glue (hpos : 0 < ∑ s, n s) {ι : Type v}
    (U : ι → X.Opens) (cover : (⨆ i, U i) = ⊤)
    (e : ∀ i, (minimalRealizationPullback P p q n (U i).ι).obj C ≅
      (minimalRealizationPullback P p q n (U i).ι).obj D) :
    ∃! φ : C ≅ D, ∀ i, (minimalRealizationPullback P p q n (U i).ι).mapIso φ = e i := by
  have he : publicTable C.obj (wordBound n) = publicTable D.obj (wordBound n) := by
    apply HankelTable.ext
    intro s t w _
    change publicWord C.obj w = publicWord D.obj w
    apply moduleHom_eq_of_open_pullbacks
    intro x
    obtain ⟨i, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge (Set.mem_univ x))
    let f := (U i).ι
    refine ⟨_, f, ⟨x, hx⟩, inferInstance, rfl, ?_⟩
    have h : publicWord (pullbackSystem f C.obj) w =
        publicWord (pullbackSystem f D.obj) w := (e i).hom.hom.publicWord_eq w
    rw [publicWord_pullback, publicWord_pullback] at h
    apply (cancel_mono (freeModulePullbackIso f (q t)).hom).1
    exact (cancel_epi (freeModulePullbackIso f (p s)).inv).1 h
  exact ⟨minimalIsoOfTable C D hpos he, fun _ => minimal_iso_unique _ _ _ _,
    fun _ _ => minimal_iso_unique _ _ _ _⟩

end

end SHIGURE.MinimalScheme
