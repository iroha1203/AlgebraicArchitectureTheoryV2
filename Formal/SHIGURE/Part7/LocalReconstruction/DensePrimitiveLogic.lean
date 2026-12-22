import Formal.SHIGURE.Part2.Recovery.SheafLawMaps
import Formal.SHIGURE.Part7.LocalReconstruction.DensePrimitiveExtension
import Formal.SHIGURE.Part7.LocalReconstruction.SheafStructures

/-! # Positive logic on a dense test site (Theorem 22.2a)

## Implementation notes

Covering sieves on a test are detected by the arrows between tests. Thus
the local disjunction and local witness clauses in Definition 4.1 have
their original meaning under restriction. The reverse implication on
Laws uses locality of the conclusion subsheaf on every ambient object.
We record the full subcategory comparison separately to allow additional
conditions such as local splitting.
-/

namespace SHIGURE.Reconstruction.DenseTests

open CategoryTheory Opposite

universe u

noncomputable section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
  (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- A sieve on an image object covers exactly when the corresponding
sieve of test arrows covers. This condition also applies to coefficient
restriction functors, which need not embed a dense subsite. -/
def DetectsCovers : Prop :=
  ∀ {V : C} {S : Sieve V} {T : Sieve (G.obj V)},
    (∀ W (f : W ⟶ V), S f ↔ T (G.map f)) → (S ∈ J V ↔ T ∈ K (G.obj V))

/-- Covering on the ambient site can be checked on the subsite. -/
theorem cover_iff [G.IsDenseSubsite J K] : DetectsCovers G J K := by
  intro V S T h
  have he : S = T.functorPullback G := by ext W f; exact h W f
  rw [he]
  exact ⟨fun ht => K.superset_covering (Sieve.functorPullback_pushforward_le G T)
    ((G.functorPushforward_mem_iff J K).mpr ht), G.cover_lift J K⟩

variable {σ : Signature.{u}} {Γ : List σ.SortType}

section Continuous

variable [Functor.IsContinuous.{u} G J K]

/-- All atoms have unchanged interpretations at the specified tests. -/
theorem atom_iff (A : SheafStructure σ K) (p : Atomic σ Γ) (V : C)
    (x : (sheafTuple (obj G J K A).carrier Γ).val.obj (op V)) :
    x ∈ ((obj G J K A).interpretAtom p).carrier.obj (op V) ↔
      x ∈ (A.interpretAtom p).carrier.obj (op (G.obj V)) := by
  rw [SheafStructure.mem_interpretAtom_iff_sections, SheafStructure.mem_interpretAtom_iff_sections]
  rfl

/-- Positive formulas agree, including choices of witnesses and disjuncts
which are only available locally on a given test algebra. -/
theorem formula_iff_of_cover (d : DetectsCovers G J K)
    (A : SheafStructure σ K) (p : Formula σ Γ) (V : C)
    (x : (sheafTuple (obj G J K A).carrier Γ).val.obj (op V)) :
    x ∈ ((obj G J K A).interpretFormula p).carrier.obj (op V) ↔
      x ∈ (A.interpretFormula p).carrier.obj (op (G.obj V)) := by
  induction p generalizing V with
  | atom p => exact atom_iff G J K A p V x
  | truth => exact ⟨fun _ => SheafPredicate.mem_truth _ _, fun _ => SheafPredicate.mem_truth _ _⟩
  | falsehood =>
    simp only [SheafTables.FormulaSections.falsehood_iff]
    exact d fun _ _ => Iff.rfl
  | conj p q hp hq =>
    simp only [SheafTables.FormulaSections.conj_iff]
    exact and_congr (hp V x) (hq V x)
  | @disj Γ p q hp hq =>
    simp only [SheafTables.FormulaSections.disj_iff]
    apply d
    intro W g
    let y := (sheafTuple (obj G J K A).carrier Γ).val.map g.op x
    exact or_congr (hp W y) (hq W y)
  | ex p ih =>
    simp only [SheafTables.FormulaSections.ex_iff]
    apply d
    intro W g
    constructor
    · rintro ⟨⟨y, hy⟩, h⟩
      exact ⟨⟨y, (ih W y).mp hy⟩, h⟩
    · rintro ⟨⟨y, hy⟩, h⟩
      exact ⟨⟨y, (ih W y).mpr hy⟩, h⟩

end Continuous

variable [G.IsDenseSubsite J K]

/-- Every positive formula restricts to a dense test site. -/
theorem formula_iff (A : SheafStructure σ K) (p : Formula σ Γ) (V : C)
    (x : (sheafTuple (obj G J K A).carrier Γ).val.obj (op V)) :
    x ∈ ((obj G J K A).interpretFormula p).carrier.obj (op V) ↔
      x ∈ (A.interpretFormula p).carrier.obj (op (G.obj V)) :=
  formula_iff_of_cover G J K (cover_iff G J K) A p V x

/-- Law satisfaction is both preserved and reflected on the dense site. -/
theorem holds_iff (A : SheafStructure σ K) (l : Law σ) :
    (obj G J K A).holdsLaw l ↔ A.holdsLaw l := by
  constructor
  · intro h
    apply reflect_le G J K (P := A.interpretFormula l.input) (Q := A.interpretFormula l.conclusion)
    intro V x hx
    exact (formula_iff G J K A l.conclusion V.unop x).mp
      (h V ((formula_iff G J K A l.input V.unop x).mpr hx))
  · intro h V x hx
    exact (formula_iff G J K A l.conclusion V.unop x).mpr
      (h (G.op.obj V) ((formula_iff G J K A l.input V.unop x).mp hx))

variable (P : ObjectProperty (SheafStructure σ K)) (Q : ObjectProperty (SheafStructure σ J))
  (h : ∀ A, Q (obj G J K A) ↔ P A)

/-- Restrict the primitive diagrams in the permitted full subcategories. -/
def restricted (h : ∀ A, Q (obj G J K A) ↔ P A) : P.FullSubcategory ⥤ Q.FullSubcategory where
  obj A := ⟨obj G J K A.obj, (h A.obj).mpr A.property⟩
  map f := ObjectProperty.homMk (arrow G J K f.hom)
  map_id _ := ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)

/-- The full subcategory restriction still recovers all arrows. -/
def restrictedFullyFaithful : (restricted G J K P Q h).FullyFaithful where
  preimage f := ObjectProperty.homMk ((restrictionFullyFaithful G J K σ).preimage f.hom)
  map_preimage f := ObjectProperty.hom_ext _ ((restrictionFullyFaithful G J K σ).map_preimage f.hom)
  preimage_map f := ObjectProperty.hom_ext _ ((restrictionFullyFaithful G J K σ).preimage_map f.hom)

/-- Extension restricted to any invariant property reflected by the test site. -/
def restrictedEquivalence [G.Full] (hc : SmallCovers G K) (h : ∀ A, Q (obj G J K A) ↔ P A)
    (stable : ∀ {A B : SheafStructure σ J}, (A ≅ B) → Q A → Q B) :
    P.FullSubcategory ≌ Q.FullSubcategory := by
  let F := restricted G J K P Q h
  letI : F.Full := (restrictedFullyFaithful G J K P Q h).full
  letI : F.Faithful := (restrictedFullyFaithful G J K P Q h).faithful
  letI : F.EssSurj := by
    constructor
    intro M
    obtain ⟨A, ⟨e⟩⟩ := structure_surjective G J K hc M.obj
    exact ⟨⟨A, (h A).mp (stable e.symm M.property)⟩, ⟨ObjectProperty.isoMk Q e⟩⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

end

end SHIGURE.Reconstruction.DenseTests
