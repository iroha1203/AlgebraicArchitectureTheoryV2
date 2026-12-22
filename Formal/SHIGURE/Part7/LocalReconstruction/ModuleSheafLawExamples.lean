import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafModelSelection
import Formal.SHIGURE.Part2.Families.SchemeLawExamples

/-! # A Law and its comparison graphs on the integer scheme (Theorem 22.2a)

## Implementation notes

A nullary primitive on the free line over the integers is interpreted as
zero or the unit. Both have rank one. The vanishing Law singles out the
first, and the zero map from the second to the first is a comparison.
In the other direction no collection of linear graphs passes the tuple
test. Relabelling this same primitive as a quantity checks that clause
independently of the total operations.
-/

noncomputable section

namespace SHIGURE.Reconstruction.ModuleSheaf.SectionTest

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
open RealizationFamilies RealizationFamilies.SchemeLawExamples TensorRealization

/-- The base and carrier in the two interpretations of the written Law. -/
abbrev base := Spec (CommRingCat.of ℤ)

/-- The rank-one structure module. -/
abbrev carrier := unitModule base

/-- The two actual sheaf structures with their carrier certificates. -/
def constant (f : carrier ⟶ carrier) : QuasiCoherentSchemeTensorStructure base sectionSignature :=
  ⟨sectionStructure f, fun s => (sectionStructure_rank_one f s).1.quasiCoherent⟩

/-- Read the nullary primitive on every open of the integer spectrum. -/
def tables (f : carrier ⟶ carrier) : TensorTables base sectionSignature :=
  TensorTables.read (constant f)

/-- The original primitive, including its actual map of sheaves, is recovered. -/
theorem recover (f : carrier ⟶ carrier) :
    (tables f).structureData = sectionStructure f :=
  congrArg (fun E : QuasiCoherentSchemeTensorStructure base sectionSignature => E.obj)
    (TensorTables.assemble_read (constant f))

/-- Both tables have the prescribed rank, but their Law tests disagree. -/
theorem law_test :
    (∀ f : carrier ⟶ carrier, ∀ s, Rank 1 ((tables f).carrier s)) ∧
      TensorTables.Laws vanishingSectionLaws (𝟙 base) (tables 0) ∧
      ¬ TensorTables.Laws vanishingSectionLaws (𝟙 base) (tables (𝟙 _)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f s
    rw [rank_iff]
    change IsFiniteLocallyFreeOfRank ((tables f).structureData.carrier s) 1
    rw [recover]
    exact sectionStructure_rank_one f s
  · rw [TensorTables.laws_iff, recover]
    exact zeroSection_satisfiesSchemeLaws
  · rw [TensorTables.laws_iff, recover]
    exact identitySection_not_satisfiesSchemeLaws

/-- The two proposed ranks already disagree on the top affine open. -/
private theorem rank_conflict (T : Table base) (hT : Rank 1 T) : ¬ Rank 0 T := by
  intro h
  let U : base.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum ℤ))
  let p := PrimeSpectrum.comap (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom z
  have h₁ := (ModuleGraphs.Local.hasRank_iff (T.localData U.1) 1).mp (hT.2 U)
  have h₀ := (ModuleGraphs.Local.hasRank_iff (T.localData U.1) 0).mp (h.2 U)
  exact Nat.one_ne_zero ((h₁.2 p).symm.trans (h₀.2 p))

/-- The actual full-subcategory property rejects the second structure
and detects a wrong rank even with the first structure's valid Law. -/
theorem conditions_test :
    TensorTables.conditions vanishingSectionLaws (fun _ => 1) (𝟙 base) (tables 0) ∧
    ¬ TensorTables.conditions vanishingSectionLaws (fun _ => 1) (𝟙 base) (tables (𝟙 _)) ∧
    ¬ TensorTables.conditions vanishingSectionLaws (fun _ => 0) (𝟙 base) (tables 0) :=
  ⟨⟨law_test.1 0, law_test.2.1⟩, fun h => law_test.2.2 h.2,
    fun h => rank_conflict ((tables 0).carrier ()) (law_test.1 0 ()) (h.1 ())⟩

/-- The same vanishing equation, here written solely as a polynomial
Law with its universal quantification over coefficient extensions. -/
def polynomialLaws : AffineLawPresentation ℤ sectionSignature where
  tensorIndex := Empty
  tensorLaw := Empty.elim
  polynomialIndex := Unit
  inputs _ := []
  output _ := ()
  polynomialLaw _ := {
    left := PolynomialTerm.total (sig := sectionSignature) () (fun i => nomatch i.2)
    right := PolynomialTerm.zero (sig := sectionSignature) () }

open scoped TensorProduct in
/-- The nullary operation on a module family stays zero under arbitrary
coefficient extension, by the unit-formula for extension of multilinear maps. -/
private theorem extend_zero {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A : TensorStructure R sectionSignature) (h : ∀ x, A.total () x = 0)
    (w : ∀ i : TensorPosition ([] : List sectionSignature.SortType),
      (extendStructure R S A).carrier i.1) :
    (extendStructure R S A).total () w = 0 := by
  let y : ∀ j : TensorPosition ([] : List sectionSignature.SortType), A.carrier j.1 :=
    fun j => nomatch j.2
  have e : w = fun j => (1 : S) ⊗ₜ[R] y j := by
    funext j
    exact nomatch j.2
  rw [e]
  have ht := extendOperation_unit R A.carrier S (A.total ()) y
  rw [h y, TensorProduct.tmul_zero] at ht
  exact ht

/-- Vanishing of a nullary operation at the base suffices for the full
universal polynomial test and is recovered by scalar-unit evaluation. -/
private theorem polynomial_iff {R : Type} [CommRing R] (c : ℤ →+* R)
    (A : TensorStructure R sectionSignature) :
    (polynomialLaws.polynomialLaw ()).Holds c A ↔ ∀ x, A.total () x = 0 := by
  constructor
  · intro h x
    let y : ∀ j : TensorPosition ([] : List sectionSignature.SortType), A.carrier j.1 :=
      fun j => nomatch j.2
    have e := PolynomialLaw.eval_eq_of_holds (polynomialLaws.polynomialLaw ()) c A h y
    change A.total () _ = 0 at e
    exact (congrArg (A.total ()) (funext fun i => nomatch i.2)).trans e
  · intro h S _ _ x
    exact extend_zero (S := S) A h _

/-- Every extension of scalars preserves the zero operation. Specializing
the polynomial test of the unit section to the original affine ring
already gives a contradiction. -/
theorem polynomial_test :
    TensorTables.Laws polynomialLaws (𝟙 base) (tables 0) ∧
      ¬ TensorTables.Laws polynomialLaws (𝟙 base) (tables (𝟙 _)) := by
  constructor
  · rw [TensorTables.laws_iff, recover]
    intro U
    refine ⟨(fun i => nomatch i), ?_⟩
    intro i
    cases i
    exact (polynomial_iff _ _).mpr fun _ => rfl
  · rw [TensorTables.laws_iff, recover]
    intro h
    let U : base.affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have e := (polynomial_iff _ _).mp (h.polynomial U ()) (fun i => nomatch i.2)
    change pureTensorSections (sectionStructure (𝟙 _)).carrier U.1 [] _ = 0 at e
    rw [pureTensorSections_nil] at e
    have a := congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom x) e
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa only [map_one, map_zero] using a)

/-- The vanishing section supplies a concrete model and the round trip
retains its original graphs on all opens. -/
theorem model_test :
    let P := vanishingSectionLaws
    let n : sectionSignature.SortType → ℕ := fun _ => 1
    let A : TensorTables.Models P n (𝟙 base) := ⟨tables 0, conditions_test.1⟩
    TensorTables.readModel P n (𝟙 base)
      ((TensorTables.modelAssembly P n (𝟙 base)).obj A) = A := by
  intro P n A
  exact TensorTables.read_modelAssembly P n (𝟙 base) A

/-- Read a sheaf comparison at two prescribed endpoints, keeping the
carrier and operation families abstract. -/
private def readArrow {σ : Signature} (A B : QuasiCoherentSchemeTensorStructure base σ)
    (f : A.obj ⟶ B.obj) : TensorTables.read A ⟶ TensorTables.read B :=
  (TensorTables.reading base σ).map (ObjectProperty.homMk f)

/-- Every comparison between the two readings gives a comparison of
the original structures at their original endpoints. -/
private theorem nonempty_hom_of_read_hom {σ : Signature}
    (A B : QuasiCoherentSchemeTensorStructure base σ)
    (m : TensorTables.read A ⟶ TensorTables.read B) : Nonempty (A.obj ⟶ B.obj) := by
  have h : Nonempty ((TensorTables.read A).assemble.obj ⟶ (TensorTables.read B).assemble.obj) :=
    ⟨((TensorTables.assembly base σ).map m).hom⟩
  rw [TensorTables.assemble_read, TensorTables.assemble_read] at h
  exact h

/-- Zero on the underlying line preserves the two primitive values in
the direction from the unit section to the zero section. -/
def collapse : tables (𝟙 _) ⟶ tables 0 :=
  readArrow (constant (𝟙 _)) (constant 0)
    (show sectionStructure (𝟙 _) ⟶ sectionStructure 0 from
      { onSort := fun _ => 0
        preservesTotal := fun _ => rfl
        preservesQuantity := fun q => nomatch q })

/-- The empty input tensor would force the unit section to vanish.
This contradicts evaluation over the integer ring. -/
private theorem impossible (g : sectionStructure 0 ⟶ sectionStructure (𝟙 _)) : False := by
  have h := g.preservesTotal ()
  change (0 : carrier ⟶ carrier) ≫ g.onSort () = (𝟙 carrier) ≫ 𝟙 carrier at h
  rw [zero_comp, Category.id_comp] at h
  apply identitySection_not_satisfiesSchemeLaws
  exact h ▸ zeroSection_satisfiesSchemeLaws

/-- The reverse map cannot exist on the underlying tables. -/
theorem no_reverse : IsEmpty (tables 0 ⟶ tables (𝟙 _)) :=
  ⟨fun m => (nonempty_hom_of_read_hom (constant 0) (constant (𝟙 _)) m).elim impossible⟩

/-- For this signature there is just one tuple test for the comparison. -/
private theorem excludes {A B : TensorTables base sectionSignature} (h : IsEmpty (A ⟶ B))
    (m : ∀ s, A.carrier s ⟶ B.carrier s) :
    ¬ Intertwines (C := A.carrier) (D := B.carrier) m (A.total ()) (B.total ()) :=
  fun hm => h.false ⟨m, fun i => by cases i; exact hm, fun q => nomatch q⟩

/-- Directly testing the tuple equations accepts the noninvertible
comparison and excludes even an arbitrary candidate in the other direction. -/
theorem total_test :
    Intertwines (C := (tables (𝟙 _)).carrier) (D := (tables 0).carrier)
      collapse.onSort ((tables (𝟙 _)).total ()) ((tables 0).total ()) ∧
    ∀ m : ∀ s, (tables 0).carrier s ⟶ (tables (𝟙 _)).carrier s,
      ¬ Intertwines (C := (tables 0).carrier) (D := (tables (𝟙 _)).carrier)
        m ((tables 0).total ()) ((tables (𝟙 _)).total ()) :=
  ⟨collapse.total (), excludes no_reverse⟩

/-- Keep only the designated nullary quantity in the signature. -/
def measuredSignature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity _ := ⟨[], ()⟩

/-- The same compatible graph family now serves as a quantity. -/
def measured (A : TensorTables base sectionSignature) : TensorTables base measuredSignature where
  carrier := A.carrier
  coherent := A.coherent
  total t := nomatch t
  quantity _ := A.total ()

/-- Relabelling carries the same graphs on every sort. -/
private def measuredMap {A B : TensorTables base sectionSignature} (m : A ⟶ B) :
    measured A ⟶ measured B :=
  ⟨m.onSort, (fun t => nomatch t), fun _ => m.total ()⟩

/-- Preservation of the designated quantity would give precisely the
missing comparison of the designated nullary operation. -/
private theorem excludes_measured {A B : TensorTables base sectionSignature}
    (h : IsEmpty (A ⟶ B)) : IsEmpty (measured A ⟶ measured B) :=
  ⟨fun m => excludes h m.onSort (m.quantity ())⟩

/-- The quantity tests alone accept the collapse map. In the reverse
direction they exclude every candidate even though there are no total symbols. -/
theorem quantity_test :
    Nonempty (measured (tables (𝟙 _)) ⟶ measured (tables 0)) ∧
    IsEmpty (measured (tables 0) ⟶ measured (tables (𝟙 _))) :=
  ⟨⟨measuredMap collapse⟩, excludes_measured no_reverse⟩

open LawForgettingExamples

/-- Reading, deleting the vanishing Law on local tables and assembling
gives the original rank-one restriction on every object and arrow. -/
theorem delete_law :
    TensorTables.modelReading vanishingSectionLaws (fun _ => 1) (𝟙 base) ⋙
        TensorTables.modelSelect forgetLaw (fun _ => 1) (𝟙 base) ⋙
          TensorTables.modelAssembly noLaws ((fun _ => 1) ∘ identityNames.onSort) (𝟙 base) =
      lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 base) := by
  rw [← Functor.assoc, (TensorTables.modelSelect_squares forgetLaw (fun _ => 1) (𝟙 base)).1,
    Functor.assoc, TensorTables.modelReading_assembly, Functor.comp_id]

/-- The deletion test retains a specific zero map and a nonempty source Law
family. The opposite selection fails even at the level of written text. -/
theorem deletion_test :
    let D := TensorTables.modelReading vanishingSectionLaws (fun _ => 1) (𝟙 base) ⋙
      TensorTables.modelSelect forgetLaw (fun _ => 1) (𝟙 base) ⋙
        TensorTables.modelAssembly noLaws ((fun _ => 1) ∘ identityNames.onSort) (𝟙 base)
    (D.map sourceZeroMap).hom.onSort () = 0 ∧
      Nonempty vanishingSectionLaws.tensorIndex ∧
      ¬ Nonempty (LawPresentationRestriction identityNames vanishingSectionLaws noLaws) := by
  intro D
  have h : D = lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 base) := delete_law
  rw [h]
  exact ⟨restriction_map, source_law_nonempty, cannot_restore_law⟩

end SHIGURE.Reconstruction.ModuleSheaf.SectionTest
