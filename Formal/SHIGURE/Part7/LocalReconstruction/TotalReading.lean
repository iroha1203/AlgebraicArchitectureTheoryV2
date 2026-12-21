import Formal.SHIGURE.Part7.LocalReconstruction.LocalTheorySemantics
import Formal.SHIGURE.Part7.LocalReconstruction.OrdinaryTotalIso

/-! # Reading the total model category (§22.2)

## Implementation notes

The base of each arrow is part of the input, even when two interpretations
have identical values on a particular target model. A local comparison
therefore lives over a specified interpretation. The strict comparison of
pullbacks reindexes its target. This gives a single total functor, retaining
all arrows and both projections of each pair. Fixing a base arrow is then
a restriction of a bijection, with no fullness condition on a chosen inverse.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Translated

open CategoryTheory Opposite SemanticChanges

/-- Section 22.2 on the original total category of Construction 2.5. -/
def totalIso : Cat.of TotalModel.{u} ≅ Cat.of Total.{u} := Rows.totalIso comparison

/-- The total reading retains the theory and reads all the model tables. -/
abbrev reading : TotalModel.{u} ⥤ Total.{u} := (totalIso.{u}).hom.toFunctor

/-- The inverse functor assembles primitive data at the recorded theory. -/
abbrev assembly : Total.{u} ⥤ TotalModel.{u} := (totalIso.{u}).inv.toFunctor

/-- Projection agrees with that of the set realization in Chapter 7. -/
theorem forget_reading :
    reading.{u} ⋙ Pseudofunctor.CoGrothendieck.forget (semantics.{u}).toPseudoFunctor' =
      Pseudofunctor.CoGrothendieck.forget setTheorySemantics :=
  Rows.projection comparison

/-- The object at the retained theory is precisely the reading of Theorem 22.2. -/
theorem reading_obj (A : TotalModel.{u}) :
    reading.obj A = ⟨A.base, LocalModel.read A.fiber⟩ := rfl

/-- Assembly on objects uses the original carriers. -/
theorem assembly_obj (a : Total.{u}) :
    assembly.obj a = ⟨a.base, a.fiber.assemble⟩ := rfl

variable {A B : TotalModel.{u}}

/-- Evaluation of a total model arrow acts by the graph of its state map
and the equality transport of the interpretation square. -/
theorem reading_map (f : A ⟶ B) :
    (reading.map f).fiber = LocalModel.readHom f.fiber ≫
      eqToHom (Functor.congr_obj (reading_square f.base) B.fiber) :=
  StrictSetRowTransport.state comparison.hom f

/-- Every state comparison, with every permissible base arrow, occurs once. -/
def homEquiv (A B : TotalModel.{u}) :
    (A ⟶ B) ≃ (reading.obj A ⟶ reading.obj B) :=
  (Cat.equivOfIso totalIso).fullyFaithfulFunctor.homEquiv

/-- Reading a comparison keeps the supplied interpretation literally. -/
theorem homEquiv_base (f : A ⟶ B) : (homEquiv A B f).base = f.base := rfl

/-- The bijection is the specified graph operation even for noninvertible states. -/
theorem homEquiv_fiber (f : A ⟶ B) :
    (homEquiv A B f).fiber = LocalModel.readHom f.fiber ≫
      eqToHom (Functor.congr_obj (reading_square f.base) B.fiber) := reading_map f

/-- Equation (22.2) on each fixed interpretation, retaining the target pullback. -/
def fixedHomEquiv (A B : TotalModel.{u}) (i : A.base ⟶ B.base) :
    { f : A ⟶ B // f.base = i } ≃
      { g : reading.obj A ⟶ reading.obj B // g.base = i } :=
  (homEquiv A B).subtypeEquiv (fun _ => Iff.rfl)

/-- The unique native solution has the same theory component as the local one. -/
theorem lift_unique (g : reading.obj A ⟶ reading.obj B) :
    ∃! f : A ⟶ B, f.base = g.base ∧ reading.map f = g := by
  have eq : reading.map ((homEquiv A B).symm g) = g := (homEquiv A B).apply_symm_apply g
  exact ⟨(homEquiv A B).symm g, ⟨congrArg (fun h => h.base) eq, eq⟩,
    fun _ h => (homEquiv A B).injective (h.2.trans eq.symm)⟩

end SHIGURE.Reconstruction.Translated
