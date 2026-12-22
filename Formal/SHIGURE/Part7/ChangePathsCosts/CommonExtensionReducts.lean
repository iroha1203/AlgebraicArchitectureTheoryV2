import Formal.SHIGURE.Part1.ModelSemantics
import Formal.SHIGURE.Part7.ChangePathsCosts.CommonExtensionModels
import Mathlib.CategoryTheory.EssentialImage

/-! # Appendix E.5: contravariant reducts and their possible lifts

## Implementation notes

Apply the Part 1 contravariant model functor to each leg of the common extension in
Appendix E.5. Checking only strict equality would leave open whether a different
choice of names could identify the given endpoints. Preservation of both constants
obstructs even a map from a reduct.
-/

universe u

namespace SHIGURE.CommonExtension

open CategoryTheory

noncomputable section

variable {S T U : Theory.{u}}

/-- The two interpretations point into the common theory.
The maps in Theorem 2.4 both point out of its model category. -/
theorem cospan (f : Interpretation S U) (g : Interpretation T U) :
    (Theory.modelSemantics.map (Theory.ofInterpretation f).op).toFunctor =
        (f.pullback : Model U ⥤ Model S) ∧
      (Theory.modelSemantics.map (Theory.ofInterpretation g).op).toFunctor =
        (g.pullback : Model U ⥤ Model T) :=
  ⟨rfl, rfl⟩

/-- The identity on symbols interprets the old theory in any written Law extension.
For each old Law, use the proof at a name witnessing its inclusion. -/
def inclusion (L : LawExtension T) : Interpretation T L.theory where
  onSort := id
  translation := Translation.identity T.signature
  total := (Interpretation.identity L.theory).total
  quantity := (Interpretation.identity L.theory).quantity
  partialDefined := (Interpretation.identity L.theory).partialDefined
  definedPartial := (Interpretation.identity L.theory).definedPartial
  preserves i := by
    let j := (L.includes i).choose
    have h : L.theory.law j = T.law i := (L.includes i).choose_spec
    rw [← h]
    exact (Interpretation.identity L.theory).preserves j

/-- Pullback retains all the structure maps as well as the objects. -/
theorem inclusion_pullback (L : LawExtension T) : (inclusion L).pullback = L.forget := by
  calc
    _ = (Interpretation.identity L.theory).pullback ⋙ L.forget := rfl
    _ = L.forget := by rw [Interpretation.pullback_identity, Functor.id_comp]

/-- The actual morphism of the quotient category of theories has this reduct. -/
theorem semantics_inclusion (L : LawExtension T) :
    (Theory.modelSemantics.map (Theory.ofInterpretation (inclusion L)).op).toFunctor =
      L.forget :=
  inclusion_pullback L

/-- Either leg of the cospan in the counterexample uses the same specified interpretation. -/
abbrev leg := inclusion extension

/-- The positive test lifts on the nose. -/
theorem pullback_lifted (b : Bool) : leg.pullback.obj (lifted b) = joined b :=
  congrArg (fun G : Model extension.theory ⥤ Model base => G.obj (lifted b))
    (inclusion_pullback extension)

/-- The same lifted object also exhibits the other endpoint via a nontrivial identification. -/
def liftedFlip : leg.pullback.obj (lifted false) ≅ joined true :=
  eqToIso (pullback_lifted false) ≪≫ flipIso

/-- Every putative arrow from an extended reduct forces equality of the two points.
Already this one direction of a proposed isomorphism is impossible for the example. -/
theorem equal_of_reduct_map {B : Model extension.theory} {A : Model base}
    (f : leg.pullback.obj B ⟶ A) : value A.obj false = value A.obj true := by
  have h : value (leg.pullback.obj B).obj false = value (leg.pullback.obj B).obj true := by
    rw [inclusion_pullback]
    exact (coincide_iff B.obj).1 (B.property ())
  exact (map_value f false).symm.trans ((congrArg (f.hom.onSort ()) h).trans (map_value f true))

/-- The two-point endpoint cannot even receive a model map from such a reduct. -/
theorem no_map (B : Model extension.theory) : IsEmpty (leg.pullback.obj B ⟶ separate) :=
  ⟨fun f => separate_values (equal_of_reduct_map f)⟩

/-- The ordinary arrow in the reverse direction is possible. -/
def mapToReduct : separate ⟶ leg.pullback.obj (lifted false) :=
  collapse ≫ eqToHom (pullback_lifted false).symm

/-- In particular there is no identification of any reduct with this endpoint. -/
theorem no_iso (B : Model extension.theory) : IsEmpty (leg.pullback.obj B ≅ separate) :=
  ⟨fun e => (no_map B).false e.hom⟩

/-- This obstruction survives isomorphism of models. -/
theorem separate_not_mem_essImage : ¬ leg.pullback.essImage separate := by
  rintro ⟨B, ⟨e⟩⟩
  exact (no_iso B).false e

/-- Strict lifting of the same endpoint fails as well. -/
theorem separate_no_strict_lift : ¬ ∃ B, leg.pullback.obj B = separate := by
  rintro ⟨B, h⟩
  exact (no_iso B).false (eqToIso h)

/-- Neither leg of the cospan provides essential surjectivity. -/
theorem leg_not_essSurj : ¬ leg.pullback.EssSurj :=
  fun h => separate_not_mem_essImage (h.mem_essImage separate)

/-- For a written Law extension, lifting with equality is precisely satisfaction
of the new family by the given structure. -/
theorem strict_lift_iff (L : LawExtension T) (A : Model T) :
    (∃ B, (inclusion L).pullback.obj B = A) ↔ L.theory.Holds A.obj := by
  rw [inclusion_pullback]
  constructor
  · rintro ⟨B, rfl⟩
    exact B.property
  · intro h
    exact ⟨⟨A.obj, h⟩, rfl⟩

/-- The same test characterizes the essential image, since all the added Laws
are invariant under structure isomorphisms. -/
theorem lift_iff (L : LawExtension T) (A : Model T) :
    (inclusion L).pullback.essImage A ↔ L.theory.Holds A.obj := by
  constructor
  · rw [inclusion_pullback]
    rintro ⟨B, ⟨e⟩⟩ i
    exact Structure.law_holds_of_iso (T.modelProperty.ι.mapIso e) (B.property i)
  · intro h
    obtain ⟨B, e⟩ := (strict_lift_iff L A).2 h
    exact ⟨B, ⟨eqToIso e⟩⟩

/-- In the example this exact test only compares the two specified elements. -/
theorem leg_lift_iff (A : Model base) :
    leg.pullback.essImage A ↔ value A.obj false = value A.obj true := by
  rw [lift_iff, ← coincide_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- On two-point carriers the same criterion decides strict and isomorphic lifting
for every pair of names, including the opposite choice of the two points. -/
theorem pointed_lift_iff (c d : Bool) :
    ((∃ B, leg.pullback.obj B = pointed c d) ↔ c = d) ∧
      (leg.pullback.essImage (pointed c d) ↔ c = d) := by
  have e : leg.pullback.essImage (pointed c d) ↔ c = d := leg_lift_iff (pointed c d)
  exact ⟨((strict_lift_iff extension _).trans (lift_iff extension _).symm).trans e, e⟩

end

end SHIGURE.CommonExtension
