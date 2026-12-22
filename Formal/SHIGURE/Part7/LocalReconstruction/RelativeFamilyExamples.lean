import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagramGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Types.Basic

/-! # Identity and naturality checks on a constant family (§22.3)

Both vertices carry the same two-point set. A comparison between the
vertices is present, so the component permutations cannot be selected
independently even though each is an isomorphism.

## Implementation notes

Use the minimal connected input with two distinct labels to test functor and
comparison graphs in Setting 22.4. A one-object constant family would impose no
relation between separately chosen components.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.FamilyExamples

open CategoryTheory

/-- Two input names joined by a comparison in each direction. -/
abbrev Index := Codiscrete Bool

/-- The same carrier with identity transport between every pair of inputs. -/
def family : Index ⥤ Type := (Functor.const Index).obj Bool

/-- A proposed table of arrow graphs before functoriality is tested. -/
def maps (u : Bool → Bool) :
    MapTable (fun p : Index × Index => p.1 ⟶ p.2) (fun _ => Bool ⟶ Bool) :=
  MapTable.read (fun _ _ => asHom u)

/-- Proposed functor data keep the vertices fixed before testing the arrows. -/
def proposed (u : Bool → Bool) : FunctorFields Index Type :=
  ⟨Tables.read family.obj, maps u⟩

/-- The constant identity graph extends to the family. Giving the exchange as
the image of each input arrow already fails at the identity. -/
theorem functor_check : (proposed id).Valid ∧ ¬ (proposed Bool.not).Valid := by
  refine ⟨(FunctorTables.read family).property, ?_⟩
  intro h
  have bad : asHom Bool.not = 𝟙 Bool := h.identity ⟨false⟩
  exact Ne.symm Bool.false_ne_true (congrArg (fun f : Bool ⟶ Bool => f false) bad)

/-- The two possible isomorphism components. -/
def permutation : Bool → (Bool ≅ Bool)
  | false => Iso.refl _
  | true => Equiv.toIso (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)

/-- Valid inverse pairs at each vertex, before checking the connecting arrow. -/
def entries (choose : Bool → Bool) :
    Tables (fun i => Changes.Identification (family.obj i) (family.obj i)) :=
  Tables.read fun i => Changes.identification _ _ (permutation (choose i.as))

/-- All identities satisfy naturality. Changing just the second component fails. -/
theorem natural_check :
    NaturalEntries family family (entries (fun _ => false)) ∧
      ¬ NaturalEntries family family (entries id) := by
  refine ⟨(NaturalTables.read (Iso.refl family)).property, ?_⟩
  intro h
  have bad := h (show (⟨false⟩ : Index) ⟶ ⟨true⟩ from ())
  exact Ne.symm Bool.false_ne_true (congrArg (fun f : Bool ⟶ Bool => f false) bad)

/-- A primitive reading of discrete records cannot collapse their two labels,
since full faithfulness would then supply a comparison between them. -/
private theorem distinct {Y : Type*} [Category* Y] (N : Discrete Bool ≌ Y) :
    N.functor.obj ⟨false⟩ ≠ N.functor.obj ⟨true⟩ := by
  intro h
  have f : (⟨false⟩ : Discrete Bool) ⟶ ⟨true⟩ :=
    N.fullyFaithfulFunctor.preimage (eqToHom h)
  exact Bool.false_ne_true (Discrete.eq_of_hom f)

/-- A valid row in Setting 22.4 can exchange the records, but cannot identify them. -/
theorem row_check :
    (∃ t : Row.{0,0,0,0} (Discrete Bool), t.reading.functor.obj ⟨false⟩ ≠
      t.reading.functor.obj ⟨true⟩) ∧
      ¬ ∃ t : Row.{0,0,0,0} (Discrete Bool), t.reading.functor.obj ⟨false⟩ =
        t.reading.functor.obj ⟨true⟩ := by
  let e := Discrete.equivalence
    (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  exact ⟨⟨Row.ofEquivalence e, distinct e⟩, fun ⟨t,h⟩ => distinct t.reading h⟩

open SolutionFamily.TwoPoint

/-- The same test at the actual moving-record input of Construction 20.5.
Its model comparison is independent of the parameter name. -/
theorem presentation_check :
    (Examples.named.record point).functor.obj ⟨false⟩ ≠
        (Examples.named.record point).functor.obj ⟨true⟩ ∧
      ¬ ∃ p : Presentation labelled, (p.record point).functor.obj ⟨false⟩ =
        (p.record point).functor.obj ⟨true⟩ :=
  ⟨distinct (Examples.named.record point),
    fun ⟨p,h⟩ => distinct (p.record point) h⟩

end SHIGURE.Reconstruction.Relative.FamilyExamples
