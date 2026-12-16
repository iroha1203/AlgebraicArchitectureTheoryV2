import Formal.SHIGURE.Part4.DoubleDescent.TensorExchangeValidity

/-! # Joint detection by the selected names of Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v w t a b c d
open DeclarationContext.Selected
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- Every relation or partial operation belongs to a declaration chart. -/
theorem slot_covered (d : Slot (signature U)) :
    ∃ i, ∃ e : Slot (signature (K.piece i)),
      slotMap (SheafBridge.inclusion (K.subset i)) e = d := by
  cases d with
  | inl r =>
    obtain ⟨i,h⟩ := K.covers r.property
    exact ⟨i, .inl ⟨r.val,h⟩,rfl⟩
  | inr p =>
    obtain ⟨i,h⟩ := K.covers p.property
    exact ⟨i, .inr ⟨p.val,h⟩,rfl⟩

/-- The expanded restrictions include every ambient and domain sort. -/
theorem sort_covered (s : Sorts (signature U)) :
    ∃ i, ∃ t : Sorts (signature (K.piece i)),
      sortMap (SheafBridge.inclusion (K.subset i)) t = s := by
  rcases s with s | d | d
  · obtain ⟨i,h⟩ := K.covers s.property
    exact ⟨i,.inl ⟨s.val,h⟩,rfl⟩
  · obtain ⟨i,e,rfl⟩ := slot_covered K d
    exact ⟨i,.inr (.inl e),rfl⟩
  · obtain ⟨i,e,rfl⟩ := slot_covered K d
    exact ⟨i,.inr (.inr e),rfl⟩

/-- The diagrams for the selected declarations including their auxiliary symbols. -/
abbrev pieces (i : K.Index) := diagramCut (expandedNames (SheafBridge.inclusion (K.subset i)))

/-- The full family detects arrows even before testing any embedding. -/
theorem pieces_faithful (S : Scheme.{u}) :
    (Functor.pi' fun i => (pieces K i).cut S).Faithful where
  map_injective := by
    intro A B g h e
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    obtain ⟨i,t,rfl⟩ := sort_covered K s
    exact congrArg (fun m => (m i).hom.onSort t) e

/-- The domain conditions are local along declaration pieces. -/
theorem valid_iff_pieces {S : Scheme.{u}} (A : Presentation S (signature U)) :
    valid (signature U) S A ↔
      ∀ i, valid (signature (K.piece i)) S (((pieces K i).cut S).obj A) := by
  refine ⟨fun h i => valid_retain (SheafBridge.inclusion (K.subset i)) A h, fun h =>
    (DomainCover.valid_iff A).mpr ?_⟩
  intro d
  obtain ⟨i,e,rfl⟩ := slot_covered K d
  exact (valid_retain_iff (SheafBridge.inclusion (K.subset i)) A).mp (h i) e

end SHIGURE.TensorDomains
