import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor
import Mathlib.CategoryTheory.Whiskering

/-! # Comparisons across inverse readings (§22.2)

## Implementation notes

Transport between rows is strict at the functor level. A choice of a
representative for each local object would instead introduce comparison
maps at the two ends. Here the two inverse functor equations identify
the endpoints, and the comparison itself can be read in either direction.
Heterogeneous equality only accounts for these equal functor types.
-/

noncomputable section
universe u v

namespace SHIGURE.Reconstruction.ReadingTransport

open CategoryTheory

variable {C D E L M N : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Category.{v} L] [Category.{v} M] [Category.{v} N]
    (e : Cat.of C ≅ Cat.of L) (d : Cat.of D ≅ Cat.of M) (b : Cat.of E ≅ Cat.of N)

/-- Reading and then assembling returns the original category action. -/
theorem forward : e.hom.toFunctor ⋙ e.inv.toFunctor = 𝟭 C :=
  congrArg Cat.Hom.toFunctor e.hom_inv_id

/-- Assembling and reading returns the local category action. -/
theorem backward : e.inv.toFunctor ⋙ e.hom.toFunctor = 𝟭 L :=
  congrArg Cat.Hom.toFunctor e.inv_hom_id

/-- Move a change of coefficients or a restriction to the corresponding local categories. -/
def transport (F : C ⥤ D) : L ⥤ M :=
  e.inv.toFunctor ⋙ F ⋙ d.hom.toFunctor

/-- The square on the reading side commutes on both objects and arrows. -/
theorem reading (F : C ⥤ D) :
    e.hom.toFunctor ⋙ transport e d F = F ⋙ d.hom.toFunctor := by
  change (e.hom.toFunctor ⋙ e.inv.toFunctor) ⋙ (F ⋙ d.hom.toFunctor) = _
  rw [forward]
  rfl

/-- The square on the assembly side commutes on both objects and arrows. -/
theorem assembly (F : C ⥤ D) :
    transport e d F ⋙ d.inv.toFunctor = e.inv.toFunctor ⋙ F := by
  change (e.inv.toFunctor ⋙ F) ⋙ (d.hom.toFunctor ⋙ d.inv.toFunctor) = _
  rw [forward]
  rfl

/-- No extra comparison is needed to move the identity. -/
theorem transport_id : transport e e (𝟭 C) = 𝟭 L := backward e

/-- The two readings of the intermediate object cancel. -/
theorem transport_comp (F : C ⥤ D) (G : D ⥤ E) :
    transport e d F ⋙ transport d b G = transport e b (F ⋙ G) := by
  change (e.inv.toFunctor ⋙ F) ⋙ (d.hom.toFunctor ⋙ d.inv.toFunctor) ⋙
      (G ⋙ b.hom.toFunctor) = _
  rw [forward]
  rfl

variable {F G H : C ⥤ D}

/-- Transport the given natural comparison, including both maps at each input. -/
def cell (α : F ≅ G) : transport e d F ≅ transport e d G :=
  Functor.isoWhiskerLeft e.inv.toFunctor (Functor.isoWhiskerRight α d.hom.toFunctor)

/-- Whiskering a comparison by reading gives the original comparison followed by reading. -/
theorem reading_cell (α : F ≅ G) :
    HEq (Functor.isoWhiskerLeft e.hom.toFunctor (cell e d α))
      (Functor.isoWhiskerRight α d.hom.toFunctor) := by
  change HEq (Functor.isoWhiskerLeft (e.hom.toFunctor ⋙ e.inv.toFunctor)
    (Functor.isoWhiskerRight α d.hom.toFunctor)) _
  rw [forward]
  rfl

/-- Whiskering a comparison by assembly gives assembly followed by the original comparison. -/
theorem assembly_cell (α : F ≅ G) :
    HEq (Functor.isoWhiskerRight (cell e d α) d.inv.toFunctor)
      (Functor.isoWhiskerLeft e.inv.toFunctor α) := by
  change HEq (Functor.isoWhiskerLeft e.inv.toFunctor
    (Functor.isoWhiskerRight α (d.hom.toFunctor ⋙ d.inv.toFunctor))) _
  rw [forward]
  rfl

/-- Chaining comparisons and reading their composite agree. -/
theorem cell_trans (α : F ≅ G) (β : G ≅ H) :
    cell e d (α ≪≫ β) = cell e d α ≪≫ cell e d β := by
  apply Iso.ext
  ext X
  exact d.hom.toFunctor.map_comp _ _

/-- Transport does not identify distinct comparisons. -/
theorem cell_injective :
    Function.Injective (cell e d (F := F) (G := G)) := by
  intro α β h
  have hc : HEq (Functor.isoWhiskerRight α d.hom.toFunctor)
      (Functor.isoWhiskerRight β d.hom.toFunctor) :=
    (reading_cell e d α).symm.trans ((heq_of_eq (congrArg
      (Functor.isoWhiskerLeft e.hom.toFunctor) h)).trans (reading_cell e d β))
  have k := congrArg (fun i => Functor.isoWhiskerRight i d.inv.toFunctor) (eq_of_heq hc)
  change Functor.isoWhiskerRight α (d.hom.toFunctor ⋙ d.inv.toFunctor) =
    Functor.isoWhiskerRight β (d.hom.toFunctor ⋙ d.inv.toFunctor) at k
  rw [forward] at k
  exact k

end SHIGURE.Reconstruction.ReadingTransport
