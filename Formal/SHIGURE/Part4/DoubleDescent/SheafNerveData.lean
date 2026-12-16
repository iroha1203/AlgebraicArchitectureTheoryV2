import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverData
import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Coefficient transitions for relative Zariski sheaves in Definition 10.4

## Implementation notes

Keep the original relative sites and their restriction functors.
This permits checking the cocycle on all lifted tests of Part II.
Coherence is a property of the resulting family of sheaves, whereas
the transitions themselves are isomorphisms of entire structures.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying Opposite
universe u
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) (sig : Signature.{u})

/-- One sheaf structure on each member. -/
abbrev Charts := ∀ i, Fiber sig (C.X i)

/-- One structure on each geometric overlap. -/
abbrev Overlaps := ∀ a : C.I₀ × C.I₀, Fiber sig (CoverOverlap C a.1 a.2)

/-- Restrict the first structure along each first projection. -/
def source : Charts C sig ⥤ Overlaps C sig where
  obj X a := restrictStructure (pullback.fst (C.f a.1) (C.f a.2)) (X a.1)
  map g a := restrictStructureMap (pullback.fst (C.f a.1) (C.f a.2)) (g a.1)
  map_id X := funext fun a =>
    (restrictStructureFunctor sig (pullback.fst (C.f a.1) (C.f a.2))).map_id (X a.1)
  map_comp g h := funext fun a =>
    (restrictStructureFunctor sig (pullback.fst (C.f a.1) (C.f a.2))).map_comp (g a.1) (h a.1)

/-- Restrict the second structure along each second projection. -/
def target : Charts C sig ⥤ Overlaps C sig where
  obj X a := restrictStructure (pullback.snd (C.f a.1) (C.f a.2)) (X a.2)
  map g a := restrictStructureMap (pullback.snd (C.f a.1) (C.f a.2)) (g a.2)
  map_id X := funext fun a =>
    (restrictStructureFunctor sig (pullback.snd (C.f a.1) (C.f a.2))).map_id (X a.2)
  map_comp g h := funext fun a =>
    (restrictStructureFunctor sig (pullback.snd (C.f a.1) (C.f a.2))).map_comp (g a.2) (h a.2)

/-- Orient the comparison from first to second as for the coefficient pairs. -/
abbrev Raw := Transition.Data (source C sig) (target C sig)

/-- Read the given structure isomorphisms on actual overlaps. -/
def charts {C : Scheme.OpenCover.{u} S} {sig : Signature.{u}} (A : Raw C sig) :
    StructureCharts C sig := ⟨A.obj, fun i j => Pi.isoApp A.iso (i, j)⟩

/-- The diagonal and triple equations on every sort and every common lifted test. -/
def valid : ObjectProperty (Raw C sig) := fun A => (charts A).Coherent

variable {C sig}

/-- Return to the original gluing data of Theorem 10.3. -/
def unpack (A : (valid C sig).FullSubcategory) : Data C sig :=
  ⟨charts A.obj, A.property⟩

/-- Assemble the original gluing data as one transition. -/
def pack (A : Data C sig) : (valid C sig).FullSubcategory :=
  ⟨⟨A.chart, Pi.isoMk fun a => A.transition a.1 a.2⟩, A.coherent⟩

/-- Reading the family recovers the original gluing datum. -/
theorem unpack_pack (A : Data C sig) : unpack (pack A) = A := rfl

/-- Packing the family recovers the given checked transition. -/
theorem pack_unpack (A : (valid C sig).FullSubcategory) : pack (unpack A) = A := rfl

/-- Each component of a transition morphism acts on the corresponding carrier charts. -/
def arrow {A B : Raw C sig} (f : A ⟶ B) (s : sig.SortType) :
    ((charts A).carrierCharts s).Arrow ((charts B).carrierCharts s) :=
  SheafCharts.Arrow.ofOverlap _ (fun i => (f.app i).onSort s) (fun i j =>
    congrArg (fun h => h.onSort s) (congrFun f.comm (i, j)))

end SHIGURE.SheafCover.Nerve
