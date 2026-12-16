import Formal.SHIGURE.Part4.DoubleDescent.WholeContextChecked
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveFields
import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveTransport

/-! # Declaration descent on the coefficient model categories of Theorem 10.6

## Implementation notes

The coefficient category may use auxiliary modules or differently
indexed tuples. Only the field presentation has literal restriction
along all chains of inclusions. Use a comparison for each original
restriction, including its action on maps. The overlap unit and triple
conditions can then be read in the strict presentation.
-/

noncomputable section
namespace SHIGURE.WholeContext
open CategoryTheory DeclFields
universe u v w t a b c d e l k m
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P}

/-- Comparison of actual models with the primitive fields of Setting 10.1. -/
structure Presentation (R : Rules.{u,v,w,t} P C) where
  /-- Original category used for coefficient descent. -/
  model : DeclarationContext P → Cat.{b,a}
  /-- Restriction of these models to a smaller signature. -/
  cut : ∀ {V W}, V ≤ W → (model W ⥤ model V)
  /-- Read the primitive fields. -/
  read : ∀ V, model V ⥤ DeclFields.Model R V
  /-- Each model and map is recovered in the field presentation. -/
  equiv : ∀ V, (read V).IsEquivalence
  /-- The natural identification with declaration restriction. -/
  square : ∀ {V W} (h : V ≤ W), cut h ⋙ read V ≅ read W ⋙ res R h

namespace Presentation
variable (D : Presentation.{u,v,w,t,a,b} R) (K : DeclarationCover U)

/-- Categories on the original declaration charts. -/
abbrev Charts := ∀ i, D.model (K.piece i)

/-- The actual pairwise intersections, including the diagonal. -/
abbrev intersection (z : K.Index × K.Index) :=
  (Inclusion.Native.meets P).inter (K.piece z.1) (K.piece z.2)

/-- Categories on the original declaration overlaps. -/
abbrev Overlaps := ∀ z, D.model (intersection K z)

/-- Second chart restricted to the common signature. -/
def source : D.Charts K ⥤ D.Overlaps K :=
  Functor.pi' fun z => Pi.eval (fun i => D.model (K.piece i)) z.2 ⋙
    D.cut ((Inclusion.Native.meets P).right _ _)

/-- First chart restricted to the same signature. -/
def target : D.Charts K ⥤ D.Overlaps K :=
  Functor.pi' fun z => Pi.eval (fun i => D.model (K.piece i)) z.1 ⋙
    D.cut ((Inclusion.Native.meets P).left _ _)

/-- Raw declaration transitions of whole models. -/
abbrev Raw := Transition.Data (D.source K) (D.target K)

/-- The two restriction comparisons at each pair of declaration indices. -/
def change : Transition.Change (D.source K) (D.target K)
    (Inclusion.Nerve.source (presheaf R) (Inclusion.Native.meets P) K.piece)
    (Inclusion.Nerve.target (presheaf R) (Inclusion.Native.meets P) K.piece)
    (Functor.pi fun i => D.read (K.piece i))
    (Functor.pi fun z => D.read (intersection K z)) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => D.model (K.piece i)) z.2)
      (D.square ((Inclusion.Native.meets P).right _ _)).symm,
    NatIso.pi' fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => D.model (K.piece i)) z.1)
      (D.square ((Inclusion.Native.meets P).left _ _)).symm⟩

/-- Check the two equations of Definition 10.2 on the corresponding primitive data. -/
abbrev valid : ObjectProperty (D.Raw K) :=
  (D.change K).test (Inclusion.Nerve.valid (presheaf R) (Inclusion.Native.meets P) K.piece)

end Presentation
end SHIGURE.WholeContext
