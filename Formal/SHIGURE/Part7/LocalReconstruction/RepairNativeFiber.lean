import Formal.SHIGURE.Part7.LocalReconstruction.RelativeGluing
import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeRecords
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeEvaluations

/-! # Conditional repairs computed in native tables (Theorem 22.5)

## Implementation notes

Apply the two successive pullback comparisons of Section 22.3. In the
first, the fixed point is the actual reading of the empty source model.
The ambient functor is fully faithful on all the models in question by
Theorem 22.2. The second pullback keeps the same element of the allowed
set. It uses the literal evaluation of Proposition 11.5a, so the first
projection can be compared to the graph-reading functor on any record.
-/

noncomputable section

universe u v w t i j m n s r l o d

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

open ActionRule ActionData
attribute [local instance] ActionRule.output

open ConstrainedChanges SemanticChanges
variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (c : W ≃ (∀ i, J i))

/-- The source of the local change is read as a native model with empty active sorts. -/
def source : Table H L S J ⥤ ModelGroupoid (LocalModel (theory H)) :=
  records H L S c ⋙ endpoint H L S W ⋙ (reading H).core

/-- The prescribed local source includes its actual identification. -/
abbrev Fixed := EndpointFiber (source H L S c) ((reading H).core.obj (basePoint H))

/-- Read the primitive record, its comparison data and the chosen source mark. -/
def mark : EndpointFiber (endpoint H L S W) (basePoint H) ⥤ Fixed H L S c :=
  endpointFiberMap (equivalence H L S c).inverse (reading H).core
    ((equivalence H L S c).invFunIdAssoc (endpoint H L S W ⋙ (reading H).core))
    (basePoint H) _ (Iso.refl _)

/-- The first pullback is reconstructed by (22.6). Only fullness and
faithfulness on native changes of the two given models are needed. -/
def fixedEquivalence : EndpointFiber (endpoint H L S W) (basePoint H) ≌ Fixed H L S c :=
  letI := (coreReading H).full
  letI := (coreReading H).faithful
  Relative.Gluing.equivalence (equivalence H L S c).symm (reading H).core
    (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1}))
    ((equivalence H L S c).invFunIdAssoc (endpoint H L S W ⋙ (reading H).core))
    (Relative.Endpoint.constant (reading H).core (basePoint H) _ (Iso.refl _))

/-- The inverse uses the graph assembly on exactly the given witness label. -/
theorem fixed_record (x : Fixed H L S c) :
    ((fixedEquivalence H L S c).inverse.obj x).fst =
      (records H L S c).obj x.fst := rfl

/-- Reading the fixed comparison uses the specified endpoint reading. -/
theorem fixed_reading :
    (fixedEquivalence H L S c).functor = mark H L S c := rfl

/-- Local solutions with their independent evaluation and membership tables. -/
abbrev Local := Relative.Evaluated.Local (fixedEquivalence H L S c).inverse
  (evaluation H L S W) Set.univ

/-- Equivalence of the full Chapter 8 family in Proposition 11.5a with
the conditional problems on the native graph tables, by Theorem 22.5. -/
def solutions : Family H L S W ≌ Local H L S c :=
  let E := fixedEquivalence H L S c
  (Relative.Evaluated.equivalence E.functor E.inverse E.unitIso.symm
    (evaluation H L S W) Set.univ E.counitIso).symm

/-- Both pullbacks retain exactly the first record table of the given change. -/
theorem solution_record (x : Family H L S W) :
    ((solutions H L S c).functor.obj x).fst.fst = Table.read c x.fst.fst := rfl

/-- Retain the actual evaluation witness even before forgetting the singleton. -/
theorem solution_value (x : Family H L S W) :
    ((solutions H L S c).functor.obj x).snd.as.val = x.snd.as.val := rfl

/-- Assembly through the Chapter 8 change and the two pullbacks reads back
the given finite tables, without any quotient on shift labels. -/
theorem solution_change (A : Table H L S J) :
    ((solutions H L S c).functor.obj (Table.change c A)).fst.fst = A :=
  Table.read_assemble c A

/-- The actual comparison graph in both pullbacks comes from the same
record functor, even when the parameter labels are distinct. -/
theorem solution_map {x y : Family H L S W} (f : x ⟶ y) :
    ((solutions H L S c).functor.map f).fst.fst =
      (equivalence H L S c).inverse.map f.fst.fst := rfl

end SHIGURE.Reconstruction.RepairRule.Native
