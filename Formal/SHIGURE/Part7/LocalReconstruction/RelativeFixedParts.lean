import Formal.SHIGURE.Part7.LocalReconstruction.RelativeAdmissibleInputs
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeOverlap

/-! # Reading specified fixed parts over a moving input (§22.3)

## Implementation notes

The inverse in Construction 20.5 participates in transport. Use the
specified inverses of the two outside rows, transporting the actual
identification along the fully faithful middle functor. An arbitrary
representative of an isomorphism class could discard that identification.
-/

noncomputable section

universe b h v u w m k r s t z l n i j p q

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

namespace Row

variable {X : Type u} [Category.{v} X] {Y : Type m} [Category.{w} Y]
  {Z : Type t} [Category.{s} Z] (D : Row X) (E : Row Y) (N : Row Z)
  (F : X ⥤ Z) (G : Y ⥤ Z)

/-- Read the two legs of a fixed-part condition on independent table
categories. The chosen identification is part of the resulting record. -/
def pullback : Row (CategoricalPullback F G) :=
  ofEquivalence (Gluing.paired D.reading N.reading.functor E.reading F G)

/-- The additional two-fiber product preserves the first comparison of the underlying
records. -/
theorem pullback_map {x y : CategoricalPullback F G} (f : x ⟶ y) :
    ((D.pullback E N F G).reading.functor.map f).fst = D.reading.functor.map f.fst ∧
    ((D.pullback E N F G).reading.functor.map f).snd = E.reading.functor.map f.snd :=
  ⟨rfl,rfl⟩

/-- Assembly returns the two chosen records and reads back the full
identification, including its inverse. -/
theorem pullback_inverse (x : (D.pullback E N F G).tables) :
    let T := (D.pullback E N F G).reading
    (T.inverse.obj x).fst = D.reading.inverse.obj x.fst ∧
      (T.inverse.obj x).snd = E.reading.inverse.obj x.snd ∧
      N.reading.functor.mapIso (T.inverse.obj x).iso = x.iso :=
  ⟨rfl, rfl, Gluing.paired_identification D.reading N.reading.functor E.reading F G x⟩

/-- Each component of an assembled comparison uses the given inverse map. -/
theorem pullback_inverse_map {x y : (D.pullback E N F G).tables} (f : x ⟶ y) :
    let T := (D.pullback E N F G).reading
    (T.inverse.map f).fst = D.reading.inverse.map f.fst ∧
      (T.inverse.map f).snd = E.reading.inverse.map f.snd :=
  Gluing.inverse_map D.reading N.reading.functor E.reading
    (D.reading.funInvIdAssoc (F ⋙ N.reading.functor))
    (E.reading.funInvIdAssoc (G ⋙ N.reading.functor)) f

/-- The unit on fixed records retains the stipulated changes of names. -/
theorem pullback_unit (x : CategoricalPullback F G) :
    let T := (D.pullback E N F G).reading
    (T.unit.app x).fst = D.reading.unit.app x.fst ∧
      (T.unit.app x).snd = E.reading.unit.app x.snd :=
  Gluing.unit D.reading N.reading.functor E.reading
    (D.reading.funInvIdAssoc (F ⋙ N.reading.functor))
    (E.reading.funInvIdAssoc (G ⋙ N.reading.functor)) x

/-- The counit is specified on both assembled legs as well. -/
theorem pullback_counit (x : (D.pullback E N F G).tables) :
    let T := (D.pullback E N F G).reading
    (T.counit.app x).fst = D.reading.counit.app x.fst ∧
      (T.counit.app x).snd = E.reading.counit.app x.snd :=
  ⟨rfl, rfl⟩

end Row

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  {K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t}}
  (restrict : FamilyComparison R.changes K)
  (diagram : FamilyComparison (terminalGroupoidFamily (B := U)) K)
  (N : ∀ a : U, Row.{t,s,p,q} (K.obj ⟨a⟩))

/-- A further fixed portion of each record in Construction 20.5. Its
comparison is derived from the actual restriction and selected diagram. -/
def withFixed : Presentation (R.withFixed restrict diagram) :=
  Row.presentation (R := R.withFixed restrict diagram)
    (fun a => (Row.ofEquivalence (P.record a)).pullback
      (Row.ofEquivalence (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})))
      (N a) (restrict.app a) (diagram.app a))
    (fun a => Row.ofEquivalence (P.model a))

/-- The record comparison on the further fixed part still uses the original
raw comparison. The given fixed square imposes the rest of the condition. -/
theorem withFixed_map {a : U}
    {x y : (R.withFixed restrict diagram).changes.obj ⟨a⟩} (f : x ⟶ y) :
    (((P.withFixed restrict diagram N).record a).functor.map f).fst =
      (P.record a).functor.map f.fst := rfl

end Presentation

end SHIGURE.Reconstruction.Relative
