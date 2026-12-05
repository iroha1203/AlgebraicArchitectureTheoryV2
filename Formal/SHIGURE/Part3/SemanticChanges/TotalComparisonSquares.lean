import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointIsomorphisms

/-! # Independent theory and state comparison squares

Theorem 7.6 compares two arbitrary changes using two independent theory
isomorphisms and two independent original-fiber isomorphisms. The state
condition is written with the actual compositor and the theory-square
transport before identifying it with equality in the total category.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- The four independent endpoint comparisons, without any square certificate. -/
structure TotalComparisonData {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) (X₀ X₁ Y₀ Y₁ : TotalCategory F) where
  /-- The independent source theory and original source-state isomorphisms. -/
  source : TotalEndpointIso F X₀ Y₀
  /-- The independent target theory and original target-state isomorphisms. -/
  target : TotalEndpointIso F X₁ Y₁

namespace TotalComparisonData

variable {J : Type u} [Category.{v} J] {F : TheorySemantics.{u,v,w,z} J}
  {X₀ X₁ Y₀ Y₁ : TotalCategory F}

/-- Both complete endpoint comparisons determine the independent comparison data. -/
@[ext] theorem ext {d e : TotalComparisonData F X₀ X₁ Y₀ Y₁}
    (hs : d.source = e.source) (ht : d.target = e.target) : d = e := by
  cases d
  cases e
  cases hs
  cases ht
  rfl

/-- The state of the source change followed by the target comparison, with actual κ. -/
def leftState (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) :
    X₀.fiber ⟶ (F.map (h.base ≫ d.target.theoryIso.hom).op.toLoc).toFunctor.obj Y₁.fiber :=
  h.fiber ≫ (F.map h.base.op.toLoc).toFunctor.map d.target.stateIso.hom ≫
    (F.mapComp d.target.theoryIso.hom.op.toLoc h.base.op.toLoc).inv.toNatTrans.app Y₁.fiber

/-- The source comparison followed by the target change, retaining the other actual κ. -/
def rightState (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h' : Y₀ ⟶ Y₁) :
    X₀.fiber ⟶ (F.map (d.source.theoryIso.hom ≫ h'.base).op.toLoc).toFunctor.obj Y₁.fiber :=
  d.source.stateIso.hom ≫
    (F.map d.source.theoryIso.hom.op.toLoc).toFunctor.map h'.fiber ≫
    (F.mapComp h'.base.op.toLoc d.source.theoryIso.hom.op.toLoc).inv.toNatTrans.app Y₁.fiber

/-- The literal theory square `βu = u'α`, in Lean's left-to-right composition order. -/
def TheorySquare (d : TotalComparisonData F X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) : Prop :=
  h.base ≫ d.target.theoryIso.hom = d.source.theoryIso.hom ≫ h'.base

/-- The original state square includes both compositors and the explicit theory transport. -/
def StateSquare (d : TotalComparisonData F X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) (q : d.TheorySquare h h') : Prop :=
  d.rightState h' ≫ eqToHom (congrArg
    (fun k : X₀.base ⟶ Y₁.base => (F.map k.op.toLoc).toFunctor.obj Y₁.fiber) q.symm) =
    d.leftState h

/-- The two raw comparison equations, with no chosen derivation tree or total isomorphism. -/
def Square (d : TotalComparisonData F X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) : Prop :=
  ∃ q : d.TheorySquare h h', d.StateSquare h h' q

/-- Left-state readout is exactly the original total composite's fiber component. -/
theorem leftState_eq (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) :
    d.leftState h = totalState F (h ≫ d.target.toHom) := rfl

/-- Right-state readout is exactly the other original total composite's fiber component. -/
theorem rightState_eq (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h' : Y₀ ⟶ Y₁) :
    d.rightState h' = totalState F (d.source.toHom ≫ h') := rfl

/-- Theorem 7.6: the two explicit original-component equations are the complete total square. -/
theorem square_iff (d : TotalComparisonData F X₀ X₁ Y₀ Y₁)
    (h : X₀ ⟶ X₁) (h' : Y₀ ⟶ Y₁) :
    d.Square h h' ↔ d.source.toHom ≫ h' = h ≫ d.target.toHom := by
  constructor
  · rintro ⟨q, hq⟩
    exact (Pseudofunctor.CoGrothendieck.Hom.ext (h ≫ d.target.toHom)
      (d.source.toHom ≫ h') q hq.symm).symm
  · intro hq
    obtain ⟨q, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff
      (h ≫ d.target.toHom) (d.source.toHom ≫ h')).mp hq.symm
    exact ⟨q, h.symm⟩

end TotalComparisonData
end SHIGURE.SemanticChanges
