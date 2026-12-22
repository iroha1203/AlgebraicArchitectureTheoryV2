import Formal.SHIGURE.Part1.TotalModels
import Formal.SHIGURE.Part1.TheorySortMaps

/-! # Reading and composing total arrows for Theorem 23.2

## Implementation notes

A state carries its own sort. Sending the pair along a change provides an
ordinary function on dependent sums, so a path can be evaluated by repeated
function composition without choosing equality proofs for intermediate
sorts. Equality in the original total category still requires equality of the
theory components. We use the quotient sort map to handle arbitrary total
arrows, including composites.
-/

universe u

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory

namespace Total

variable {A B C : TotalModel.{u}}

/-- The entire state space with the declared sort attached to each element. -/
abbrev States (A : TotalModel.{u}) := Σ s, A.fiber.obj.carrier s

/-- Read the state map at the original tagged carrier. -/
noncomputable def action (f : A ⟶ B) : States A → States B :=
  fun p => ⟨Theory.sortMap f.base p.1, cast (Theory.modelPullback_carrier f.base B.fiber p.1)
    ((TotalModel.state f).hom.onSort p.1 p.2)⟩

/-- For the recorded interpretation the quotient readout is the original sort action. -/
theorem action_mk (i : Interpretation A.base B.base)
    (f : A.fiber ⟶ i.pullback.obj B.fiber) (s) (x : A.fiber.obj.carrier s) :
    action (TotalModel.homMk (A := A) (B := B) (Theory.ofInterpretation i) f) ⟨s,x⟩ =
      ⟨i.onSort s, f.hom.onSort s x⟩ := rfl

/-- Identity preserves every original state, including its tag. -/
theorem action_id (A : TotalModel.{u}) : action (𝟙 A) = id := by
  funext x
  unfold action
  rw [TotalModel.state_id, Model.eqToHom_apply]
  rfl

/-- On representatives the pullback composition comparison leaves the carrier values unchanged. -/
private theorem action_comp_mk (p : A.base ⟶ B.base) (q : B.base ⟶ C.base) :
    ∀ (f : A.fiber ⟶ (Theory.modelPullback p).obj B.fiber)
      (g : B.fiber ⟶ (Theory.modelPullback q).obj C.fiber),
      action (TotalModel.homMk (A := A) (B := B) p f ≫
        TotalModel.homMk (A := B) (B := C) q g) =
      action (TotalModel.homMk (A := B) (B := C) q g) ∘
        action (TotalModel.homMk (A := A) (B := B) p f) := by
  induction p using Quotient.inductionOn with
  | h i =>
    induction q using Quotient.inductionOn with
    | h j =>
      intro f g
      funext x
      unfold action
      rw [TotalModel.state_comp, Model.comp_apply, Model.comp_apply, Model.eqToHom_apply]
      rfl

/-- Composition of actual arrows acts by ordinary composition of tagged functions. -/
theorem action_comp (f : A ⟶ B) (g : B ⟶ C) : action (f ≫ g) = action g ∘ action f :=
  action_comp_mk (A := A) (B := B) (C := C) f.base g.base f.fiber g.fiber

/-- Equality of the theory components and equality on every tagged input
suffice to prove equality of total arrows, including the dependent state component. -/
theorem ext {f g : A ⟶ B} (base : f.base = g.base) (eq : action f = action g) : f = g := by
  rcases f with ⟨p, f⟩
  rcases g with ⟨q, g⟩
  change p = q at base
  subst q
  have same : f = g := by
    apply Model.hom_ext
    intro s x
    have h := congrFun eq ⟨s,x⟩
    apply (Equiv.cast (Theory.modelPullback_carrier p B.fiber s)).injective
    exact eq_of_heq (Sigma.mk.inj h).2
  cases same
  rfl

/-- The two separate equality checks are also necessary. -/
theorem eq_iff (f g : A ⟶ B) : f = g ↔ f.base = g.base ∧ action f = action g :=
  ⟨fun h => h ▸ ⟨rfl,rfl⟩, fun h => ext h.1 h.2⟩

/-- Invertible changes supply actual inverse functions on the tagged state spaces. -/
noncomputable def equivalence (f : A ≅ B) : States A ≃ States B where
  toFun := action f.hom
  invFun := action f.inv
  left_inv x := congrFun ((action_comp _ _).symm.trans
    ((congrArg action f.hom_inv_id).trans (action_id A))) x
  right_inv x := congrFun ((action_comp _ _).symm.trans
    ((congrArg action f.inv_hom_id).trans (action_id B))) x

/-- Every comparison over specified inverse theory components can be checked by
the two pointwise state equations. -/
noncomputable def ofInverse (f : A ⟶ B) (g : B ⟶ A) (e : A.base ≅ B.base)
    (hf : f.base = e.hom) (hg : g.base = e.inv)
    (left : Function.LeftInverse (action g) (action f))
    (right : Function.RightInverse (action g) (action f)) : A ≅ B where
  hom := f
  inv := g
  hom_inv_id := ext (by change f.base ≫ g.base = 𝟙 _; rw [hf, hg, e.hom_inv_id])
    (by rw [action_comp, action_id]; exact funext left)
  inv_hom_id := ext (by change g.base ≫ f.base = 𝟙 _; rw [hf, hg, e.inv_hom_id])
    (by rw [action_comp, action_id]; exact funext right)

end Total

end SHIGURE.FiniteDetermination.Search
