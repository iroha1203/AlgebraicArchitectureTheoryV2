import Formal.SHIGURE.Part7.LocalReconstruction.CoverageMoving
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedRealization

/-! # Moving a fixed problem along a covered input arrow (§19.6)

## Implementation notes

The input reports determine a unique arrow. The fixed comparison,
the value graph and every lifted comparison have to use that same
arrow. Use the moving rule theorem before quantifying over the
comparisons, which may form an empty set.
-/

noncomputable section

universe u v b r w m k s t e z n l c f a

namespace SHIGURE.Reconstruction.Coverage.Native

open CategoryTheory ConstrainedChanges Relative SolutionFamily

variable {T : Theory.{u}} {S : RuleShape.{r}}
  (H : Model T → RuleData.{r,b} S) [∀ i : Model T, Groupoid.{v} ((H i).Data S.outputType)]
  (p : (FixedProblem.moving.{u+1,u,v,b,w,m,k,s,t,r,e} H).Data)
  (d : ∀ i, RuleFields.{r,b,v,z} (H i))
  (M : ∀ i : Model T, Row.{m,w,n,l} ((FixedProblem.models H p).obj ⟨i⟩))
  (N : ∀ i : Model T, Row.{t,s,c,f}
    ((FixedProblem.ambient (FixedProblem.base H p) (FixedProblem.extra H p)).obj ⟨i⟩))

local notation "R" => FixedProblem.base H p
local notation "W" => FixedProblem.extra H p
local notation "A" => FixedProblem.evaluation R W
local notation "P" => RuleFamily.fromFields (FixedProblem.action H p)
  (FixedProblem.endpoint H p) (FixedProblem.point H p) d M
local notation "V" => FixedProblem.restrict R W
local notation "G" => FixedProblem.diagram R W
local notation "B" => Presentation.withFixed P V G N
local notation "E" => FixedProblem.values R W

attribute [local instance] RuleFamily.rawAnswers RuleFamily.viewAnswers

/-- Add the conclusion at the recovered arrow without changing its uniqueness. -/
private theorem at_recovered {X : Type*} {p₁ q₁ g₁ : X → Prop} {v : Prop}
    (e : v ↔ ∃! x, p₁ x ∧ q₁ x) (g : ∀ x, g₁ x) :
    v ↔ ∃! x, p₁ x ∧ q₁ x ∧ g₁ x := by
  rw [e]
  exact existsUnique_congr fun x =>
    ⟨fun h => ⟨h.1,h.2,g x⟩, fun h => ⟨h.1,h.2.1⟩⟩

/-- The fixed transport and the value both use the specified column. -/
private theorem action_at (x y : (A).Total) (τ : x.base ⟶ y.base) :
    let z := ((B).total A).obj x
    ((B).total A).obj (push x τ) = push z τ ∧
      (push z τ).fiber.fst.fst.iso = (P).fixedAction V G N τ z.fiber.fst.fst ∧
      ((E).2.val.1 x.base y.base τ).graph () z.fiber.snd.as.val (push z τ).fiber.snd.as.val := by
  have h := FixedProblem.reading_push H p d M N x τ
  have q := FixedProblem.actual_push H p d M N (((B).total A).obj x) τ
  exact ⟨h,q.2⟩

/-- Over a covered input graph, validity is equivalent to recovery of the
input arrow with the given fixed action and value, and unique lifting of
every solution comparison that meets the reports. -/
theorem fixed_criterion {I : Type a} (x y : (A).Total)
    {D : Maps.Records I (LocalModel.read x.base) (LocalModel.read y.base)} (h : Cover D) :
    let L := (B).reading A (model T).reading
    let z := ((B).total A).obj x
    Maps.Valid D ↔ ∃! τ : x.base ⟶ y.base, Maps.Fits D (LocalModel.readHom τ) ∧
      (∀ g : L.obj x ⟶ L.obj y, Maps.Fits D g.base ↔
        ∃! f : x ⟶ y, f.base = τ ∧ L.map f = g) ∧
      ((B).total A).obj (push x τ) = push z τ ∧
      (push z τ).fiber.fst.fst.iso = (P).fixedAction V G N τ z.fiber.fst.fst ∧
      ((E).2.val.1 x.base y.base τ).graph () z.fiber.snd.as.val (push z τ).fiber.snd.as.val := by
  have e := family_criterion B A x y D h
  exact at_recovered e (action_at H p d M N x y)

end SHIGURE.Reconstruction.Coverage.Native
