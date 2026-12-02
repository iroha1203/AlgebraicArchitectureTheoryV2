import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientTransport

/-!
# Two obstructions for primitive coefficient rules

A faithful display can forget the absence of a structure arrow. A coherent
action on all raw records can also erase a state that the coefficient functor
preserves. The two examples obstruct the respective primitive inputs.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientNegativeExamples

open CategoryTheory PrimitiveRecords PrimitiveCoefficientReadout PrimitiveCoefficientDiagrams
open PrimitiveModuleCoefficients PrimitiveModuleRules

/-- Both endpoint Laws and the raw preservation test hold, but the unique displayed state
from false to true has no lift through this faithful display of the discrete structures. -/
theorem faithful_display_without_pointwiseLift :
    let s : Discrete Unit ⥤ Discrete Bool := (Functor.const _).obj ⟨false⟩
    let t : Discrete Unit ⥤ Discrete Bool := (Functor.const _).obj ⟨true⟩
    let p : Discrete Bool ⥤ Discrete Unit := (Functor.const _).obj ⟨()⟩
    let J : Decorations (s ⋙ p) (t ⋙ p) :=
      ((Functor.const _).obj (Cat.of (Discrete Unit))).toPseudoFunctor'
    p.Faithful ∧ Nonempty (Raw J) ∧
      ¬Nonempty (PointwiseLift s t p J (fun _ => True) (fun _ => True)) := by
  intro s t p J
  let x : Raw J := record J ⟨⟨⟨()⟩, ⟨()⟩, 𝟙 _⟩⟩ ⟨()⟩
  refine ⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨x⟩, ?_⟩
  rintro ⟨lift⟩
  have h : false = true := Discrete.eq_of_hom (lift x trivial trivial trivial).val
  exact Bool.noConfusion h

/-- Over the walking arrow, sending every based endomorphism to zero is a coherent action
on all raw records. It admits no diagram transport over the identity coefficient functor:
its comparison at the identity state would make an invertible integer module map zero. -/
theorem zero_action_without_rawDiagramTransport :
    let z := CommAlgCat.of ℤ ℤ
    let W := ((Functor.const (Fin 2)).obj (Cat.of (ModuleCat.{0} ℤ))).toPseudoFunctor'
    let p := FamilyComparison.identity W
    let d := fun a : Fin 2 => rawDiagram (basedEndpoint z) (basedEndpoint z) (p.app a) (marks z)
    let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    ∃ A : RawRuleRecordTransport (fun _ : Fin 2 => (operations z).rules),
      (∀ x, (A.map f).obj x = recordOfMap z 0) ∧ ¬Nonempty (RawDiagramTransport W W p A d) := by
  intro z W p d f
  let step (a b : Fin 2) : Raw (marks z) ⥤ Raw (marks z) :=
    if a = b then 𝟭 _ else (Functor.const _).obj (recordOfMap z 0)
  have parallel {x y : Raw (marks z)} (g h : x ⟶ y) : g = h :=
    (basedComparisonSubsingleton z x y).allEq g h
  have compose {a b c : Fin 2} (g : a ⟶ b) (h : b ⟶ c) (x : Raw (marks z)) :
      (step a c).obj x = (step b c).obj ((step a b).obj x) := by
    by_cases ab : a = b
    · subst b
      simp [step]
    by_cases bc : b = c
    · subst c
      simp [step]
    have ac : a ≠ c := by
      rintro rfl
      exact ab (le_antisymm (leOfHom g) (leOfHom h))
    simp [step, ab, bc, ac]
  let A : RawRuleRecordTransport (fun _ : Fin 2 => (operations z).rules) :=
    { map := fun {a b} _ => step a b
      unit := fun a => NatIso.ofComponents (fun x => eqToIso (by simp [step]))
        (fun _ => parallel _ _)
      comp := fun g h => NatIso.ofComponents (fun x => eqToIso (compose g h x))
        (fun _ => parallel _ _)
      left_triangle := by intros; exact parallel _ _
      right_triangle := by intros; exact parallel _ _
      pentagon := by intros; exact parallel _ _ }
  refine ⟨A, fun _ => rfl, ?_⟩
  rintro ⟨β⟩
  let x := recordOfMap z (𝟙 (regular z))
  let e : regular z ≅ regular z := β.sourceIso f x
  let j : regular z ≅ regular z := β.targetIso f x
  have square : e.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 0 ≫ j.hom := β.stateSquare f x
  simp only [Category.comp_id, Limits.zero_comp] at square
  have impossible := e.inv_hom_id
  rw [square, Limits.comp_zero] at impossible
  have h : (0 : ℤ) = 1 := congrArg (fun u : regular z ⟶ regular z => u (1 : ℤ)) impossible
  exact zero_ne_one h

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientNegativeExamples
