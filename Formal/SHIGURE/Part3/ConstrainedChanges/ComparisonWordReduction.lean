import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Quotient

/-! # Reduction of comparison words

The comparison recovery in Theorem 8.6 uses the three relations of Definition 8.5
to reduce a signed word to one positive letter carrying its evaluated comparison.
This proof applies to both the rule expressions and their coefficient normal forms.
-/

universe u v u' v'

namespace SHIGURE.ConstrainedChanges.ComparisonWord

open CategoryTheory

variable {V : Type u} [Quiver.{v} V]


/-- A property of comparison words follows from the empty word, composition, and
the two signs of a generator. The quotient induction uses the free groupoid's
cancellation relation on signed paths. -/
private theorem freeWord_induction
    (M : ∀ {a b : Quiver.FreeGroupoid V}, (a ⟶ b) → Prop)
    (h_id : ∀ a, M (𝟙 a))
    (h_comp : ∀ {a b d : Quiver.FreeGroupoid V}
      (f : a ⟶ b) (g : b ⟶ d), M f → M g → M (f ≫ g))
    (h_letter : ∀ (a b : V) (m : a ⟶ b), M ((Quiver.FreeGroupoid.of V).map m))
    (h_inverse : ∀ (a b : V) (m : a ⟶ b), M (Groupoid.inv ((Quiver.FreeGroupoid.of V).map m))) :
    ∀ {a b : Quiver.FreeGroupoid V} (f : a ⟶ b), M f := by
  intro a b f
  refine CategoryTheory.Quotient.induction (r := @Quiver.FreeGroupoid.redStep V _) (P := M) ?_ f
  intro x y p
  induction p using Paths.induction with
  | id =>
      simpa only [Functor.map_id] using h_id _
  | comp p q ih =>
      rw [Functor.map_comp]
      apply h_comp _ _ ih
      cases q with
      | inl m => exact h_letter _ _ m
      | inr m => exact h_inverse _ _ m

/-- In the specified word quotient, the letter recovered from the value of a free
word equals that word. The positive-letter round trip and the identity, product
and inverse relations are supplied by the presentation of Definition 8.5. -/
theorem quotient_map_letter_eq {C : Type u'} [Groupoid.{v'} C]
    (r : HomRel (Quiver.FreeGroupoid V)) (F : Quiver.FreeGroupoid V ⥤ C)
    (label : ∀ a b : V, (F.obj ((Quiver.FreeGroupoid.of V).obj a) ⟶ F.obj ((Quiver.FreeGroupoid.of V).obj b)) → (a ⟶ b))
    (h_letter : ∀ (a b : V) (m : a ⟶ b), label a b (F.map ((Quiver.FreeGroupoid.of V).map m)) = m)
    (h_id : ∀ a : V, r ((Quiver.FreeGroupoid.of V).map (label a a (𝟙 (F.obj ((Quiver.FreeGroupoid.of V).obj a))))) (𝟙 ((Quiver.FreeGroupoid.of V).obj a)))
    (h_comp : ∀ (a b d : V) (f : F.obj ((Quiver.FreeGroupoid.of V).obj a) ⟶ F.obj ((Quiver.FreeGroupoid.of V).obj b))
      (g : F.obj ((Quiver.FreeGroupoid.of V).obj b) ⟶ F.obj ((Quiver.FreeGroupoid.of V).obj d)),
      r ((Quiver.FreeGroupoid.of V).map (label a b f) ≫ (Quiver.FreeGroupoid.of V).map (label b d g)) ((Quiver.FreeGroupoid.of V).map (label a d (f ≫ g))))
    (h_inverse : ∀ (a b : V) (f : F.obj ((Quiver.FreeGroupoid.of V).obj a) ⟶ F.obj ((Quiver.FreeGroupoid.of V).obj b)),
      r (Groupoid.inv ((Quiver.FreeGroupoid.of V).map (label a b f))) ((Quiver.FreeGroupoid.of V).map (label b a (Groupoid.inv f))))
    {a b : Quiver.FreeGroupoid V} (f : a ⟶ b) :
    (CategoryTheory.Quotient.functor r).map ((Quiver.FreeGroupoid.of V).map (label a.as b.as (F.map f))) =
      (CategoryTheory.Quotient.functor r).map f := by
  let Q := CategoryTheory.Quotient.functor r
  refine freeWord_induction (M := fun {a b} f =>
    Q.map ((Quiver.FreeGroupoid.of V).map (label a.as b.as (F.map f))) = Q.map f) ?_ ?_ ?_ ?_ f
  · intro a
    refine (congrArg (fun m => Q.map ((Quiver.FreeGroupoid.of V).map (label a.as a.as m))) (F.map_id a)).trans ?_
    exact CategoryTheory.Quotient.sound r (h_id a.as)
  · intro a b d f g hf hg
    rw [F.map_comp]
    calc
      Q.map ((Quiver.FreeGroupoid.of V).map (label a.as d.as (F.map f ≫ F.map g))) =
          Q.map ((Quiver.FreeGroupoid.of V).map (label a.as b.as (F.map f)) ≫ (Quiver.FreeGroupoid.of V).map (label b.as d.as (F.map g))) :=
        (CategoryTheory.Quotient.sound r (h_comp a.as b.as d.as (F.map f) (F.map g))).symm
      _ = Q.map f ≫ Q.map g := (Q.map_comp _ _).trans (congrArg₂ (· ≫ ·) hf hg)
      _ = Q.map (f ≫ g) := (Q.map_comp f g).symm
  · intro a b m
    exact congrArg (fun n => Q.map ((Quiver.FreeGroupoid.of V).map n)) (h_letter a b m)
  · intro a b m
    have h_map : F.map (Groupoid.inv ((Quiver.FreeGroupoid.of V).map m)) = Groupoid.inv (F.map ((Quiver.FreeGroupoid.of V).map m)) := by
      simpa only [Groupoid.inv_eq_inv] using F.map_inv ((Quiver.FreeGroupoid.of V).map m)
    rw [h_map]
    calc
      Q.map ((Quiver.FreeGroupoid.of V).map (label b a (Groupoid.inv (F.map ((Quiver.FreeGroupoid.of V).map m))))) =
          Q.map (Groupoid.inv ((Quiver.FreeGroupoid.of V).map (label a b (F.map ((Quiver.FreeGroupoid.of V).map m))))) :=
        (CategoryTheory.Quotient.sound r (h_inverse a b (F.map ((Quiver.FreeGroupoid.of V).map m)))).symm
      _ = Q.map (Groupoid.inv ((Quiver.FreeGroupoid.of V).map m)) :=
        congrArg (fun n => Q.map (Groupoid.inv ((Quiver.FreeGroupoid.of V).map n))) (h_letter a b m)

end SHIGURE.ConstrainedChanges.ComparisonWord
