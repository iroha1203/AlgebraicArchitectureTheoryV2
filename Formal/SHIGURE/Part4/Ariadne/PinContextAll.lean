import Formal.SHIGURE.Part4.Ariadne.PinContextStrictTest

/-! # Universal quantification in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)
local notation "Shared" => Expose.Reading (Edge V → A) (V → Vertical (linear k A) (point k A))

/-- Proposition 11.10 for all permission sets. Each internal groupoid
and the entire admissible family can vary with the shared scope. -/
theorem strict_all {I J : Set D.Candidate → Type*}
    [∀ S, Groupoid (I S)] [∀ S, Groupoid (J S)]
    {E : Set D.Candidate → Type*} {X : ∀ S, E S → Type*}
    [∀ S, ∀ e : E S, Groupoid (X S e)]
    (f : ∀ S, I S ⥤ Shared) (g : ∀ S, J S ⥤ Shared) (ext : ∀ S e, X S e ⥤ Shared)
    (hf : ∀ S i, ((f S).obj i).value ∈ Set.range (value D L R c align (S := S)))
    (hg : ∀ S j, ((g S).obj j).value ∈ Set.range (value D L R c align (S := S)))
    (pins : ∀ S, ∀ q : Repair (frame L R K c align) D S, ∃ e,
      ∃ b : Repair (pin D L R c align q) (layout D) (scope D S) ≃ X S e,
        ∀ r, ((ext S e).obj (b r)).value = output D L R c align q r) :
    (∀ S, image (f S) = image (g S)) ↔ ∀ S e,
      Nonempty (StrictPair.Pair (f S) (ext S e) Set.univ Set.univ) ↔
        Nonempty (StrictPair.Pair (g S) (ext S e) Set.univ Set.univ) :=
  forall_congr' fun S =>
    strict_test D L R c align (f S) (g S) (ext S) (hf S) (hg S) (pins S)

end SHIGURE.Ariadne.Pin
