import Formal.SHIGURE.Part4.Ariadne.PinContextStrict
import Formal.SHIGURE.Part4.Ariadne.PinContextDetect

/-! # Existence after strict composition in Proposition 11.10 -/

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

variable {I : Type*} {J : Type*} [Groupoid I] [Groupoid J] {E : Type*}
  {X : E → Type*} [∀ e, Groupoid (X e)]

/-- The relation obtained by eliminating all internal variables. -/
def image (f : I ⥤ Shared) := Set.range (fun i => (f.obj i).value)

/-- Proposition 11.10. For a fixed shared permission set, the
two full groupoids may have unrelated internal permissions and
arrows. The hypothesis on the environment family only asks for
a copy of each point environment at the level of objects over
the given shared values. -/
theorem strict_test (f : I ⥤ Shared) (g : J ⥤ Shared) (ext : ∀ e, X e ⥤ Shared)
    (hf : ∀ i, (f.obj i).value ∈ Set.range (value D L R c align (S := S)))
    (hg : ∀ j, (g.obj j).value ∈ Set.range (value D L R c align (S := S)))
    (pins : ∀ q : Repair (frame L R K c align) D S, ∃ e,
      ∃ b : Repair (pin D L R c align q) (layout D) (scope D S) ≃ X e,
        ∀ r, ((ext e).obj (b r)).value = output D L R c align q r) :
    image f = image g ↔ ∀ e,
      Nonempty (StrictPair.Pair f (ext e) Set.univ Set.univ) ↔
        Nonempty (StrictPair.Pair g (ext e) Set.univ Set.univ) := by
  have h := detect D L R c align X (fun i => (f.obj i).value) (fun j => (g.obj j).value)
    (fun e x => ((ext e).obj x).value) hf hg (by
      intro q
      obtain ⟨e, b, hb⟩ := pins q
      exact ⟨e, pin_range D L R c align q _ b hb⟩)
  refine h.trans (forall_congr' fun e => ?_)
  rw [(strictJoin f (ext e)).nonempty_congr, (strictJoin g (ext e)).nonempty_congr]

end SHIGURE.Ariadne.Pin
