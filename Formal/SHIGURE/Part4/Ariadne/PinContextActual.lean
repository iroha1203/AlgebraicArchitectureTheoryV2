import Formal.SHIGURE.Part4.Ariadne.PinContextRestrict
import Formal.SHIGURE.Part4.Ariadne.PinContextStrictTest

/-! # Two affine regions with different internal names in Proposition 11.10 -/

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
variable {Y : Type i} [Quiver.{j} Y] {T : Cells Y}
  (M : Layout T) (P Q : Edge Y → (A ≃ᵃ[k] A)) (d : T.F → A)
  (matchQ : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)
variable {Y' : Type*} [Quiver Y'] {T' : Cells Y'}
  (M' : Layout T') (P' Q' : Edge Y' → (A ≃ᵃ[k] A)) (d' : T'.F → A)
  (matchQ' : ∀ f, (word Q' (T'.left f)).linear = (word Q' (T'.right f)).linear)
  (C : Region D R c M Q d) (C' : Region D R c M' Q' d')
  {U : Set M.Candidate} {U' : Set M'.Candidate}
  (same : ∀ e : D.Candidate, candidateName D R c M Q d C e ∈ U ↔ e ∈ S)
  (same' : ∀ e : D.Candidate, candidateName D R c M' Q' d' C' e ∈ U' ↔ e ∈ S)
local notation "Shared" => Expose.Reading (Edge V → A) (V → Vertical (linear k A) (point k A))
local notation "fstRead" => reading M P Q d matchQ U (link C.map) C.map.obj
local notation "sndRead" => reading M' P' Q' d' matchQ' U' (link C'.map) C'.map.obj

include same same' in
/-- Proposition 11.10. Only the shared candidate permissions
must agree. Every test is the actual strict pullback of groupoids. -/
theorem strict_actual {E : Type*} {X : E → Type*} [∀ e, Groupoid (X e)]
    (ext : ∀ e, X e ⥤ Shared)
    (pins : ∀ q : Repair (frame L R K c align) D S, ∃ e,
      ∃ b : Repair (pin D L R c align q) (layout D) (scope D S) ≃ X e,
        ∀ r, ((ext e).obj (b r)).value = output D L R c align q r) :
    image fstRead = image sndRead ↔ ∀ e,
      Nonempty (StrictPair.Pair fstRead (ext e) Set.univ Set.univ) ↔
        Nonempty (StrictPair.Pair sndRead (ext e) Set.univ Set.univ) :=
  strict_test D L R c align _ _ ext
    (shared_value D L R c align M P Q d matchQ C same)
    (shared_value D L R c align M' P' Q' d' matchQ' C' same') pins

end SHIGURE.Ariadne.Pin
