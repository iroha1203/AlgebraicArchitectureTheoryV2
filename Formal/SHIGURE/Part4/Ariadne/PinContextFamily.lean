import Formal.SHIGURE.Part4.Ariadne.PinContextActual
import Formal.SHIGURE.Part4.Ariadne.PinContextPin

/-! # The family of all actual point environments in Proposition 11.10 -/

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

include same same' L align in
/-- The smallest test family in Proposition 11.10 works literally,
without any environment realization or surjectivity assumption. -/
theorem strict_points :
    image fstRead = image sndRead ↔ ∀ q : Repair (frame L R K c align) D S,
      Nonempty (StrictPair.Pair fstRead (pinReading D L R c align q) Set.univ Set.univ) ↔
        Nonempty (StrictPair.Pair sndRead (pinReading D L R c align q) Set.univ Set.univ) :=
  strict_actual D L R c align M P Q d matchQ M' P' Q' d' matchQ' C C' same same'
    (pinReading D L R c align (S := S)) fun q => ⟨q, Equiv.refl _, fun _ => rfl⟩

end SHIGURE.Ariadne.Pin
