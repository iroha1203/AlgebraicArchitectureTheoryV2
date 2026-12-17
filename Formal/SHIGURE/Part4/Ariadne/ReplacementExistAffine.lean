import Formal.SHIGURE.Part4.Ariadne.ReplacementExistData
import Formal.SHIGURE.Part4.Ariadne.PinContextDetect

/-! # Point detection for the internal relations of Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)
  (c : Closed.Covers (Mayer.pieces U W))
universe u' v' w' t' i' j' m' n' s' r' a b
variable {V' : Type u'} [Quiver.{v'} V'] {E' : Type w'} [Category.{t'} E']
  {B' : Type i'} [Category.{j'} B'] {D' : Type m'} [Category.{n'} D']
  {p' : E' ⥤ B'} {q' : B' ⥤ D'} {X' : V' → E'} {K' : Cells.{u',v',s',r'} V'}
  (L' : Layout K') {R' : Selection p' q' X'} (H' : Frame K' R') (S' : Set L'.Candidate)
  (U' W' : Closed K') (c' : Closed.Covers (Mayer.pieces U' W'))
universe o l h y
open AffineTower
variable {Z : Type o} [Quiver.{l} Z] {J : Cells Z} (M : Layout J)
  {k : Type h} [Field k] {A : Type y} [AddCommGroup A] [Module k A]
  (P Q : Edge Z → (A ≃ᵃ[k] A)) (d : J.F → A)
  (align : ∀ z, (word Q (J.left z)).linear = (word Q (J.right z)).linear)
  {σ : Set M.Candidate}
  (f : LocalRepair H L.P (U.inter W) → Edge Z → A)
  (g : LocalRepair H' L'.P (U'.inter W') → Edge Z → A)
local notation "first" => inside L H S U W f
local notation "second" => inside L' H' S' U' W' g
local notation "shared" => Pin.value M P Q d align (S := σ)

/-- Test the two actual internal pieces under their own permission sets.
The shared values belong to the declared affine region. External tests
may be arbitrary provided they include the actual point environments
of Proposition 11.10, or presentations with those same images. -/
theorem affine {E₀ : Type*} {Y : E₀ → Type*} (ext : ∀ i, Y i → Edge Z → A)
    (hf : ∀ x, first x ∈ Set.range shared)
    (hg : ∀ y, second y ∈ Set.range shared)
    (pins : ∀ q : Repair (frame P Q J d align) M σ, ∃ i,
      Set.range (ext i) = Set.range (Pin.output M P Q d align q)) :
    Set.range first = Set.range second ↔ ∀ i,
      (Set.range first ∩ Set.range (ext i)).Nonempty ↔
      (Set.range second ∩ Set.range (ext i)).Nonempty := by
  refine (Pin.detect M P Q d align Y first second ext hf hg pins).trans ?_
  exact forall_congr' fun i => iff_congr (Pin.join_iff first (ext i))
    (Pin.join_iff second (ext i))

/-- In particular every point is tested by the actual groupoid of repairs
of its enlarged presentation, including the new forbidden parallel edges. -/
theorem affine_points
    (hf : ∀ x, first x ∈ Set.range shared)
    (hg : ∀ y, second y ∈ Set.range shared) :
    Set.range first = Set.range second ↔ ∀ q : Repair (frame P Q J d align) M σ,
      (Set.range first ∩ Set.range (Pin.output M P Q d align q)).Nonempty ↔
      (Set.range second ∩ Set.range (Pin.output M P Q d align q)).Nonempty :=
  affine L H S U W L' H' S' U' W' M P Q d align f g
    (Pin.output M P Q d align (S := σ)) hf hg fun q => ⟨q,rfl⟩

end SHIGURE.Ariadne.Replacement
