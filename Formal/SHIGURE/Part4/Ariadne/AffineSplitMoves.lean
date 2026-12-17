import Formal.SHIGURE.Part4.Ariadne.AffineSplitLabels
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairLabels

/-! # All affine repairs and reidentifications after subdivision in Theorem 11.13

## Implementation notes

Keep the kernel at the inserted point in the categorical product of
Theorem 11.12. Its first correction gives a vector via `midLabel`.
Forgetting that coordinate would lose the displacement needed to
reconstruct the middle component of a reidentification.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory Subdivision
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
  (e : Edge V) (f g : A ≃ᵃ[k] A) (comp : g * f = R e)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ i, (word R (K.left i)).linear = (word R (K.right i)).linear)
  (D : Layout K) (h : e ∈ D.always) (S : Set D.Candidate)

local notation "splitEdge" => factor L R e f g comp
local notation "oldFrame" => frame L R K c align
local notation "newRepairs" =>
  Repair (Factor.frame (factor L R e f g comp) (frame L R K c align)) (layout e D) (scope e D h S)

/-- Theorem 11.13. Splitting an always allowed reference edge gives
the product of Theorem 11.12 for every choice of permissions. -/
def splitIso :
    Cat.of newRepairs ≅ Cat.of (Repair oldFrame D S × Codiscrete (splitEdge).Mid) :=
  (splitEdge).pairIso D h S oldFrame

/-- Theorem 11.13. Each old repair has one expansion for every
vector in the original space, including the zero vector. -/
def splitObjects : newRepairs ≃ Repair oldFrame D S × A :=
  ((splitEdge).repairPair D h S oldFrame).trans
    (Equiv.prodCongr (Equiv.refl _) (codiscreteEquiv.trans (midLabel L R e f g comp).toEquiv))

/-- The free vector in `splitObjects` reads the actual first correction. -/
theorem splitObjects_snd (X : newRepairs) :
    (splitObjects L R e f g comp K c align D h S X).2 =
      midLabel L R e f g comp (X.coord (first e)) := rfl

local notation "contract" => splitObjects L R e f g comp K c align D h S

/-- Theorem 11.13. Every old reidentification lifts uniquely between
the specified expansions, even for distinct first corrections. -/
def oldHom (X Y : newRepairs) :
    (X ⟶ Y) ≃ ((contract X).1 ⟶ (contract Y).1) :=
  (splitEdge).oldHom D h S oldFrame X Y

variable {X Y : Repair (Factor.frame (factor L R e f g comp) (frame L R K c align))
  (layout e D) (scope e D h S)}

/-- On old vertices `oldHom` preserves the actual vertical automorphisms. -/
theorem oldHom_app (b : X ⟶ Y) (x : V) :
    (oldHom L R e f g comp K c align D h S X Y b).app x = b.app (Node.old x) :=
  (splitEdge).oldHom_app D h S oldFrame b x

/-- Theorem 11.13. Compute the new vertex label from the change of
the first correction and the source label of the contracted arrow. -/
theorem middle_label (b : X ⟶ Y) :
    midLabel L R e f g comp (b.vertex Node.mid) =
      (contract Y).2 - (contract X).2 +
        f.linear (label L R e.1 ((oldHom L R e f g comp K c align D h S X Y b).vertex e.1)) := by
  rw [(splitEdge).middle_label D h S oldFrame b, map_add, map_sub]
  exact congrArg (fun a => (contract Y).2 - (contract X).2 + a)
    (left_label L R e f g comp (b.vertex (Node.old e.1)))

end SHIGURE.Ariadne.AffineTower
