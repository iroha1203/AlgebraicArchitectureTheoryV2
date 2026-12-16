import Formal.SHIGURE.Part4.Ariadne.ReassembleData

/-! # Recovering reidentifications of an intermediate region in Theorem 11.7

## Implementation notes

Applying `Chart.get.map` directly would require transporting both endpoints
along the object recovery equalities. The action equation (11.10) gives a
comparison at the original endpoints with the same vertical components.
Strict agreement on shared vertices then gives a unique arrow on the parent.
-/

noncomputable section
namespace SHIGURE.Ariadne.Reassemble
open Assembly Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l} {W : Closed K}

/-- Read the label of a child arrow as a comparison between the given repairs. -/
private def readArrow (D : Chart k L H) (A B : LocalRepair H L.P D.U)
    (f : D.put.obj A ⟶ D.put.obj B) : A ⟶ B :=
  (Space.comparisons k D.lin A B).symm ⟨label f,
    (encode_move k D.lin L D.O D.U H D.fixed D.lift A B (label f)).mp (target f)⟩

variable (C : J → Chart k L H)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (c : Closed.union (fun i => (C i).U) = W) (S : Set L.Candidate)

/-- Child coordinates detect every vertex of a parent comparison. -/
private theorem children_injective {A B : Regional.Scoped H L W S} :
    Function.Injective ((children C outside c S).map (X := A) (Y := B)) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply Regional.hom_ext_of_restrict _ c
  intro i
  apply Fiber.vertex_ext
  exact congrArg (fun t : family C outside c A ⟶ family C outside c B => label (t.part i)) h

/-- Every strictly matching family of comparisons lifts with its full vertex labels. -/
private theorem children_surjective {A B : Regional.Scoped H L W S} :
    Function.Surjective ((children C outside c S).map (X := A) (Y := B)) := by
  intro f
  let g := fun i => readArrow (C i) (A.obj.restrict (Regional.inside _ c i))
    (B.obj.restrict (Regional.inside _ c i)) (f.part i)
  obtain ⟨d, hd, _⟩ := Regional.existsUnique_restrictHom _ c (A := A.obj) g
    ((match_iff C (a := family C outside c A) (b := family C outside c B) f.part).mp f.agree)
  refine ⟨ObjectProperty.homMk d, Assembly.Arrow.ext fun i => ?_⟩
  change (C i).put.map (Patch.restrictHom (Regional.inside _ c i) d) = f.part i
  rw [hd i]
  exact Fiber.hom_ext (Subtype.ext rfl)

/-- Theorem 11.7, step 4. At each scope the child family recovers all
reidentifications of the intermediate region, including automorphisms. -/
def children_fullyFaithful : (children C outside c S).FullyFaithful := by
  letI : (children C outside c S).Full := ⟨fun {_ _} => children_surjective C outside c S⟩
  letI : (children C outside c S).Faithful := ⟨fun {_ _} => children_injective C outside c S⟩
  exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

end SHIGURE.Ariadne.Reassemble
