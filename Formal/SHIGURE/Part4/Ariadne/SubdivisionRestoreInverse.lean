import Formal.SHIGURE.Part4.Ariadne.SubdivisionRestoreData

/-! # The product isomorphism for generated representations in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Assembly
universe o l
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (F : Factor R e)
  (C : J → Chart k L H)
  (pC : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cC : Closed.Covers (fun i => (C i).U))
  (N : J → Chart k (layout e L) (F.frame H))
  (pN : ∀ i j, j ≠ i → (N j).U.edges ⊆ (N i).O)
  (cN : Closed.Covers (fun i => (N i).U))
  (h : e ∈ L.always) (S : Set L.Candidate)

/-- Recovering the old family after unpacking returns the actual
contraction and the unchanged first correction, on objects and arrows. -/
theorem unpack_recover :
    F.unpack C pC N pN cN h S ⋙ (Unify.recover C pC cC S).prod (𝟭 _) =
      Unify.recover N pN cN (scope e L h S) ⋙ F.pairForward L h S H := by
  rw [unpack, Functor.assoc, Functor.assoc,
    prod_cancel (Unify.coordinates_recover C pC cC S), Functor.comp_id]

/-- The reconstructed operations and reidentifications are exactly
those obtained by expanding the recovered old repairs. -/
theorem repack_recover :
    F.repack C pC cC N pN h S ⋙ Unify.recover N pN cN (scope e L h S) =
      (Unify.recover C pC cC S).prod (𝟭 _) ⋙ F.pairBackward L h S H := by
  rw [repack, Functor.assoc, Functor.assoc, Unify.coordinates_recover, Functor.comp_id]

/-- All private coordinates of the subdivided family are recovered. -/
theorem unpack_repack :
    F.unpack C pC N pN cN h S ⋙ F.repack C pC cC N pN h S = 𝟭 _ := by
  rw [repack, ← Functor.assoc, F.unpack_recover, Functor.assoc,
    ← Functor.assoc (F.pairForward L h S H), F.forward_backward,
    Functor.id_comp, Unify.recover_coordinates]

/-- All old coordinates, their arrows and the extra parameter are recovered. -/
theorem repack_unpack :
    F.repack C pC cC N pN h S ⋙ F.unpack C pC N pN cN h S = 𝟭 _ := by
  rw [unpack, ← Functor.assoc, F.repack_recover, Functor.assoc,
    ← Functor.assoc (F.pairBackward L h S H), F.backward_forward,
    Functor.id_comp, prod_cancel (Unify.recover_coordinates C pC cC S)]

/-- Theorem 11.12 applied to the actual generated groupoids (11.8). -/
def generatedIso :
    Cat.of (Glue N (scope e L h S)) ≅ Cat.of (Glue C S × Codiscrete F.Mid) where
  hom := (F.unpack C pC N pN cN h S).toCatHom
  inv := (F.repack C pC cC N pN h S).toCatHom
  hom_inv_id := congrArg CategoryTheory.Functor.toCatHom (F.unpack_repack C pC cC N pN cN h S)
  inv_hom_id := congrArg CategoryTheory.Functor.toCatHom (F.repack_unpack C pC cC N pN cN h S)

end Factor

end SHIGURE.Ariadne.Subdivision
