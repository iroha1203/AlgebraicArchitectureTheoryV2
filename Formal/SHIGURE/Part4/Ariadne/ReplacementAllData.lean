import Formal.SHIGURE.Part4.Ariadne.ReplacementPairIso

/-! # Strict replacement with the original external presentation -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe a b u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)
  (c : Closed.Covers (Mayer.pieces U W))
  {J : Type a} [Groupoid.{b} J]
  (β : J ⥤ LocalRepair H L.P (U.inter W))
  (z : ∀ d : L.Candidate, J → R.A d.val.2.1)

/-- Keep the actual external repair groupoid and its restriction, with
the new internal groupoid read in the same shared coordinates. -/
abbrev Changed :=
  StrictPair.Pair β (Patch.restrict H L.P (U.inter_right W))
    (StrictPair.allowed z S) (StrictPair.allowed (values L H W) S)

variable (F : LocalRepair H L.P U ⥤ J) (G : J ⥤ LocalRepair H L.P U)
  (hF : F ⋙ β = Patch.restrict H L.P (U.inter_left W))
  (hG : G ⋙ Patch.restrict H L.P (U.inter_left W) = β)
  (η : 𝟭 _ ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 _)
  (hη : ∀ x, (Patch.restrict H L.P (U.inter_left W)).map (η.hom.app x) =
    eqToHom ((CategoryTheory.Functor.congr_obj hG (F.obj x)).trans
      (CategoryTheory.Functor.congr_obj hF x)).symm)
  (hε : ∀ x, β.map (ε.hom.app x) =
    eqToHom ((CategoryTheory.Functor.congr_obj hF (G.obj x)).trans
      (CategoryTheory.Functor.congr_obj hG x)))
  (fz : ∀ d x, z d (F.obj x) = values L H U d x)
  (gz : ∀ d x, values L H U d (G.obj x) = z d x)

/-- Apply Theorem 11.9 after strict gluing. The choice of external piece
is arbitrary and no extension along the overlap is required. -/
def change : Repair H L S ≌ Changed L H S U W β z :=
  (Cat.equivOfIso (gluing L H S U W c)).trans
    (StrictPair.equivalence F G hF hG η ε hη hε (values L H U) z fz gz
      (Patch.restrict H L.P (U.inter_right W)) (values L H W) S S)

end SHIGURE.Ariadne.Replacement
