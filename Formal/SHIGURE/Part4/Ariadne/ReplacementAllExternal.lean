import Formal.SHIGURE.Part4.Ariadne.ReplacementAllData

/-! # Preservation of the actual external object and all its arrows -/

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

local notation "E₀" => change L H S U W c β z F G hF hG η ε hη hε fz gz

/-- Applying the equivalence does not change the repair seen by the exterior. -/
theorem outside (a : Repair H L S) :
    ((E₀).functor.obj a).right = LocalRepair.ofGlobal ((relax L H S).obj a) W := rfl

/-- In particular every original external operation is retained. -/
theorem outside_op (a : Repair H L S) (d : W.edges) :
    ((E₀).functor.obj a).right.op d.val = a.op d.val :=
  LocalRepair.ofGlobal_op ((relax L H S).obj a) W d

/-- On reidentifications this comparison is the original vertex restriction. -/
theorem outside_app {a b : Repair H L S} (f : a ⟶ b) (x : W.vertices) :
    (StrictPair.right ((E₀).functor.map f)).app x = f.app x.val := rfl

/-- For any given global external presentation the inverse also leaves
its restriction unchanged, as an equality of actual repairs. -/
theorem inverse_outside (q : Changed L H S U W β z) :
    LocalRepair.ofGlobal ((relax L H S).obj ((E₀).inverse.obj q)) W = q.right := by
  let y : Pairs L H S U W :=
    (StrictPair.equivalence F G hF hG η ε hη hε (values L H U) z fz gz
      (Patch.restrict H L.P (U.inter_right W)) (values L H W) S S).inverse.obj q
  exact congrArg StrictPair.Pair.right (back_eq _ (objects L H S U W c) y)

end SHIGURE.Ariadne.Replacement
