import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdStage

/-! # Naturality in the augmented algebra (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

variable {T U V : Tower A}

/-- The resolution of the upper algebra as a simplicial tower over A. -/
def tower (T : Tower A) : SimplicialObject (Tower A) where
  obj p := layer T (p.unop.len+1)
  map v := actLayer T v.unop.toOrderHom
  map_id _ := by apply Tower.Hom.ext <;> exact pull_id T.Q _
  map_comp f g := by
    apply Tower.Hom.ext <;>
      exact (pull_comp T.Q g.unop.toOrderHom f.unop.toOrderHom).symm

/-- Lift the upper map to a fixed stage. -/
def lift (g : T ⟶ U) (n : ℕ) : layer T n ⟶ layer U n :=
  diag { vary T.Q U.Q (RingHom.id k) g.right.toRingHom n with
    commutes' := vary_algebraMap T.Q U.Q _ _ g.right.commutes n } fun x => by
    change U.aug (pull U.Q (empty n) (vary T.Q U.Q (RingHom.id k) g.right.toRingHom n x)) =
      T.aug (pull T.Q (empty n) x)
    rw [← vary_augment T.Q U.Q _ _ g.right.commutes, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, g.over]

/-- Functorial action of a tower map on the simplicial resolution. -/
def towerMap (g : T ⟶ U) : tower T ⟶ tower U where
  app p := lift g (p.unop.len+1)
  naturality i j v := by
    apply Tower.Hom.ext <;> apply AlgHom.ext <;> intro x <;>
      exact vary_pull T.Q U.Q (RingHom.id k) g.right.toRingHom g.right.commutes
        v.unop.toOrderHom x

/-- The absolute free resolution in families of towers. -/
def resolve (A : CommAlgCat.{u} k) : Tower A ⥤ SimplicialObject (Tower A) where
  obj := tower
  map := towerMap
  map_id T := by
    apply NatTrans.ext
    funext p
    apply Tower.Hom.ext <;> apply AlgHom.ext <;> intro x <;>
      exact DFunLike.congr_fun (vary_id T.Q (p.unop.len+1)) x
  map_comp {T U V} g h := by
    apply NatTrans.ext
    funext p
    apply Tower.Hom.ext <;> apply AlgHom.ext <;> intro x <;>
      exact DFunLike.congr_fun (vary_comp T.Q U.Q V.Q (RingHom.id k) g.right.toRingHom
        (RingHom.id k) h.right.toRingHom (p.unop.len+1)).symm x

/-- Differential forms on the absolute resolution, functorial in the tower. -/
def forms (A : CommAlgCat.{u} k) : Tower A ⥤ SimplicialObject (ModuleCat.{u} A) :=
  resolve A ⋙ (Functor.whiskeringRight _ _ _).obj (Tower.absolute A)

/-- Return to forms on the original tower by evaluating the new variables. -/
def augmentation (T : Tower A) :
    (Tower.absolute A).obj (layer T 1) ⟶ (Tower.absolute A).obj T := by
  have e := (Tower.absolute A).map (edge T)
  exact e

/-- Naturality on identity towers before applying any functor. -/
theorem edge_square (g : T ⟶ U) :
    lift g 1 ≫ edge U = edge T ≫ diag (a := T.aug) (b := U.aug) g.right g.over := by
  apply Tower.Hom.ext <;> apply AlgHom.ext <;> intro x <;>
    exact (vary_augment T.Q U.Q (RingHom.id k) g.right.toRingHom g.right.commutes 1 x).symm

/-- The augmentation is compatible with every map of towers. -/
theorem edge_natural (g : T ⟶ U) :
    ((forms A).map g).app (Opposite.op (SimplexCategory.mk 0)) ≫
      augmentation U = augmentation T ≫ (Tower.absolute A).map g := by
  have h := congrArg (Tower.absolute A).map (edge_square g)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

end SHIGURE.Transitivity.Third
