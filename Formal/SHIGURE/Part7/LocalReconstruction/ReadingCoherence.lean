import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons

/-! # Transporting both unit laws and the three-stage law of Theorem 22.2a

## Implementation notes

The scalar comparisons are natural isomorphisms with specified endpoints.
A vertical composite cancels the intermediate endpoint transport. For
horizontal composition use the two inverse functors at the intermediate
category. This identifies both paths in the local diagram with transports
of the two original paths. Faithfulness gives reflection as well as
preservation. Checking the equations on native components suffices, so a
model calculation at a tensor generator can be used after extensionality.
Equality on the objects of the coefficient functors alone would give no
such comparison of the maps.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.ReadingTransport

open CategoryTheory

variable {C D E A L M N B : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} A]
    [Category.{v} L] [Category.{v} M] [Category.{v} N] [Category.{v} B]
    (e : Cat.of C ≅ Cat.of L) (d : Cat.of D ≅ Cat.of M)
    (b : Cat.of E ≅ Cat.of N) (a : Cat.of A ≅ Cat.of B)

section Vertical

variable {F G H : C ⥤ D} {U V W : L ⥤ M}

/-- Only the endpoint types change when a comparison is placed at the
prescribed local functors. -/
private theorem compare_cell (α : F ≅ G) (h : U = transport e d F)
    (k : V = transport e d G) : HEq (compare e d α h k) (cell e d α) := by
  subst U V
  simp only [compare_rfl, heq_eq_eq]

/-- Comparing native components is necessary and sufficient for equality
of local transformations, with arbitrary common endpoint identifications. -/
theorem compare_eq (α β : F ≅ G) (h : U = transport e d F) (k : V = transport e d G) :
    (compare e d α h k).hom = (compare e d β h k).hom ↔
      ∀ X, α.hom.app X = β.hom.app X := by
  constructor
  · intro q
    have eq : compare e d α h k = compare e d β h k := Iso.ext q
    have t : cell e d α = cell e d β := eq_of_heq
      ((compare_cell e d α h k).symm.trans ((heq_of_eq eq).trans (compare_cell e d β h k)))
    obtain rfl := cell_injective e d t
    exact fun _ => rfl
  · intro q
    have t : α = β := Iso.ext (NatTrans.ext (funext q))
    rw [t]

/-- Chaining two prescribed comparisons agrees with transporting the composite. -/
theorem compare_trans (α : F ≅ G) (β : G ≅ H) (h : U = transport e d F)
    (k : V = transport e d G) (l : W = transport e d H) :
    compare e d α h k ≪≫ compare e d β k l = compare e d (α ≪≫ β) h l := by
  subst U V W
  simp only [compare_rfl, cell_trans]

end Vertical

/-- A comparison followed by a further scalar extension or restriction
is the comparison obtained from the native right whiskering. -/
theorem compare_right {F G : C ⥤ D} {U V : L ⥤ M} (α : F ≅ G)
    (h : U = transport e d F) (k : V = transport e d G) (H : D ⥤ E) :
    Functor.isoWhiskerRight (compare e d α h k) (transport d b H) =
      compare e b (Functor.isoWhiskerRight α H)
        ((congrArg (· ⋙ transport d b H) h).trans (transport_comp e d b F H))
        ((congrArg (· ⋙ transport d b H) k).trans (transport_comp e d b G H)) := by
  apply eq_of_heq
  refine HEq.trans ?_ (compare_cell e b _ _ _).symm
  subst U V
  simp only [compare_rfl]
  change HEq (Functor.isoWhiskerLeft e.inv.toFunctor (Functor.isoWhiskerRight α
    ((d.hom.toFunctor ⋙ d.inv.toFunctor) ⋙ H ⋙ b.hom.toFunctor))) _
  rw [forward]
  rfl

/-- A comparison after an earlier change is the transport of the native
left whiskering. This also applies to restriction of declarations. -/
theorem compare_left (F : C ⥤ D) {G H : D ⥤ E} {U V : M ⥤ N} (α : G ≅ H)
    (h : U = transport d b G) (k : V = transport d b H) :
    Functor.isoWhiskerLeft (transport e d F) (compare d b α h k) =
      compare e b (Functor.isoWhiskerLeft F α)
        ((congrArg (transport e d F ⋙ ·) h).trans (transport_comp e d b F G))
        ((congrArg (transport e d F ⋙ ·) k).trans (transport_comp e d b F H)) := by
  apply eq_of_heq
  refine HEq.trans ?_ (compare_cell e b _ _ _).symm
  subst U V
  simp only [compare_rfl]
  change HEq (Functor.isoWhiskerLeft
    ((e.inv.toFunctor ⋙ F) ⋙ d.hom.toFunctor ⋙ d.inv.toFunctor)
    (Functor.isoWhiskerRight α b.hom.toFunctor)) _
  rw [forward]
  rfl

/-- The unit at the first leg of a coefficient tower is coherent on tables
exactly when its native component is scalar extension of the original unit. -/
theorem unit_first {I : C ⥤ C} {F : C ⥤ D} (ι : I ≅ 𝟭 C) (α : I ⋙ F ≅ F) :
    (composition e e d (F := I) (G := F) α).hom =
        Functor.whiskerRight (unit e ι).hom (transport e d F) ≫
          (Functor.leftUnitor (transport e d F)).hom ↔
      ∀ X, α.hom.app X = F.map (ι.hom.app X) := by
  have q : Functor.whiskerRight (unit e ι).hom (transport e d F) ≫
      (Functor.leftUnitor (transport e d F)).hom =
      (Functor.isoWhiskerRight (unit e ι) (transport e d F)).hom := by
    apply NatTrans.ext
    funext X
    exact Category.comp_id _
  rw [q]
  rw [unit_compare, composition_compare]
  rw [compare_right]
  exact compare_eq e d α (Functor.isoWhiskerRight ι F) _ _

/-- The second unit is the unit at the changed object in both presentations. -/
theorem unit_second {F : C ⥤ D} {I : D ⥤ D} (ι : I ≅ 𝟭 D) (α : F ⋙ I ≅ F) :
    (composition e d d (F := F) (G := I) α).hom =
        Functor.whiskerLeft (transport e d F) (unit d ι).hom ≫
          (Functor.rightUnitor (transport e d F)).hom ↔
      ∀ X, α.hom.app X = ι.hom.app (F.obj X) := by
  have q : Functor.whiskerLeft (transport e d F) (unit d ι).hom ≫
      (Functor.rightUnitor (transport e d F)).hom =
      (Functor.isoWhiskerLeft (transport e d F) (unit d ι)).hom := by
    apply NatTrans.ext
    funext X
    exact Category.comp_id _
  rw [q]
  rw [unit_compare, composition_compare]
  rw [compare_left]
  exact compare_eq e d α (Functor.isoWhiskerLeft F ι) _ _

/-- Theorem 22.2a for three composable coefficient maps. Combining the
first pair and then the last map gives the other bracketing on local
tables if and only if the corresponding native components agree on every
model. The four isomorphisms can also be comparisons of restrictions. -/
theorem tower_three {F : C ⥤ D} {G : D ⥤ E} {H : E ⥤ A}
    {P : C ⥤ E} {Q : D ⥤ A} {T : C ⥤ A}
    (α : F ⋙ G ≅ P) (β : P ⋙ H ≅ T) (γ : G ⋙ H ≅ Q) (δ : F ⋙ Q ≅ T) :
    Functor.whiskerRight (composition e d b (F := F) (G := G) α).hom (transport b a H) ≫
        (composition e b a (F := P) (G := H) β).hom =
      (Functor.associator (transport e d F) (transport d b G) (transport b a H)).hom ≫
        Functor.whiskerLeft (transport e d F) (composition d b a (F := G) (G := H) γ).hom ≫
          (composition e d a (F := F) (G := Q) δ).hom ↔
    ∀ X, H.map (α.hom.app X) ≫ β.hom.app X = γ.hom.app (F.obj X) ≫ δ.hom.app X := by
  let x := composition e d b (F := F) (G := G) α
  let y := composition e b a (F := P) (G := H) β
  let z := composition d b a (F := G) (G := H) γ
  let t := composition e d a (F := F) (G := Q) δ
  have q : (Functor.associator (transport e d F) (transport d b G) (transport b a H)).hom ≫
      Functor.whiskerLeft (transport e d F) z.hom ≫ t.hom =
      (Functor.isoWhiskerLeft (transport e d F) z ≪≫ t).hom := by
    apply NatTrans.ext
    funext X
    exact Category.id_comp _
  rw [q]
  change (Functor.isoWhiskerRight x (transport b a H) ≪≫ y).hom =
    (Functor.isoWhiskerLeft (transport e d F) z ≪≫ t).hom ↔ _
  simp only [x, y, z, t, composition_compare]
  rw [compare_right, compare_left, compare_trans, compare_trans]
  exact compare_eq e a (Functor.isoWhiskerRight α H ≪≫ β)
    (Functor.isoWhiskerLeft F γ ≪≫ δ) _ _

end SHIGURE.Reconstruction.ReadingTransport
