import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientLaws
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportFiberPasting
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedTransportTowerPasting

/-! # Associativity on a family of strict fibers

## Implementation notes

Theorem 7.7 uses the same three successive refixes for both composites.
We paste binary squares before substituting the concrete coefficient maps.
Only the original associativity law and the binary comparison square must
be verified on the model. The transport square follows by equality induction.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared
open CategoryTheory SemanticChanges NativeFixedReduct

/-- Pasting for §7.4. Work in arbitrary categories so that the compositor's
naturality and the two refix squares can be composed before specializing to
the total categories of polynomial models.
API for rootedCoefficientAssoc in Theorem 7.7. The comparison squares
are supplied by the rooted action on the strict fiber of Setting 7.1. -/
private theorem rightPasting {A C E : Type*} [Category* A] [Category* C] [Category* E]
    (G : A ⥤ C) (H : C ⥤ E) (K : A ⥤ E) (n : NatTrans (G ⋙ H) K)
    {a b : A} {c : C} {d e k l : E}
    (r : a ⟶ b) (s : G.obj b ⟶ c) (i : G.obj a ⟶ c)
    (t : H.obj c ⟶ d) (u : d ⟶ e) (v : e ⟶ k)
    (q : K.obj b ⟶ e) (m : K.obj a ⟶ l) (p : l ⟶ k)
    (readout : i = G.map r ≫ s)
    (first : (H.map s ≫ t) ≫ u = n.app b ≫ q)
    (second : (K.map r ≫ q) ≫ v = m ≫ p) :
    (H.map i ≫ t) ≫ u ≫ v = n.app a ≫ m ≫ p := by
  calc
    _ = H.map (G.map r) ≫ ((H.map s ≫ t) ≫ u) ≫ v :=
      transportTower_rightStart H (G.map r) s t u v i readout
    _ = H.map (G.map r) ≫ (n.app b ≫ q) ≫ v :=
      congrArg (fun w => H.map (G.map r) ≫ w ≫ v) first
    _ = n.app a ≫ ((K.map r ≫ q) ≫ v) :=
      transportTower_rightNativeMiddle G H K n r q v
    _ = _ := congrArg (fun w => n.app a ≫ w) second

variable {B : Type*} [Category* B]
  {E : B → Type*} [∀ x, Category* (E x)] {D : B → Type*} [∀ x, Category* (D x)]
  (p : ∀ x, E x ⥤ D x) (d : ∀ x, D x)
  (F : ∀ {x y : B}, (y ⟶ x) → (E x ⥤ E y))
  (f : ∀ {x y : B}, (y ⟶ x) → ((p x).Fiber (d x) ⥤ (p y).Fiber (d y)))
  (T : ∀ {x y z : B} (a : y ⟶ x) (b : z ⟶ y), F a ⋙ F b ≅ F (b ≫ a))
  (t : ∀ {x y z : B} (a : y ⟶ x) (b : z ⟶ y), f a ⋙ f b ≅ f (b ≫ a))
  (r : ∀ {x y : B} (a : y ⟶ x),
    Functor.Fiber.fiberInclusion ⋙ F a ≅ f a ⋙ Functor.Fiber.fiberInclusion)

/-- A binary comparison square at each object determines all three-stage paths.
API for rootedCoefficientAssoc in Theorem 7.7. The comparison squares
are supplied by the rooted action on the strict fiber of Setting 7.1. -/
theorem associativityOfCoefficientSquares
    (square : ∀ {x y z : B} (a : y ⟶ x) (b : z ⟶ y) (A : (p x).Fiber (d x)),
      ((F b).map ((r a).hom.app A) ≫ (r b).hom.app ((f a).obj A)) ≫
        ((t a b).hom.app A).val = (T a b).hom.app A.val ≫ (r (b ≫ a)).hom.app A)
    (native : ∀ {x y z w : B} (a : y ⟶ x) (b : z ⟶ y) (c : w ⟶ z) (A : E x),
      (F c).map ((T a b).hom.app A) ≫ (T (b ≫ a) c).hom.app A =
        (T b c).hom.app ((F a).obj A) ≫ (T a (c ≫ b)).hom.app A ≫
          eqToHom (congrArg (fun u : w ⟶ x => (F u).obj A) (Category.assoc c b a)))
    {x y z w : B} (a : y ⟶ x) (b : z ⟶ y) (c : w ⟶ z) (A : (p x).Fiber (d x)) :
    CoeffAssoc (fun i => (p i).Fiber (d i)) (@f) (@t) a b c A := by
  unfold CoeffAssoc
  let Y := (f a).obj A
  let Z := (f b).obj Y
  let Z' := (f (b ≫ a)).obj A
  let i := Functor.isoWhiskerRight (r a) (F b) ≪≫ Functor.isoWhiskerLeft (f a) (r b)
  refine transportFiberPasting (p := p x) (q := p z) (s := p w)
    (a := d x) (b := d z) (c := d w) A (t a b) (t (b ≫ a) c) (t b c) (t a (c ≫ b))
    (T a b) (T (b ≫ a) c) (T b c) (T a (c ≫ b)) i (r c) (r (c ≫ b ≫ a))
    (r ((c ≫ b) ≫ a)) (eqToHom (congrArg (fun u : w ⟶ x => (f u).obj A)
      (Category.assoc c b a).symm)) (congrArg (fun u : w ⟶ x => (F u).obj A.val)
      (Category.assoc c b a)) ?_ ?_ ?_ (native a b c A.val)
  · exact transportTower_leftPasting (F c) (i.hom.app A) ((t a b).hom.app A).val
      ((T a b).hom.app A.val) ((r (b ≫ a)).hom.app A) ((r c).hom.app Z) ((r c).hom.app Z')
      ((f c).map ((t a b).hom.app A)).val ((t (b ≫ a) c).hom.app A).val
      ((T (b ≫ a) c).hom.app A.val) ((r (c ≫ b ≫ a)).hom.app A)
      (square a b A) ((r c).hom.naturality ((t a b).hom.app A)) (square (b ≫ a) c A)
  · exact rightPasting (F b) (F c) (F (c ≫ b)) (T b c).hom
      (a := (F a).obj A.val) (b := Y.val) (c := Z.val)
      ((r a).hom.app A) ((r b).hom.app Y) (i.hom.app A) ((r c).hom.app Z)
      ((t b c).hom.app Y).val ((t a (c ≫ b)).hom.app A).val ((r (c ≫ b)).hom.app Y)
      ((T a (c ≫ b)).hom.app A.val) ((r ((c ≫ b) ≫ a)).hom.app A)
      rfl (square b c Y) (square a (c ≫ b) A)
  · have hs : ∀ {u v : w ⟶ x} (e : u = v),
        (r u).hom.app A ≫ (eqToHom (congrArg (fun m => (f m).obj A) e)).val =
          eqToHom (congrArg (fun m => (F m).obj A.val) e) ≫ (r v).hom.app A := by
      intro u v e
      cases e
      simp only [eqToHom_refl, Category.id_comp]
      change _ ≫ 𝟙 _ = _
      exact Category.comp_id _
    exact hs (Category.assoc c b a).symm

end SHIGURE.PolynomialRealizations.FixedShared
