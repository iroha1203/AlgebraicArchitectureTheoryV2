import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSections

/-! # Restriction and evaluation of locally constant functions (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}

/-- Evaluation at a point as a ring map. -/
def eval (x : A) : (sections R).obj (op A) →+* R where
  toFun f := value f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Evaluate a restriction at the same point. -/
theorem eval_map (i : B ⟶ A) (f : (sections R).obj (op A)) (x : B) :
    eval x ((sections R).map i.op f) = eval (⟨x.val,i.le x.property⟩ : A) f := rfl

/-- Evaluation of constants. -/
theorem eval_const (x : A) (r : R) : eval x (const A r) = r := rfl

/-- A section on a preconnected open has a single value. -/
theorem same (h : _root_.IsPreconnected (A : Set Point))
    (f : (sections R).obj (op A)) (x y : A) : eval x f = eval y f :=
  (isPreconnected_iff_preconnectedSpace.mp h).constant
    ((IsLocallyConstant.iff_continuous _).mp (locally f))

/-- The coordinates on a connected open can be chosen by evaluation at any point. -/
def onConnected (h : _root_.IsPreconnected (A : Set Point)) (x : A) :
    (sections R).obj (op A) ≃+* R :=
  RingEquiv.ofRingHom (eval x) (const A) (RingHom.ext fun _ => rfl)
    (RingHom.ext fun f => ext fun y => same h f x y)

/-- In these coordinates all restriction maps between connected opens are the identity. -/
theorem restrict_connected (i : B ⟶ A)
    (a : _root_.IsPreconnected (A : Set Point)) (b : _root_.IsPreconnected (B : Set Point))
    (x : A) (y : B) (f : (sections R).obj (op A)) :
    onConnected b y ((sections R).map i.op f) = onConnected a x f :=
  same a f (⟨y.val,i.le y.property⟩ : A) x

end SHIGURE.Triangle
