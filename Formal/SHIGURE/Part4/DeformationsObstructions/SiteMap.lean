import Formal.SHIGURE.Part4.DeformationsObstructions.SiteEntries

/-! # Applying a coefficient map to (12.7) -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}

variable (f : M ⟶ E)

/-- Apply a coefficient map to each product section. -/
def act (n : ℕ) : Cochains N M n →+ Cochains N E n where
  toFun x s := f.app (op (N.obj s).left) (x s)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- Naturality on a projection identifies each summand. -/
theorem component_act (x : Cochains N M n) (s : Fin (n+2) → I) (i : Fin (n+2)) :
    component N E s i (act N f n x) =
      f.app (op (N.obj s).left) (component N M s i x) :=
  ConcreteCategory.congr_hom (f.naturality (N.omitAt s i).left.op).symm (x (face s i))

/-- The map on sections commutes with all differentials. -/
theorem delta_act (x : Cochains N M n) :
    delta N E n (act N f n x) = act N f (n+1) (delta N M n x) := by
  funext s
  change delta N E n _ s = f.app (op (N.obj s).left) (delta N M n x s)
  rw [delta_apply,delta_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,component_act]

/-- Apply the coefficient map on each original domain. -/
def push : Entries (U := U) M →+ Entries (U := U) E where
  toFun x i := f.app (op (U i).left) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- Encoding commutes with applying the coefficient map. -/
theorem encode_push (x : Entries (U := U) M) :
    encode N E (push f x) = act N f 0 (encode N M x) :=
  funext fun s => ConcreteCategory.congr_hom (f.naturality (N.proj s 0).left.op).symm (x (s 0))

end SHIGURE.SiteCech
