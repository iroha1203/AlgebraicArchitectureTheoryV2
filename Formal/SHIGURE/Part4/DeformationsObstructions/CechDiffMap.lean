import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffComplex

/-! # Naturality of the ordered Čech differential in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

variable {M} {N : Coeff.{u,v,w} U} (φ : M ⟶ N)

/-- Apply a coefficient transformation at every intersection separately. -/
def act (i : ℕ) : Cochains M i →+ Cochains N i where
  toFun x s := φ.app (op (overlap U s)) (x s)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- Naturality on a single inclusion gives compatibility at each face. -/
theorem component_act (x : Cochains M n) (s : Simplex I (n+1)) (i : Fin (n+2)) :
    component N s i (act φ n x) = φ.app (op (overlap U s)) (component M s i x) :=
  ConcreteCategory.congr_hom (φ.naturality (homOfLE (face_le U s i)).op).symm (x (face s i))

/-- The alternating sums commute with every coefficient transformation. -/
theorem delta_act (x : Cochains M n) : delta N n (act φ n x) = act φ (n+1) (delta M n x) := by
  funext s
  change delta N n _ s = φ.app (op (overlap U s)) (delta M n x s)
  rw [delta_apply,delta_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,component_act]

/-- The induced map of the actual cochain complexes. -/
def comparison : complex M ⟶ complex N where
  f i := AddCommGrpCat.ofHom (act φ i)
  comm' i j e := by
    obtain rfl : i + 1 = j := e
    rw [complex_d,complex_d]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext (delta_act φ))

end SHIGURE.Cech
