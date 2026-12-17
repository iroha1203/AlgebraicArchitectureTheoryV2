import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffMap

/-! # Cohomology of a coefficient comparison in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

open Ariadne.Recovery HomologicalComplex
variable {M} {N : Coeff.{u,v,w} U} (φ : M ⟶ N)

/-- Send closed families to closed families. -/
def closed (i : ℕ) : (delta M i).ker →+ (delta N i).ker :=
  ((act φ i).comp (delta M i).ker.subtype).codRestrict _ fun x => by
    change delta N i (act φ i x.val) = 0
    rw [delta_act,show delta M i x.val = 0 from x.property,map_zero]

/-- Taking classes commutes with applying the coefficient transformation. -/
theorem classOf_map (x : (delta M n).ker) :
    homologyMap (comparison φ) n (classOf M n x) = classOf N n (closed φ n x) :=
  project_map (comparison φ) n (cycles M n x)

/-- A coefficient isomorphism gives a cochain isomorphism in all degrees. -/
def compareIso (e : M ≅ N) : complex M ≅ complex N where
  hom := comparison e.hom
  inv := comparison e.inv
  hom_inv_id := by
    ext i x
    funext s
    exact ConcreteCategory.congr_hom (e.hom_inv_id_app (op (overlap U s))) (x s)
  inv_hom_id := by
    ext i x
    funext s
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app (op (overlap U s))) (x s)

/-- Isomorphism on the actual cohomology groups. -/
def cohomologyIso (e : M ≅ N) (i : ℕ) : H M i ≅ H N i :=
  (homologyFunctor _ _ i).mapIso (compareIso e)

end SHIGURE.Cech
