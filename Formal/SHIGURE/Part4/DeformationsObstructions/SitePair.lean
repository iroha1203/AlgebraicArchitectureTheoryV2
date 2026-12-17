import Formal.SHIGURE.Part4.DeformationsObstructions.SiteReindex

/-! # Products of one and two members in the slice -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
namespace Nerve
variable {U} (N : Nerve U)


/-- A one-term product of Section 12.7 is canonically the member itself. -/
def single (i : I) : N.obj (fun _ : Fin 1 => i) ≅ U i where
  hom := N.proj (fun _ : Fin 1 => i) 0
  inv := Fan.IsLimit.lift (N.limit (fun _ : Fin 1 => i)) (fun _ => 𝟙 (U i))
  hom_inv_id := by
    let h := N.limit (fun _ : Fin 1 => i)
    refine Fan.IsLimit.hom_ext h _ _ (fun j => ?_)
    rw [Category.assoc,Fan.IsLimit.fac,Category.comp_id,Category.id_comp]
    exact congrArg (N.proj (fun _ : Fin 1 => i)) (by omega : 0 = j)
  inv_hom_id := Fan.IsLimit.fac (N.limit (fun _ : Fin 1 => i)) (fun _ => 𝟙 (U i)) 0

/-- A tuple of two specified members. -/
def pair (i j : I) : Fin 2 → I := Fin.cases i (fun _ => j)

/-- From two arrows over the same base, form the arrow to the double intersection. -/
def combine {i j : I} {X : Over W} (a : X ⟶ U i) (b : X ⟶ U j) :
    X ⟶ N.obj (pair i j) :=
  Fan.IsLimit.lift (N.limit (pair i j)) (Fin.cases a (fun _ => b))

/-- Both restrictions of the combined arrow are the original arrows. -/
theorem combine_proj {i j : I} {X : Over W} (a : X ⟶ U i) (b : X ⟶ U j) :
    N.combine a b ≫ N.proj (pair i j) 0 = a ∧
      N.combine a b ≫ N.proj (pair i j) 1 = b :=
  by
    let p : ∀ k, X ⟶ U (pair i j k) := Fin.cases a (fun _ => b)
    exact ⟨Fan.IsLimit.fac (N.limit (pair i j)) p 0,
      Fan.IsLimit.fac (N.limit (pair i j)) p 1⟩

end Nerve

end SHIGURE.SiteCech
