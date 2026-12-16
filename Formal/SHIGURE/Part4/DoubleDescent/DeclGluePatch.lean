import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueChoice

/-! # Recovering each primitive interpretation on every patch (Theorem 10.3)

Compare the piece chosen for a declaration with any other piece containing it.
Their overlap isomorphism on the declaration's scope preserves the entire
interpretation. The cocycle identifies the resulting maps on each carrier.
-/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P}
variable (K : DeclarationCover U) (D : Inclusion.Data (presheaf R) K.piece)

/-- Compose preservation proofs when the desired carrier maps are given pointwise. -/
private theorem composeAt {d : Declaration P} (F : Field.{u,v,w,t} C d)
    {X Y Z : Family C (scope d)} {a : F.Value X} {b : F.Value Y} {c : F.Value Z}
    {f : Maps X Y} {g : Maps Y Z} {h : Maps X Z}
    (hf : F.Pres a b f) (hg : F.Pres b c g) (he : ∀ s k, f s k ≫ g s k = h s k) :
    F.Pres a c h := by
  have e : (fun s k => f s k ≫ g s k) = h := funext fun s => funext (he s)
  rw [← e]
  exact F.compose hf hg

/-- On each supporting sort the identification factors through the common scope. -/
private theorem identify_scope (i j : K.Index) (d : Declaration P)
    (hi : d ∈ (K.piece i).declarations) (hj : d ∈ (K.piece j).declarations)
    (s : P.signature.SortType) (k : Declaration.sort s ∈ (scope d).declarations) :
    (toChosen R K D j d hj s k).symm ≪≫
      (atSort (R := R) s k).mapIso (D.iso i j (inside hi) (inside hj)) =
        identify R K D i s (inside hi k) := by
  apply Iso.ext
  change (identify R K D j s (inside hj k)).hom ≫
    ((atSort (R := R) s k).mapIso (D.iso i j (inside hi) (inside hj))).hom = _
  rw [← transition_eq R K D s (inside hi) (inside hj) k]
  exact identify_comp R K D i j s (inside hi k) (inside hj k)

variable (M : Transport R)

/-- Both directions of the identification preserve each retained declaration. -/
private theorem patch_pres (i : K.Index) (d : Declaration P)
    (hi : d ∈ (K.piece i).declarations) :
    (R d).Pres ((global R K D M).value d (K.subset i hi)) ((pieceModel R K D i).value d hi)
      (fun s k => (identify R K D i s (inside hi k)).hom) ∧
    (R d).Pres ((pieceModel R K D i).value d hi) ((global R K D M).value d (K.subset i hi))
      (fun s k => (identify R K D i s (inside hi k)).inv) := by
  let j := K.index (K.subset i hi)
  have hj : d ∈ (K.piece j).declarations := K.mem_index (K.subset i hi)
  have hd : d ∈ (scope d).declarations := subset_closure _ (Set.mem_singleton _)
  let e : (res R (inside hj)).obj (pieceModel R K D j) ≅
      (res R (inside hi)).obj (pieceModel R K D i) := D.iso i j (inside hi) (inside hj)
  constructor
  · refine composeAt (R d)
      (M.backward d (toChosen R K D j d hj) ((pieceModel R K D j).value d hj))
      (e.hom.pres d hd) ?_
    intro s k
    exact congrArg Iso.hom (identify_scope R K D i j d hi hj s k)
  · refine composeAt (R d) (e.inv.pres d hd)
      (M.forward d (toChosen R K D j d hj) ((pieceModel R K D j).value d hj)) ?_
    intro s k
    exact congrArg Iso.inv (identify_scope R K D i j d hi hj s k)

/-- The glued model recovers the given local model by the chosen carrier identifications. -/
def patch (i : K.Index) : (res R (K.subset i)).obj (global R K D M) ≅ pieceModel R K D i where
  hom := ⟨fun s h => (identify R K D i s h).hom, fun d h => (patch_pres R K D M i d h).1⟩
  inv := ⟨fun s h => (identify R K D i s h).inv, fun d h => (patch_pres R K D M i d h).2⟩
  hom_inv_id := hom_ext fun s h => (identify R K D i s h).hom_inv_id
  inv_hom_id := hom_ext fun s h => (identify R K D i s h).inv_hom_id

end SHIGURE.DeclFields
