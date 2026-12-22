import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedParts

/-! # The actual transport of a fixed identification (§22.3)

## Implementation notes

A local arrow of the input first assembles its source record and its
specified fixed identification. The fixed part of Construction 20.5
uses both comparison cells. On return to the local records the unit
at the new name enters the first leg. This computation is on every
local object, before imposing any equation from an evaluation.
-/

noncomputable section

universe b h v u w m k r s t z l n i j p q

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  {K : Pseudofunctor (LocallyDiscrete U) Cat.{s,t}}
  (restrict : FamilyComparison R.changes K)
  (diagram : FamilyComparison (terminalGroupoidFamily (B := U)) K)
  (N : ∀ a : U, Row.{t,s,p,q} (K.obj ⟨a⟩))

local notation "S" => R.withFixed restrict diagram
local notation "D" => P.withFixed restrict diagram N

/-- Reading a fixed identification changes its first endpoint by the
specified unit. The second leg is already the selected diagram. -/
theorem fixed_read {a : U} (x : (S).changes.obj ⟨a⟩) :
    (((D).record a).functor.obj x).iso =
      (restrict.app a ⋙ (N a).reading.functor).mapIso
          ((P.record a).unitIso.app x.fst).symm ≪≫
        (N a).reading.functor.mapIso x.iso := by
  apply Iso.ext
  let F := restrict.app a ⋙ (N a).reading.functor
  let G := diagram.app a ⋙ (N a).reading.functor
  let I := CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})
  change ((P.record a).funInvIdAssoc F).hom.app x.fst ≫
    (N a).reading.functor.map x.iso.hom ≫ (I.funInvIdAssoc G).inv.app x.snd =
      F.map ((P.record a).unitInv.app x.fst) ≫ (N a).reading.functor.map x.iso.hom
  rw [(P.record a).funInvIdAssoc_hom_app, I.funInvIdAssoc_inv_app]
  change _ ≫ _ ≫ G.map (𝟙 x.snd) = _
  rw [G.map_id, Category.comp_id]

/-- The fixed graph itself, not just its isomorphism class, determines
the assembled identification. -/
theorem fixed_assemble {a : U} (x : (D).records a) :
    (((D).record a).inverse.obj x).iso =
      (N a).reading.functor.preimageIso (X := (restrict.app a).obj
        ((P.record a).inverse.obj x.fst)) (Y := (diagram.app a).obj x.snd) x.iso := by
  have h := Gluing.paired_identification (P.record a) (N a).reading.functor
    (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1}))
    (restrict.app a) (diagram.app a) x
  exact ((congrArg (fun f => (N a).reading.functor.preimageIso f) h).symm.trans
    ((N a).reading.functor.preimageIso_mapIso _)).symm

/-- Assemble the two directions of the identification through the
fully faithful middle comparison. Apply the coefficient functor, the
two supplied comparisons and the change of the new name. -/
def fixedAction {a b : U} (τ : a ⟶ b) (x : (D).records a) :
    let d := (R.changes.map τ.toLoc).toFunctor.obj ((P.record a).inverse.obj x.fst)
    (restrict.app b ⋙ (N b).reading.functor).obj
      ((P.record b).inverse.obj ((P.record b).functor.obj d)) ≅
      (diagram.app b ⋙ (N b).reading.functor).obj x.snd :=
  let c := (P.record a).inverse.obj x.fst
  let d := (R.changes.map τ.toLoc).toFunctor.obj c
  let g := (N a).reading.functor.preimageIso (X := (restrict.app a).obj c)
    (Y := (diagram.app a).obj x.snd) x.iso
  (restrict.app b ⋙ (N b).reading.functor).mapIso ((P.record b).unitIso.app d).symm ≪≫
    (N b).reading.functor.mapIso ((restrict.naturality τ).app c ≪≫
      (K.map τ.toLoc).toFunctor.mapIso g ≪≫ ((diagram.naturality τ).app x.snd).symm)

/-- The identification after moving a local fixed record, using both legs
of the original square. No invertibility of the base arrow is needed. -/
theorem fixed_transport {a b : U} (τ : a ⟶ b) (x : (D).records a) :
    let y := ((D).localRecords.changes.map τ.toLoc).toFunctor.obj x
    y.fst = (P.localRecords.changes.map τ.toLoc).toFunctor.obj x.fst ∧
      y.iso = P.fixedAction restrict diagram N τ x := by
  refine ⟨rfl, ?_⟩
  let w := ((D).record a).inverse.obj x
  have h := P.fixed_read restrict diagram N (((S).changes.map τ.toLoc).toFunctor.obj w)
  exact h.trans (congrArg (fun g => (restrict.app b ⋙ (N b).reading.functor).mapIso
    ((P.record b).unitIso.app ((R.changes.map τ.toLoc).toFunctor.obj w.fst)).symm ≪≫
    (N b).reading.functor.mapIso ((restrict.naturality τ).app w.fst ≪≫
      (K.map τ.toLoc).toFunctor.mapIso g ≪≫ ((diagram.naturality τ).app w.snd).symm))
        (P.fixed_assemble restrict diagram N x))

end Presentation

end SHIGURE.Reconstruction.Relative
