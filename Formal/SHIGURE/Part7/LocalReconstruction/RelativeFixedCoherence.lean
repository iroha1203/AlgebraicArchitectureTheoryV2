import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFixedParts
import Formal.SHIGURE.Part7.LocalReconstruction.RelativePushEquality

/-! # Comparisons of transport with a specified fixed part (§22.3)

## Implementation notes

The composition comparison inserts the change of names at the
intermediate record. Its projection is exactly the original unit.
If this is an equality arrow, the commuting square at the fixed part
forces equality of the full record. The terminal factor is discrete.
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

/-- Projection of the fixed-record unit is the prescribed record unit. -/
theorem fixed_unit {a : U} (x : (S).changes.obj ⟨a⟩) :
    (((D).record a).unit.app x).fst = (P.record a).unit.app x.fst :=
  (Gluing.unit (P.record a) (N a).reading.functor
    (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1}))
    ((P.record a).funInvIdAssoc (restrict.app a ⋙ (N a).reading.functor))
    ((CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})).funInvIdAssoc
      (diagram.app a ⋙ (N a).reading.functor)) x).1

/-- The local comparison on a fixed table assembles the actual record arrow. -/
theorem fixed_map {a b : U} (τ : a ⟶ b) {x y : (D).records a} (f : x ⟶ y) :
    (((D).localRecords.changes.map τ.toLoc).toFunctor.map f).fst =
      (P.localRecords.changes.map τ.toLoc).toFunctor.map f.fst := by
  have h := (Gluing.inverse_map (P.record a) (N a).reading.functor
    (CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1}))
    ((P.record a).funInvIdAssoc (restrict.app a ⋙ (N a).reading.functor))
    ((CategoryTheory.Equivalence.refl (C := Discrete PUnit.{1})).funInvIdAssoc
      (diagram.app a ⋙ (N a).reading.functor)) f).1
  exact congrArg ((R.changes.map τ.toLoc).toFunctor ⋙ (P.record b).functor).map h

/-- The unit of transport uses exactly the specified record comparison. -/
theorem fixed_mapId (a : U) (x : (D).records a) :
    (((D).localRecords.changes.mapId ⟨a⟩).hom.toNatTrans.app x).fst =
      (P.localRecords.changes.mapId ⟨a⟩).hom.toNatTrans.app x.fst := rfl

/-- The composition cell retains the change of names used by the original
action at the intermediate input. -/
theorem fixed_mapComp {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c) (x : (D).records a) :
    (((D).localRecords.changes.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app x).fst =
      (P.localRecords.changes.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app x.fst := by
  let w := ((D).record a).inverse.obj x
  let y := ((S).changes.map τ.toLoc).toFunctor.obj w
  let l := (R.changes.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app w.fst
  exact congrArg (fun f => (P.record c).functor.map
    (l ≫ (R.changes.map σ.toLoc).toFunctor.map f)) (P.fixed_unit restrict diagram N y)

/-- The fixed square determines the mark when the first unit is an equality arrow. -/
theorem fixed_unit_eq {a : U} (x : (S).changes.obj ⟨a⟩)
    (h : ∃ e : x.fst = (P.record a).inverse.obj ((P.record a).functor.obj x.fst),
      (P.record a).unit.app x.fst = eqToHom e) :
    ∃ e : x = ((D).record a).inverse.obj (((D).record a).functor.obj x),
      ((D).record a).unit.app x = eqToHom e := by
  obtain ⟨e, he⟩ := h
  exact discrete_pullback _ ⟨e, (P.fixed_unit restrict diagram N x).trans he⟩

/-- The comparison used in moving a solution is then an equality arrow
on the full record, including its specified fixed identification. -/
theorem fixed_naturality {a b : U} (τ : a ⟶ b) (x : (S).changes.obj ⟨a⟩)
    (h : ∃ e : x.fst = (P.record a).inverse.obj ((P.record a).functor.obj x.fst),
      (P.record a).unit.app x.fst = eqToHom e) :
    ∃ e : ((D).record b).functor.obj (((S).changes.map τ.toLoc).toFunctor.obj x) =
        ((D).localRecords.changes.map τ.toLoc).toFunctor.obj (((D).record a).functor.obj x),
      ((D).recordReading.naturality τ).hom.app x = eqToHom e := by
  obtain ⟨e, he⟩ := P.fixed_unit_eq restrict diagram N x h
  let F := ((S).changes.map τ.toLoc).toFunctor ⋙ ((D).record b).functor
  exact ⟨_, (congrArg F.map he).trans (eqToHom_map F e)⟩

end Presentation

end SHIGURE.Reconstruction.Relative
