import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFibers

/-! # Assembly of a marked candidate (Setting 22.4 and Theorem 22.5)

Choose readings of records and of models before imposing a fixed
identification. The local endpoint of a local record is computed on its
assembly. The graph of the identification then lifts by the model Hom
correspondence in both directions. The two round trips below implement
the renamings in Equation (22.6).

## Implementation notes

In the first pullback of Construction 8.8 an identification consists of two inverse
maps in the model category. Full faithfulness uniquely lifts both from the graphs.
Inferring an identification from equality of object classes would lose the choice
needed in Equation (22.6).
-/

noncomputable section

universe u v w z r s t h

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

namespace Marked

variable {X : Type u} [Groupoid.{v} X] {Y : Type w} [Groupoid.{z} Y]
  {M : Type r} [Category.{s} M] {P : Type t} [Category.{h} P]
  (H : X ≌ Y) (N : M ≌ P) (F : X ⥤ M) (a : M)

/-- Prescribed boundary of an independently named record. -/
def endpoint : Y ⥤ P := H.inverse ⋙ F ⋙ N.functor

/-- All local candidates with an actual fixed identification. -/
abbrev Local := EndpointFiber (endpoint H N F) (N.functor.obj a)

/-- Use the specified reading of the mark, inserting the round trip on
record names when the label system is only equivalent. -/
def reading : EndpointFiber F a ⥤ Local H N F a :=
  endpointFiberMap H.functor N.functor (H.funInvIdAssoc (F ⋙ N.functor)) a _ (Iso.refl _)

/-- Explicit formula for the transported identification, with all names retained. -/
theorem mark (x : EndpointFiber F a) :
    ((reading H N F a).obj x).iso =
      N.functor.mapIso (F.mapIso (H.unitIso.symm.app x.fst) ≪≫ x.iso) := by
  apply Iso.ext
  change (H.funInvIdAssoc (F ⋙ N.functor)).hom.app x.fst ≫
    N.functor.map x.iso.hom ≫ 𝟙 _ = N.functor.map (F.map (H.unitInv.app x.fst) ≫ x.iso.hom)
  rw [Category.comp_id,CategoryTheory.Equivalence.funInvIdAssoc_hom_app,
    CategoryTheory.Functor.comp_map,CategoryTheory.Functor.map_comp]

/-- Assemble both graphs at the same record, including the inverse laws. -/
def assembleObj (x : Local H N F a) : EndpointFiber F a :=
  ⟨H.inverse.obj x.fst,x.snd,N.functor.preimageIso x.iso⟩

/-- Both components of the lifted mark read back to the supplied inverse pair. -/
theorem assemble_mark (x : Local H N F a) :
    N.functor.map ((assembleObj H N F a x).iso.hom) = x.iso.hom ∧
    N.functor.map ((assembleObj H N F a x).iso.inv) = x.iso.inv :=
  ⟨N.functor.map_preimage _,N.functor.map_preimage _⟩

/-- A comparison lifts through the model Hom correspondence, and the fixed
condition is reflected by faithfulness. -/
def assembly : Local H N F a ⥤ EndpointFiber F a where
  obj := assembleObj H N F a
  map {x y} f := endpointFiberHom F a (H.inverse.map f.fst) (by
    apply N.functor.map_injective
    rw [N.functor.map_comp,(assemble_mark H N F a x).1,(assemble_mark H N F a y).1]
    exact endpointFiber_hom_condition _ _ f)
  map_id x := CategoricalPullback.hom_ext (H.inverse.map_id x.fst) (Subsingleton.elim _ _)
  map_comp f g := CategoricalPullback.hom_ext (H.inverse.map_comp f.fst g.fst)
    (Subsingleton.elim _ _)

/-- Reading followed by assembly is the original round trip on records.
The mark equation proves that it is a comparison of the two-fiber product. -/
def restore :
    reading H N F a ⋙ assembly H N F a ≅ 𝟭 (EndpointFiber F a) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (H.unitIso.symm.app x.fst) (Iso.refl _) (by
      change F.map (H.unitInv.app x.fst) ≫ x.iso.hom =
        (assembleObj H N F a ((reading H N F a).obj x)).iso.hom ≫ 𝟙 _
      rw [Category.comp_id]
      apply N.functor.map_injective
      rw [(assemble_mark H N F a _).1,mark]
      rfl)) (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · exact H.unitIso.inv.naturality f.fst
        · exact Subsingleton.elim _ _)

/-- The opposite round trip uses the counit on record names. The triangle
equation is what preserves the *specified* local identification. -/
def recover :
    assembly H N F a ⋙ reading H N F a ≅ 𝟭 (Local H N F a) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (H.counitIso.app x.fst) (Iso.refl _) (by
      change N.functor.map (F.map (H.inverse.map (H.counit.app x.fst))) ≫ x.iso.hom =
        ((reading H N F a).obj (assembleObj H N F a x)).iso.hom ≫ 𝟙 _
      rw [Category.comp_id,mark]
      change _ = N.functor.map (F.map (H.unitInv.app (H.inverse.obj x.fst)) ≫
        (assembleObj H N F a x).iso.hom)
      rw [H.unitInv_app_inverse,N.functor.map_comp,(assemble_mark H N F a x).1])) (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · exact H.counitIso.hom.naturality f.fst
        · exact Subsingleton.elim _ _)

/-- The comparison before any evaluation condition, with the stated inverse. -/
def equivalence : EndpointFiber F a ≌ Local H N F a :=
  CategoryTheory.Equivalence.mk (reading H N F a) (assembly H N F a)
    (restore H N F a).symm (recover H N F a)

end Marked

end SHIGURE.Reconstruction.Relative
