import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueChart

/-!
# Gluing isomorphisms of sheaf structures over a declaration cover

Read both sides in the declaration presentation of Theorem 10.3. On each
common subcontext the comparison is the identity on the retained sorts,
so agreement of the original arrows gives the descent square.
-/

noncomputable section
namespace SHIGURE.CopyGlue
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {T : Scheme.{u}}

/-- Compatible isomorphisms between the pieces of two declaration models
lift along the fully faithful comparison of Theorem 10.3. -/
private def liftPieces {C : Type*} [Category* C] {R : DeclFields.Rules P C}
    (K : DeclarationCover U) {A B : DeclFields.Model R U}
    (e : ∀ i, (DeclFields.res R (K.subset i)).obj A ≅ (DeclFields.res R (K.subset i)).obj B)
    (agree : ∀ i j s hi hj, (e i).hom.app s hi = (e j).hom.app s hj) : A ≅ B := by
  refine (DeclFields.comparison R K).preimageIso ?_
  refine Inclusion.Data.isoMk e ?_
  intro i j W a b
  change 𝟙 _ ≫ (DeclFields.res R a).map (e i).hom =
    (DeclFields.res R b).map (e j).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact DeclFields.hom_ext fun s h => agree i j s (a h) (b h)

/-- Read an isomorphism in the declaration presentation, retaining the actual
forward and inverse maps of carrier sheaves. -/
private def readIso {A B : LocalData T U} (e : realize A ≅ realize B) : A ≅ B where
  hom := readMap e.hom
  inv := readMap e.inv
  hom_inv_id := DeclFields.hom_ext fun s h =>
    congrFun (congrArg SheafStructure.Hom.onSort e.hom_inv_id) ⟨s, h⟩
  inv_hom_id := DeclFields.hom_ext fun s h =>
    congrFun (congrArg SheafStructure.Hom.onSort e.inv_hom_id) ⟨s, h⟩

/-- The carrier component of transport is transport in the carrier family. -/
theorem transport_onSort {X Y : Whole T U} (h : X = Y) (s : SortName U) :
    (eqToHom h).onSort s = eqToHom (congrArg (fun Z : Whole T U => Z.carrier s) h) := by
  subst Y
  rfl

/-- Restricting a decomposed interpretation recovers the ordinary reduct. -/
private theorem piece_eq (a : V ≤ U) (X : Whole T U) :
    realize ((DeclFields.res (SheafDecl.rules T P) a).obj (decompose X)) =
      restrictDeclarations (namesOfLE a) X :=
  (SheafSupport.restrict_eq a (decompose X)).symm.trans
    (congrArg (restrictDeclarations (namesOfLE a)) (realize_decompose X))

variable {X Y : Whole T U}

/-- Change the presentation of a local isomorphism on a single piece. -/
private def readPiece (a : V ≤ U)
    (e : restrictDeclarations (namesOfLE a) X ≅ restrictDeclarations (namesOfLE a) Y) :
    (DeclFields.res (SheafDecl.rules T P) a).obj (decompose X) ≅
      (DeclFields.res (SheafDecl.rules T P) a).obj (decompose Y) :=
  readIso (eqToIso (piece_eq a X) ≪≫ e ≪≫ eqToIso (piece_eq a Y).symm)

/-- The changes of presentation act by identities on the original carriers. -/
private theorem readPiece_app (a : V ≤ U)
    (e : restrictDeclarations (namesOfLE a) X ≅ restrictDeclarations (namesOfLE a) Y)
    (s : SortName V) : (readPiece a e).hom.app s.val s.property = e.hom.onSort s := by
  change (eqToHom (piece_eq a X)).onSort s ≫ e.hom.onSort s ≫
    (eqToHom (piece_eq a Y).symm).onSort s = _
  rw [transport_onSort, transport_onSort]
  change 𝟙 _ ≫ e.hom.onSort s ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Local isomorphisms of Chapter 4 structures agreeing on every shared
sort yield an isomorphism on the entire declaration context. -/
theorem assembleIso (K : DeclarationCover U) {X Y : Whole T U}
    (e : ∀ i, restrictDeclarations (namesOfLE (K.subset i)) X ≅
      restrictDeclarations (namesOfLE (K.subset i)) Y)
    (agree : ∀ i j s hi hj, (e i).hom.onSort ⟨s, hi⟩ = (e j).hom.onSort ⟨s, hj⟩) :
    Nonempty (X ≅ Y) := by
  have f : decompose X ≅ decompose Y := by
    refine liftPieces K (fun i => readPiece (K.subset i) (e i)) ?_
    intro i j s hi hj
    exact (readPiece_app (K.subset i) (e i) ⟨s, hi⟩).trans
      ((agree i j s hi hj).trans (readPiece_app (K.subset j) (e j) ⟨s, hj⟩).symm)
  exact ⟨(eqToIso (realize_decompose X)).symm ≪≫
    (interpretation T U).mapIso f ≪≫ eqToIso (realize_decompose Y)⟩

end SHIGURE.CopyGlue
