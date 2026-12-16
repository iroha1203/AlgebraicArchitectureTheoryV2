import Formal.SHIGURE.Part4.DoubleDescent.WholeContextComparison

/-! # The overlap identifications of the declaration comparison in Theorem 10.6

## Implementation notes

Read a recovered transition in the fields on its intersection.
The two paths to the global fields each contain the comparison at
the patch and the comparison at the overlap. Keeping both paths
visible avoids identifying their endpoints by a strict equality
in the original realization category.
-/

noncomputable section
namespace SHIGURE.WholeContext.Presentation
open CategoryTheory DeclFields
universe u v w t a b c d e l k m
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
  {R : Rules.{u,v,w,t} P C} {U : DeclarationContext P}
  (D : Presentation.{u,v,w,t,a,b} R) (K : DeclarationCover U)

/-- Compare a double restriction of a whole realization with the single
restriction of its fields, using just the prescribed endpoint comparisons. -/
def endpoint (A : D.model U) (i : K.Index) {V : DeclarationContext P} (h : V ≤ K.piece i) :
    (D.read V).obj ((D.cut h).obj ((D.cut (K.subset i)).obj A)) ≅
      (res R (h.trans (K.subset i))).obj ((D.read U).obj A) :=
  (D.square h).app _ ≪≫ (res R h).mapIso ((D.square (K.subset i)).app A)

/-- The recovered overlap isomorphism compares exactly the two restriction paths. -/
theorem compare_edge (A : D.model U) (i j : K.Index) :
    (D.read (intersection K (i,j))).map (((D.compare K).obj A).obj.iso.hom (i,j)) =
      (D.endpoint K A j ((Inclusion.Native.meets P).right (K.piece i) (K.piece j))).hom ≫
        (D.endpoint K A i ((Inclusion.Native.meets P).left (K.piece i) (K.piece j))).inv := by
  letI : ∀ z, (D.read (intersection K z)).IsEquivalence := fun _ => D.equiv _
  let G := Functor.pi fun z => D.read (intersection K z)
  let p := Inclusion.Nerve.source (presheaf R) (Inclusion.Native.meets P) K.piece
  let q := Inclusion.Nerve.target (presheaf R) (Inclusion.Native.meets P) K.piece
  let L := D.change K
  let e := (D.patchesIso K).app A
  let θ := ((Inclusion.Nerve.fields R K).obj ((D.read U).obj A)).obj.iso
  let w := (L.src.app ((D.patches K).obj A)).symm ≪≫ p.mapIso e ≪≫
    θ ≪≫ (q.mapIso e).symm ≪≫ L.tgt.app ((D.patches K).obj A)
  have eq : G.map (((D.compare K).obj A).obj.iso.hom) = w.hom := G.map_preimage w.hom
  have t := congrFun eq (i,j)
  change _ = _ ≫ _ ≫ (𝟙 _) ≫ _ ≫ _ at t
  rw [Category.id_comp, ← Category.assoc] at t
  exact t

/-- When the squares are equalities of functors, the recovered transition
is just transport in the field presentation. -/
theorem compare_edge_eqToHom (A : D.model U) (i j : K.Index)
    (e : ∀ {V W : DeclarationContext P} (h : V ≤ W), D.cut h ⋙ D.read V = D.read W ⋙ res R h)
    (he : ∀ {V W : DeclarationContext P} (h : V ≤ W), D.square h = eqToIso (e h)) :
    ∃ p, (D.read (intersection K (i,j))).map (((D.compare K).obj A).obj.iso.hom (i,j)) =
      eqToHom p := by
  rw [D.compare_edge]
  conv =>
    enter [1, p, 1]
    simp only [endpoint, he, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_map, eqToHom_trans]
  exact ⟨_, rfl⟩

/-- Reading an equality of field models at a sort gives the identity up to transport. -/
theorem fixedMap {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : C} (p : X = Y) (f : X ⟶ Y) (h : f = eqToHom p) :
    HEq (F.map f) (𝟙 (F.obj X)) := by
  subst Y
  subst f
  exact heq_of_eq (F.map_id _)

end SHIGURE.WholeContext.Presentation
