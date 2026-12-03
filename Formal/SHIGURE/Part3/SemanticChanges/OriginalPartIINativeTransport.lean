import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeAction
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedTransport

/-!
# Lift native model functors to common-reference coordinates

Each model functor commutes with the two retained-model functors. This
equality transports the reference and lifts the model functor without
changing its action on model maps. The resulting strict pullback square
uses the same theory indices as the original six-equation readout.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j jh m h q q' qh

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

section ReferenceMap

variable {X Y Z K L N : Type*} [Category* X] [Category* Y] [Category* Z]
variable [Category* K] [Category* L] [Category* N]
variable {r : X ⥤ K} {r' : Y ⥤ L} {r'' : Z ⥤ N}
variable {M : K} {M' : L} {M'' : N}

/-- Lift a functor of Law models through the actual change of the fixed
reference. Its action on the underlying Law models and maps is the given
model functor. -/
def referenceMap (P : X ⥤ Y) (C : K ⥤ L) (e : P ⋙ r' = r ⋙ C) (v : C.obj M ≅ M') :
    ReferencedPrimitiveModel r M ⥤ ReferencedPrimitiveModel r' M' where
  obj A := ⟨P.obj A.endpoint, eqToIso (Functor.congr_obj e A.endpoint) ≪≫ C.mapIso A.reference ≪≫ v⟩
  map {A B} f := ⟨P.map f.val, by
    have square := (eqToHom e).naturality f.val
    simp only [eqToHom_app, Functor.comp_map] at square
    change r'.map (P.map f.val) ≫ eqToHom (Functor.congr_obj e B.endpoint) ≫
      C.map B.reference.hom ≫ v.hom =
      eqToHom (Functor.congr_obj e A.endpoint) ≫ C.map A.reference.hom ≫ v.hom
    have fixed : r.map f.val ≫ B.reference.hom = A.reference.hom := f.property
    rw [← Category.assoc, square, Category.assoc, ← Category.assoc (C.map (r.map f.val)),
      ← Functor.map_comp, fixed]⟩
  map_id _ := Subtype.ext (P.map_id _)
  map_comp f g := Subtype.ext (P.map_comp f.val g.val)

private theorem ref_ext {r₁ : X ⥤ K} {A B : ReferencedPrimitiveModel r₁ M}
    (e : A.endpoint = B.endpoint) (h : r₁.map (eqToHom e) ≫ B.reference.hom = A.reference.hom) :
    A = B := by
  rcases A with ⟨A, a⟩
  rcases B with ⟨B, b⟩
  dsimp only at e
  subst B
  have same : b = a := by
    apply Iso.ext
    change r₁.map (𝟙 A) ≫ b.hom = a.hom at h
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  subst b
  rfl

private theorem referenceFunctor_ext {r₁ : X ⥤ K} {r₂ : Y ⥤ L}
    {F G : ReferencedPrimitiveModel r₁ M ⥤ ReferencedPrimitiveModel r₂ M'}
    (same : ∀ A, F.obj A = G.obj A)
    (objects : ∀ A, (F.obj A).endpoint = (G.obj A).endpoint)
    (maps : ∀ {A B} (f : A ⟶ B),
      (F.map f).val = eqToHom (objects A) ≫ (G.map f).val ≫ eqToHom (objects B).symm) :
    F = G := by
  refine CategoryTheory.Functor.ext same ?_
  intro A B f
  apply Subtype.ext
  change (F.map f).val = (eqToHom (same A)).val ≫ (G.map f).val ≫ (eqToHom (same B).symm).val
  rw [reference_eqToHom_val, reference_eqToHom_val]
  exact maps f

/-- Holding the fixed reference unchanged recovers the native referenced
theory pullback already used in the canonical actions. -/
theorem referenceMap_idReference {r₁ : X ⥤ K} {r₂ : Y ⥤ K}
    (P : X ⥤ Y) (e : P ⋙ r₂ = r₁) :
    referenceMap P (𝟭 K) e (Iso.refl M) = ReferencedPrimitiveModel.lift P (eqToIso e) M := by
  refine referenceFunctor_ext (F := referenceMap P (𝟭 K) e (Iso.refl M))
    (G := ReferencedPrimitiveModel.lift P (eqToIso e) M) ?_ (fun _ => rfl) ?_
  · intro A
    apply ref_ext (A := (referenceMap P (𝟭 K) e (Iso.refl M)).obj A)
      (B := (ReferencedPrimitiveModel.lift P (eqToIso e) M).obj A) rfl
    change r₂.map (𝟙 (P.obj A.endpoint)) ≫ (eqToHom e).app A.endpoint ≫ A.reference.hom =
      eqToHom (Functor.congr_obj e A.endpoint) ≫ A.reference.hom ≫ 𝟙 M
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_app, Category.comp_id]
  · intro A B f
    change P.map f.val = eqToHom (rfl : P.obj A.endpoint = _) ≫ P.map f.val ≫
      eqToHom (rfl : P.obj B.endpoint = _)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The two paths on references under successive native functors agree
with the composite of the functors on Law models and fixed models. -/
theorem referenceMap_comp (P : X ⥤ Y) (Q : Y ⥤ Z) (C : K ⥤ L) (E : L ⥤ N)
    (e : P ⋙ r' = r ⋙ C) (d : Q ⋙ r'' = r' ⋙ E) (c : (P ⋙ Q) ⋙ r'' = r ⋙ (C ⋙ E))
    (v : C.obj M ≅ M') (w : E.obj M' ≅ M'') :
    referenceMap P C e v ⋙ referenceMap Q E d w =
      referenceMap (P ⋙ Q) (C ⋙ E) c (E.mapIso v ≪≫ w) := by
  refine referenceFunctor_ext (F := referenceMap P C e v ⋙ referenceMap Q E d w)
    (G := referenceMap (P ⋙ Q) (C ⋙ E) c (E.mapIso v ≪≫ w)) ?_ (fun _ => rfl) ?_
  · intro A
    apply ref_ext (A := (referenceMap P C e v ⋙ referenceMap Q E d w).obj A)
      (B := (referenceMap (P ⋙ Q) (C ⋙ E) c (E.mapIso v ≪≫ w)).obj A) rfl
    change r''.map (𝟙 (Q.obj (P.obj A.endpoint))) ≫
      eqToHom (Functor.congr_obj c A.endpoint) ≫ E.map (C.map A.reference.hom) ≫
        E.map v.hom ≫ w.hom =
      eqToHom (Functor.congr_obj d (P.obj A.endpoint)) ≫
        E.map (eqToHom (Functor.congr_obj e A.endpoint) ≫ C.map A.reference.hom ≫ v.hom) ≫ w.hom
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc]
  · intro A B f
    change Q.map (P.map f.val) = eqToHom (rfl : Q.obj (P.obj A.endpoint) = _) ≫
      Q.map (P.map f.val) ≫ eqToHom (rfl : Q.obj (P.obj B.endpoint) = _)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- An equality of native model functors induces equality of the reference
lifts when the functor on the common model is fixed. -/
theorem referenceMap_congr {P Q : X ⥤ Y} (h : P = Q) (C : K ⥤ L)
    (e : P ⋙ r' = r ⋙ C) (d : Q ⋙ r' = r ⋙ C) (v : C.obj M ≅ M') :
    referenceMap P C e v = referenceMap Q C d v := by
  subst Q
  rfl

end ReferenceMap

namespace NativeTheoryPullbacks

variable {J : Type j} [Category.{jh} J] {K : Type q} {K' : Type q'}
variable [Category.{qh} K] [Category.{qh} K']
variable {D : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
variable {D' : NativeTheoryPullbacks.{j,jh,m,h,q',qh} J K'}
variable {M : K} {M' : K'}

/-- The model-level square for native vertical functors, before attaching
references or reading any primitive variables. -/
structure ModelTransport (D : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K)
    (D' : NativeTheoryPullbacks.{j,jh,m,h,q',qh} J K') where
  fixed : K ⥤ K'
  model (a : J) : D.fiber a ⥤ D'.fiber a
  reductSquare (a : J) : model a ⋙ D'.reduct a = D.reduct a ⋙ fixed
  pullSquare {a b : J} (f : a ⟶ b) : D.pull f ⋙ model a = model b ⋙ D'.pull f

namespace ModelTransport

variable (V : ModelTransport D D') (v : V.fixed.obj M ≅ M')

/-- The actual model functor between referenced fibers. -/
abbrev lift (a : J) : D.Models M a ⥤ D'.Models M' a :=
  referenceMap (V.model a) V.fixed (V.reductSquare a) v

/-- Lift the native pullback square to the actual referenced fibers. Both
paths use the same reference coordinates and the same Law-model maps. -/
theorem square {a b : J} (f : a ⟶ b) :
    D.refPull M f ⋙ V.lift v a = V.lift v b ⋙ D'.refPull M' f := by
  change ReferencedPrimitiveModel.lift _ (eqToIso (D.triangle f)) M ⋙ _ =
    _ ⋙ ReferencedPrimitiveModel.lift _ (eqToIso (D'.triangle f)) M'
  rw [← referenceMap_idReference, ← referenceMap_idReference]
  let e₁ : (D.pull f ⋙ V.model a) ⋙ D'.reduct a = D.reduct b ⋙ ((𝟭 K) ⋙ V.fixed) :=
    (congrArg (fun P => D.pull f ⋙ P) (V.reductSquare a)).trans
      (congrArg (fun P => P ⋙ V.fixed) (D.triangle f))
  let e₂ : (V.model b ⋙ D'.pull f) ⋙ D'.reduct a = D.reduct b ⋙ (V.fixed ⋙ 𝟭 K') :=
    (congrArg (fun P => V.model b ⋙ P) (D'.triangle f)).trans (V.reductSquare b)
  have left := referenceMap_comp (D.pull f) (V.model a) (𝟭 K) V.fixed
    (D.triangle f) (V.reductSquare a) e₁ (Iso.refl M) v
  have right := referenceMap_comp (V.model b) (D'.pull f) V.fixed (𝟭 K')
    (V.reductSquare b) (D'.triangle f) e₂ v (Iso.refl M')
  have lv : V.fixed.mapIso (Iso.refl M) ≪≫ v = v := by simp
  have rv : (𝟭 K').mapIso v ≪≫ Iso.refl M' = v := by
    apply Iso.ext
    change v.hom ≫ 𝟙 M' = v.hom
    exact Category.comp_id _
  rw [lv] at left
  rw [rv] at right
  change referenceMap (D.pull f) (𝟭 K) (D.triangle f) (Iso.refl M) ⋙
    referenceMap (V.model a) V.fixed (V.reductSquare a) v =
      referenceMap (V.model b) V.fixed (V.reductSquare b) v ⋙
        referenceMap (D'.pull f) (𝟭 K') (D'.triangle f) (Iso.refl M')
  rw [left, right]
  exact referenceMap_congr (V.pullSquare f) V.fixed e₁ e₂ v

/-- Reference lifting turns the native model square into the theory
transformation that acts on all mixed comparisons. -/
def strong : D.semantics M ⟶ D'.semantics M' where
  app a := (V.lift v a.as.unop).toCatHom
  naturality f := eqToIso (congrArg Functor.toCatHom (V.square v f.as.unop))
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [e]
    simp
  naturality_id a := by
    simp only [semantics, Functor.toPseudoFunctor'_mapId, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp f g := by
    simp only [semantics, Functor.toPseudoFunctor'_mapComp, Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- The lifted interchange acts on each referenced model by the equality
transport of the native model square. -/
theorem strong_app_square {a b : J} (f : a ⟶ b) (B : D.Models M b) :
    ((V.strong v).naturality f.op.toLoc).hom.toNatTrans.app B =
      eqToHom (Functor.congr_obj (V.square v f) B) := by
  simp only [strong, eqToIso.hom, Cat.eqToHom_app]

end ModelTransport
end NativeTheoryPullbacks
end SHIGURE.SemanticChanges.OriginalPartII
