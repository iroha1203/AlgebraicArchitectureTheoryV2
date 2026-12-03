import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeTransport

/-!
# Natural comparisons of native reference transports

An endpoint comparison lifts when its reduct is the comparison of the
fixed-model functors. Coherence of the lifted cells can then be checked
on their unchanged underlying model maps.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

variable {X Y K L : Type*} [Category* X] [Category* Y] [Category* K] [Category* L]
variable {r : X ⥤ K} {r' : Y ⥤ L} {M : K} {N : L}

/-- Lift the actual coefficient comparison, using its square at the retained
theory and the comparison of the two reference images. -/
def referenceMapIso {P Q : X ⥤ Y} {C E : K ⥤ L}
    {e : P ⋙ r' = r ⋙ C} {d : Q ⋙ r' = r ⋙ E}
    {v : C.obj M ≅ N} {w : E.obj M ≅ N}
    (p : P ≅ Q) (c : C ≅ E)
    (square : ∀ A : X, r'.map (p.hom.app A) ≫ eqToHom (Functor.congr_obj d A) =
      eqToHom (Functor.congr_obj e A) ≫ c.hom.app (r.obj A))
    (point : c.hom.app M ≫ w.hom = v.hom) :
    referenceMap P C e v ≅ referenceMap Q E d w := by
  let hom (A : ReferencedPrimitiveModel r M) :
      (referenceMap P C e v).obj A ⟶ (referenceMap Q E d w).obj A :=
    ⟨p.hom.app A.endpoint, by
      change r'.map (p.hom.app A.endpoint) ≫
        (eqToHom (Functor.congr_obj d A.endpoint) ≫ E.map A.reference.hom ≫ w.hom) =
        eqToHom (Functor.congr_obj e A.endpoint) ≫ C.map A.reference.hom ≫ v.hom
      rw [← Category.assoc, square, Category.assoc, ← Category.assoc
        (c.hom.app (r.obj A.endpoint)), ← c.hom.naturality A.reference.hom]
      simp only [Category.assoc, point]⟩
  let component (A : ReferencedPrimitiveModel r M) :
      (referenceMap P C e v).obj A ≅ (referenceMap Q E d w).obj A := by
    refine ⟨hom A, ⟨p.inv.app A.endpoint, ?_⟩, ?_, ?_⟩
    · change r'.map (p.inv.app A.endpoint) ≫ ((referenceMap P C e v).obj A).reference.hom =
        ((referenceMap Q E d w).obj A).reference.hom
      have fixed : r'.map (p.hom.app A.endpoint) ≫ ((referenceMap Q E d w).obj A).reference.hom =
          ((referenceMap P C e v).obj A).reference.hom := (hom A).property
      rw [← fixed, ← Category.assoc, ← Functor.map_comp, p.inv_hom_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
    · apply Subtype.ext
      exact p.hom_inv_id_app A.endpoint
    · apply Subtype.ext
      exact p.inv_hom_id_app A.endpoint
  refine NatIso.ofComponents component ?_
  intro A B f
  apply Subtype.ext
  change P.map f.val ≫ p.hom.app B.endpoint = p.hom.app A.endpoint ≫ Q.map f.val
  exact p.hom.naturality f.val

/-- The forward cell is exactly the original one on each Law model. -/
theorem referenceMapIso_hom_val {P Q : X ⥤ Y} {C E : K ⥤ L}
    {e : P ⋙ r' = r ⋙ C} {d : Q ⋙ r' = r ⋙ E}
    {v : C.obj M ≅ N} {w : E.obj M ≅ N}
    (p : P ≅ Q) (c : C ≅ E)
    (square : ∀ A : X, r'.map (p.hom.app A) ≫ eqToHom (Functor.congr_obj d A) =
      eqToHom (Functor.congr_obj e A) ≫ c.hom.app (r.obj A))
    (point : c.hom.app M ≫ w.hom = v.hom) (A : ReferencedPrimitiveModel r M) :
    ((referenceMapIso (e := e) (d := d) (v := v) (w := w) p c square point).hom.app A).val =
      p.hom.app A.endpoint := rfl

/-- The inverse cell is exactly the original one on each Law model. -/
theorem referenceMapIso_inv_val {P Q : X ⥤ Y} {C E : K ⥤ L}
    {e : P ⋙ r' = r ⋙ C} {d : Q ⋙ r' = r ⋙ E}
    {v : C.obj M ≅ N} {w : E.obj M ≅ N}
    (p : P ≅ Q) (c : C ≅ E)
    (square : ∀ A : X, r'.map (p.hom.app A) ≫ eqToHom (Functor.congr_obj d A) =
      eqToHom (Functor.congr_obj e A) ≫ c.hom.app (r.obj A))
    (point : c.hom.app M ≫ w.hom = v.hom) (A : ReferencedPrimitiveModel r M) :
    ((referenceMapIso (e := e) (d := d) (v := v) (w := w) p c square point).inv.app A).val =
      p.inv.app A.endpoint := rfl

end SHIGURE.SemanticChanges.OriginalPartII
