import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCoherence

/-! # Compatibility with coefficient comparisons on locally free polynomial models

## Implementation notes

Both change functors are defined on whole categories. The equalities of
functors at a single base map provide the transports in the unit and
composition diagrams below. We compare the two routes on carrier sheaves,
where their equality follows from the same module pullback maps.
The four final equalities concern natural isomorphisms. Separating the
categorical pasting from the component proofs keeps type checking from
expanding the definitions of every model and local comparison.
-/

universe u v w

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor PolynomialRealizations

noncomputable section

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Assembly on a comparison recovers precisely the module map of each sort. -/
theorem assembly_onSort {A B : ModelTable X T} (H : A ⟶ B) (s) :
    ((assembly X T).map H).onSort s = onSort H s := rfl

/-- Assembly sends the table unit to the semantic unit through the comparison square. -/
theorem assembly_pullback_id (A : ModelTable X T) :
    (eqToHom (pullback_assembly (T := T) (𝟙 X))).app A ≫
        (LocallyFreePolynomialModels.pullbackId X).hom.app ((assembly X T).obj A) =
      (assembly X T).map ((pullbackId X).hom.app A) := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  rw [LocallyFreePolynomialModels.comp_onSort, eqToHom_app,
    LocallyFreePolynomialModels.eqToHom_onSort, LocallyFreePolynomialModels.pullbackId_hom_onSort,
    assembly_onSort, pullbackId_hom_onSort]
  exact Category.id_comp _

/-- Reading compares the original unit with the local unit on every model. -/
theorem reading_pullback_id (A : LocallyFreePolynomialModels X T) :
    (eqToHom (reading_pullback (T := T) (𝟙 X))).app A ≫
        (reading X T).map ((LocallyFreePolynomialModels.pullbackId X).hom.app A) =
      (pullbackId X).hom.app ((reading X T).obj A) := by
  apply onSort_ext
  intro s
  rw [comp_onSort, eqToHom_app, eqToHom_onSort, onSort_reading,
    LocallyFreePolynomialModels.pullbackId_hom_onSort, pullbackId_hom_onSort]
  exact Category.id_comp _

/-- On an arbitrary table the two routes from iterated pullback to the
single pullback of its assembly agree as Part 3 comparison arrows. -/
theorem assembly_pullback_comp (f : Y ⟶ X) (g : Z ⟶ Y) (A : ModelTable X T) :
    (assembly Z T).map ((pullbackComp (T := T) f g).hom.app A) ≫
        (eqToHom (pullback_assembly (T := T) (g ≫ f))).app A =
      (eqToHom (pullback_assembly (T := T) g)).app ((pullback T f).obj A) ≫
        (LocallyFreePolynomialModels.pullbackFunctor g).map
          ((eqToHom (pullback_assembly (T := T) f)).app A) ≫
        (LocallyFreePolynomialModels.pullbackComp (T := T) f g).hom.app ((assembly X T).obj A) := by
  apply LocallyFreePolynomialModels.Hom.ext
  funext s
  rw [LocallyFreePolynomialModels.comp_onSort, LocallyFreePolynomialModels.comp_onSort,
    LocallyFreePolynomialModels.comp_onSort, eqToHom_app, eqToHom_app, eqToHom_app,
    eqToHom_map, LocallyFreePolynomialModels.eqToHom_onSort,
    LocallyFreePolynomialModels.eqToHom_onSort, LocallyFreePolynomialModels.eqToHom_onSort,
    LocallyFreePolynomialModels.pullbackComp_hom_onSort, assembly_onSort,
    pullbackComp_hom_onSort]
  exact (Category.comp_id _).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- Reading the semantic composition is the composite of the two reading
squares with the composition on tables, including the three transports. -/
theorem reading_pullback_comp (f : Y ⟶ X) (g : Z ⟶ Y) (A : LocallyFreePolynomialModels X T) :
    (pullbackComp (T := T) f g).hom.app ((reading X T).obj A) ≫
        (eqToHom (reading_pullback (T := T) (g ≫ f))).app A =
      (pullback T g).map ((eqToHom (reading_pullback (T := T) f)).app A) ≫
        (eqToHom (reading_pullback (T := T) g)).app
          ((LocallyFreePolynomialModels.pullbackFunctor (T := T) f).obj A) ≫
        (reading Z T).map ((LocallyFreePolynomialModels.pullbackComp (T := T) f g).hom.app A) := by
  apply onSort_ext
  intro s
  simp only [comp_onSort, eqToHom_app, eqToHom_map, eqToHom_onSort,
    pullbackComp_hom_onSort, onSort_reading, LocallyFreePolynomialModels.pullbackComp_hom_onSort]
  exact (Category.comp_id _).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm

section Squares

variable {A B C P Q U : Type (u + 1)}
  [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{w} P] [Category.{w} Q] [Category.{w} U]

/-- Pointwise preservation of a unit gives equality of the two natural isomorphisms. -/
private theorem unit_preserved (E : A ⥤ P) {F : A ⥤ A} {H : P ⥤ P}
    (q : E ⋙ H = F ⋙ E) (v : F ≅ 𝟭 _) (w : H ≅ 𝟭 _)
    (h : ∀ a, (eqToHom q).app a ≫ E.map (v.hom.app a) = w.hom.app (E.obj a)) :
    eqToIso q ≪≫ isoWhiskerRight v E = isoWhiskerLeft E w :=
  Iso.ext (NatTrans.ext (funext h))

/-- Pointwise preservation in the direction of assembly controls the entire unit diagram. -/
private theorem inverse_unit (E : A ⥤ P) {F : A ⥤ A} {H : P ⥤ P}
    (q : F ⋙ E = E ⋙ H) (v : F ≅ 𝟭 _) (w : H ≅ 𝟭 _)
    (h : ∀ a, (eqToHom q).app a ≫ w.hom.app (E.obj a) = E.map (v.hom.app a)) :
    eqToIso q ≪≫ isoWhiskerLeft E w = isoWhiskerRight v E :=
  Iso.ext (NatTrans.ext (funext h))

variable (E : A ⥤ P) (D : B ⥤ Q) (L : C ⥤ U)
  {F : A ⥤ B} {G : B ⥤ C} {M : A ⥤ C} {H : P ⥤ Q} {K : Q ⥤ U} {N : P ⥤ U}

/-- Assemble the componentwise reading square into the comparison of natural isomorphisms. -/
private theorem comp_preserved (q : E ⋙ H = F ⋙ D) (r : D ⋙ K = G ⋙ L)
    (t : E ⋙ N = M ⋙ L) (v : F ⋙ G ≅ M) (w : H ⋙ K ≅ N)
    (h : ∀ a, w.hom.app (E.obj a) ≫ (eqToHom t).app a =
      K.map ((eqToHom q).app a) ≫ (eqToHom r).app (F.obj a) ≫ L.map (v.hom.app a)) :
    isoWhiskerLeft E w ≪≫ eqToIso t =
      (Functor.associator E H K).symm ≪≫ isoWhiskerRight (eqToIso q) K ≪≫
        Functor.associator F D K ≪≫ isoWhiskerLeft F (eqToIso r) ≪≫
        (Functor.associator F G L).symm ≪≫ isoWhiskerRight v L := by
  apply Iso.ext
  apply NatTrans.ext
  funext a
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, isoWhiskerLeft_hom,
    isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, eqToIso.hom, Functor.comp_obj, Category.id_comp]
  exact h a

/-- The reverse composition diagram is determined by its components as well. -/
private theorem inverse_comp (q : F ⋙ D = E ⋙ H) (r : G ⋙ L = D ⋙ K)
    (t : M ⋙ L = E ⋙ N) (v : F ⋙ G ≅ M) (w : H ⋙ K ≅ N)
    (h : ∀ a, L.map (v.hom.app a) ≫ (eqToHom t).app a =
      (eqToHom r).app (F.obj a) ≫ K.map ((eqToHom q).app a) ≫ w.hom.app (E.obj a)) :
    isoWhiskerRight v L ≪≫ eqToIso t =
      isoWhiskerLeft F (eqToIso r) ≪≫ isoWhiskerRight (eqToIso q) K ≪≫ isoWhiskerLeft E w :=
  Iso.ext (NatTrans.ext (funext h))

end Squares

/-- The unit of the table pseudofunctor is carried to the original unit by assembly. -/
theorem assembly_pullback_id_iso (X : Scheme.{u}) :
    eqToIso (pullback_assembly (T := T) (𝟙 X)) ≪≫
        isoWhiskerLeft (assembly X T) (LocallyFreePolynomialModels.pullbackId X) =
      isoWhiskerRight (pullbackId X) (assembly X T) :=
  inverse_unit (assembly X T) (pullback_assembly (T := T) (𝟙 X))
    (pullbackId X) (LocallyFreePolynomialModels.pullbackId X) assembly_pullback_id

/-- Reading identifies the original unit with the table unit, with its endpoint transport. -/
theorem reading_pullback_id_iso (X : Scheme.{u}) :
    eqToIso (reading_pullback (T := T) (𝟙 X)) ≪≫
        isoWhiskerRight (LocallyFreePolynomialModels.pullbackId X) (reading X T) =
      isoWhiskerLeft (reading X T) (pullbackId X) :=
  unit_preserved (reading X T) (reading_pullback (T := T) (𝟙 X))
    (LocallyFreePolynomialModels.pullbackId X) (pullbackId X) reading_pullback_id

/-- The assembled composition agrees with the two successive assembly squares. -/
theorem assembly_pullback_comp_iso (f : Y ⟶ X) (g : Z ⟶ Y) :
    isoWhiskerRight (pullbackComp f g) (assembly Z T) ≪≫
        eqToIso (pullback_assembly (T := T) (g ≫ f)) =
      isoWhiskerLeft (pullback T f) (eqToIso (pullback_assembly (T := T) g)) ≪≫
        isoWhiskerRight (eqToIso (pullback_assembly (T := T) f))
          (LocallyFreePolynomialModels.pullbackFunctor g) ≪≫
        isoWhiskerLeft (assembly X T) (LocallyFreePolynomialModels.pullbackComp f g) :=
  inverse_comp (assembly X T) (assembly Y T) (assembly Z T)
    (pullback_assembly f) (pullback_assembly g) (pullback_assembly (g ≫ f)) (pullbackComp f g)
    (LocallyFreePolynomialModels.pullbackComp f g) (assembly_pullback_comp f g)

/-- Reading preserves the original composition isomorphism of Part 3. -/
theorem reading_pullback_comp_iso (f : Y ⟶ X) (g : Z ⟶ Y) :
    isoWhiskerLeft (reading X T) (pullbackComp f g) ≪≫
        eqToIso (reading_pullback (T := T) (g ≫ f)) =
      (Functor.associator (reading X T) (pullback T f) (pullback T g)).symm ≪≫
        isoWhiskerRight (eqToIso (reading_pullback (T := T) f)) (pullback T g) ≪≫
        Functor.associator (LocallyFreePolynomialModels.pullbackFunctor f)
          (reading Y T) (pullback T g) ≪≫
        isoWhiskerLeft (LocallyFreePolynomialModels.pullbackFunctor f)
          (eqToIso (reading_pullback (T := T) g)) ≪≫
        (Functor.associator (LocallyFreePolynomialModels.pullbackFunctor f)
          (LocallyFreePolynomialModels.pullbackFunctor g) (reading Z T)).symm ≪≫
        isoWhiskerRight (LocallyFreePolynomialModels.pullbackComp f g) (reading Z T) :=
  comp_preserved (reading X T) (reading Y T) (reading Z T)
    (reading_pullback f) (reading_pullback g) (reading_pullback (g ≫ f))
    (LocallyFreePolynomialModels.pullbackComp f g) (pullbackComp f g) (reading_pullback_comp f g)

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
