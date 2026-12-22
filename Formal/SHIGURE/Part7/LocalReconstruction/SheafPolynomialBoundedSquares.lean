import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialBoundedEmbeddings

/-! # Components of the bounded reconstruction squares

## Implementation notes

Project the retained comparison through the full subcategory inclusion.
The equality of functors for reading can transport both endpoints on
models. On each carrier it inserts two identities. For comparison cells
we can thus reuse the module components computed before fixing the bounds.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor PolynomialRealizations

noncomputable section

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
  {A B C : Bounded X T rank d}

/-- The module arrow tested on each sort of a comparison of bounded tables. -/
def boundedOnSort (H : A ⟶ B) (s : T.signature.SortType) :
    A.obj.data.carrier s ⟶ B.obj.data.carrier s := onSort H.hom s

/-- The underlying linear maps determine the entire bounded comparison. -/
theorem boundedOnSort_ext {H K : A ⟶ B}
    (same : ∀ s, boundedOnSort H s = boundedOnSort K s) : H = K :=
  ObjectProperty.hom_ext _ (onSort_ext same)

/-- Composition in the bounded category retains the original componentwise order. -/
theorem bounded_comp_onSort (H : A ⟶ B) (K : B ⟶ C) (s) :
    boundedOnSort (H ≫ K) s = boundedOnSort H s ≫ boundedOnSort K s :=
  comp_onSort H.hom K.hom s

/-- Transport in the full subcategory projects to transport of carriers. -/
theorem bounded_eqToHom_onSort (h : A = B) (s) :
    boundedOnSort (eqToHom h) s = eqToHom (congrArg (fun a => a.obj.data.carrier s) h) := by
  subst B
  exact id_onSort A.obj s

/-- Assembly acts on the original module maps at fixed rank and degree. -/
theorem boundedAssembly_onSort (H : A ⟶ B) (s) :
    ((boundedAssembly X T rank d).map H).onSort s = boundedOnSort H s := rfl

/-- The full subcategory comparison has the original coefficient unit on each sort. -/
theorem boundedPullbackId_hom_onSort (A : Bounded X T rank d) (s) :
    boundedOnSort ((boundedPullbackId X T rank d).hom.app A) s =
      (Scheme.Modules.pullbackId X).hom.app (A.obj.data.carrier s) :=
  pullbackId_hom_onSort A.obj s

/-- Retained composition acts by the actual module pullback comparison. -/
theorem boundedPullbackComp_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : Bounded X T rank d) (s) :
    boundedOnSort ((boundedPullbackComp T rank d f g).hom.app A) s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.obj.data.carrier s) :=
  pullbackComp_hom_onSort f g A.obj s

variable {M N : SheafPolynomialModel X T rank d}

/-- Transport in Part 3 also projects to transport of carriers. -/
theorem model_eqToHom_onSort (h : M = N) (s) :
    (eqToHom h).onSort s = eqToHom (congrArg (fun m => m.str.carrier s) h) := by
  subst N
  rfl

/-- Reading the entire arrow preserves each linear component even though
the equality of functors transports both model endpoints. -/
theorem onSort_boundedReading (H : M ⟶ N) (s) :
    boundedOnSort ((boundedReading X T rank d).map H) s = H.onSort s := by
  have e := CategoryTheory.Functor.congr_hom (boundedReading_forget X rank d) H
  have a := congrArg (fun k => onSort k s) e
  simp only [comp_onSort, eqToHom_onSort, Functor.comp_map, onSort_reading] at a
  exact a.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Assembly sends the table unit to the semantic unit through the comparison square. -/
theorem boundedAssembly_pullback_id (A : Bounded X T rank d) :
    (eqToHom (boundedPullback_assembly (T := T) rank d (𝟙 X))).app A ≫
        (sheafPolynomialModelPullbackId X).hom.app ((boundedAssembly X T rank d).obj A) =
      (boundedAssembly X T rank d).map ((boundedPullbackId X T rank d).hom.app A) := by
  apply SheafPolynomialHom.ext
  funext s
  rw [sheafPolynomial_comp_onSort, eqToHom_app,
    model_eqToHom_onSort, sheafPolynomialModelPullbackId_hom_onSort,
    boundedAssembly_onSort, boundedPullbackId_hom_onSort]
  exact Category.id_comp _

/-- Reading compares the original unit with the local unit on every model. -/
theorem boundedReading_pullback_id (A : SheafPolynomialModel X T rank d) :
    (eqToHom (boundedReading_pullback (T := T) rank d (𝟙 X))).app A ≫
        (boundedReading X T rank d).map ((sheafPolynomialModelPullbackId X).hom.app A) =
      (boundedPullbackId X T rank d).hom.app ((boundedReading X T rank d).obj A) := by
  apply boundedOnSort_ext
  intro s
  rw [bounded_comp_onSort, eqToHom_app, bounded_eqToHom_onSort, onSort_boundedReading,
    sheafPolynomialModelPullbackId_hom_onSort, boundedPullbackId_hom_onSort]
  exact Category.id_comp _

/-- On an arbitrary table the two routes from iterated pullback to the
single pullback of its assembly agree as Part 3 comparison arrows. -/
theorem boundedAssembly_pullback_comp (f : Y ⟶ X) (g : Z ⟶ Y) (A : Bounded X T rank d) :
    (boundedAssembly Z T rank d).map ((boundedPullbackComp T rank d f g).hom.app A) ≫
        (eqToHom (boundedPullback_assembly (T := T) rank d (g ≫ f))).app A =
      (eqToHom (boundedPullback_assembly (T := T) rank d g)).app ((boundedPullback T rank d f).obj A) ≫
        (sheafPolynomialModelPullback g).map
          ((eqToHom (boundedPullback_assembly (T := T) rank d f)).app A) ≫
        (sheafPolynomialModelPullbackComp (T := T) f g).hom.app ((boundedAssembly X T rank d).obj A) := by
  apply SheafPolynomialHom.ext
  funext s
  rw [sheafPolynomial_comp_onSort, sheafPolynomial_comp_onSort,
    sheafPolynomial_comp_onSort, eqToHom_app, eqToHom_app, eqToHom_app,
    eqToHom_map, model_eqToHom_onSort,
    model_eqToHom_onSort, model_eqToHom_onSort,
    sheafPolynomialModelPullbackComp_hom_onSort, boundedAssembly_onSort,
    boundedPullbackComp_hom_onSort]
  exact (Category.comp_id _).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- Reading the semantic composition is the composite of the two reading
squares with the composition on tables, including the three transports. -/
theorem boundedReading_pullback_comp (f : Y ⟶ X) (g : Z ⟶ Y) (A : SheafPolynomialModel X T rank d) :
    (boundedPullbackComp T rank d f g).hom.app ((boundedReading X T rank d).obj A) ≫
        (eqToHom (boundedReading_pullback (T := T) rank d (g ≫ f))).app A =
      (boundedPullback T rank d g).map ((eqToHom (boundedReading_pullback (T := T) rank d f)).app A) ≫
        (eqToHom (boundedReading_pullback (T := T) rank d g)).app
          ((sheafPolynomialModelPullback (T := T) f).obj A) ≫
        (boundedReading Z T rank d).map ((sheafPolynomialModelPullbackComp (T := T) f g).hom.app A) := by
  apply boundedOnSort_ext
  intro s
  simp only [bounded_comp_onSort, eqToHom_app, eqToHom_map, bounded_eqToHom_onSort,
    boundedPullbackComp_hom_onSort, onSort_boundedReading, sheafPolynomialModelPullbackComp_hom_onSort]
  exact (Category.comp_id _).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- The unit of the table pseudofunctor is carried to the original unit by assembly. -/
theorem boundedAssembly_pullback_id_iso (X : Scheme.{u})
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    eqToIso (boundedPullback_assembly (T := T) rank d (𝟙 X)) ≪≫
        isoWhiskerLeft (boundedAssembly X T rank d) (sheafPolynomialModelPullbackId X) =
      isoWhiskerRight (boundedPullbackId X T rank d) (boundedAssembly X T rank d) :=
  inverse_unit (boundedAssembly X T rank d) (boundedPullback_assembly (T := T) rank d (𝟙 X))
    (boundedPullbackId X T rank d) (sheafPolynomialModelPullbackId X) boundedAssembly_pullback_id

/-- Reading identifies the original unit with the table unit, with its endpoint transport. -/
theorem boundedReading_pullback_id_iso (X : Scheme.{u})
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    eqToIso (boundedReading_pullback (T := T) rank d (𝟙 X)) ≪≫
        isoWhiskerRight (sheafPolynomialModelPullbackId X) (boundedReading X T rank d) =
      isoWhiskerLeft (boundedReading X T rank d) (boundedPullbackId X T rank d) :=
  unit_preserved (boundedReading X T rank d) (boundedReading_pullback (T := T) rank d (𝟙 X))
    (sheafPolynomialModelPullbackId X) (boundedPullbackId X T rank d) boundedReading_pullback_id

/-- The assembled composition agrees with the two successive assembly squares. -/
theorem boundedAssembly_pullback_comp_iso
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
    (f : Y ⟶ X) (g : Z ⟶ Y) :
    isoWhiskerRight (boundedPullbackComp T rank d f g) (boundedAssembly Z T rank d) ≪≫
        eqToIso (boundedPullback_assembly (T := T) rank d (g ≫ f)) =
      isoWhiskerLeft (boundedPullback T rank d f)
        (eqToIso (boundedPullback_assembly (T := T) rank d g)) ≪≫
        isoWhiskerRight (eqToIso (boundedPullback_assembly (T := T) rank d f))
          (sheafPolynomialModelPullback g) ≪≫
        isoWhiskerLeft (boundedAssembly X T rank d) (sheafPolynomialModelPullbackComp f g) :=
  inverse_comp (boundedAssembly X T rank d) (boundedAssembly Y T rank d) (boundedAssembly Z T rank d)
    (boundedPullback_assembly (T := T) rank d f) (boundedPullback_assembly (T := T) rank d g)
    (boundedPullback_assembly (T := T) rank d (g ≫ f)) (boundedPullbackComp T rank d f g)
    (sheafPolynomialModelPullbackComp f g) (boundedAssembly_pullback_comp f g)

/-- Reading preserves the original composition isomorphism of Part 3. -/
theorem boundedReading_pullback_comp_iso
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
    (f : Y ⟶ X) (g : Z ⟶ Y) :
    isoWhiskerLeft (boundedReading X T rank d) (boundedPullbackComp T rank d f g) ≪≫
        eqToIso (boundedReading_pullback (T := T) rank d (g ≫ f)) =
      (Functor.associator (boundedReading X T rank d)
        (boundedPullback T rank d f) (boundedPullback T rank d g)).symm ≪≫
        isoWhiskerRight (eqToIso (boundedReading_pullback (T := T) rank d f))
          (boundedPullback T rank d g) ≪≫
        Functor.associator (sheafPolynomialModelPullback f)
          (boundedReading Y T rank d) (boundedPullback T rank d g) ≪≫
        isoWhiskerLeft (sheafPolynomialModelPullback f)
          (eqToIso (boundedReading_pullback (T := T) rank d g)) ≪≫
        (Functor.associator (sheafPolynomialModelPullback f)
          (sheafPolynomialModelPullback g) (boundedReading Z T rank d)).symm ≪≫
        isoWhiskerRight (sheafPolynomialModelPullbackComp f g) (boundedReading Z T rank d) :=
  comp_preserved (boundedReading X T rank d) (boundedReading Y T rank d) (boundedReading Z T rank d)
    (boundedReading_pullback (T := T) rank d f) (boundedReading_pullback (T := T) rank d g)
    (boundedReading_pullback (T := T) rank d (g ≫ f))
    (sheafPolynomialModelPullbackComp f g) (boundedPullbackComp T rank d f g)
    (boundedReading_pullback_comp f g)

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
