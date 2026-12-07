import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-! # Coordinate extraction on the actual framed counit square

The primitive comparison is read on all coefficient algebras. The generator
comparison uses the actual rectangle of module maps: its two frames conjugate
the original square to equality on the finite free coordinate modules.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {X : Scheme.{u}} [IsAffine X] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
  {A A' : SheafPolynomialModel X S m d.toSheaf}
  {B B' : SheafPolynomialModel X T n e.toSheaf}

omit [IsAffine X] in
/-- A map commuting with two frames reads the identity natural family in
those frames. -/
private theorem freeChartCarrierNaturalsEquiv_eq_identity
    (a : A ⟶ A')
    (fa : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (fa' : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A'.str.carrier s)
    (frame : ∀ s, (fa s).hom ≫ a.onSort s = (fa' s).hom) :
    freeChartCarrierNaturalsEquiv m m A.str.carrier A'.str.carrier fa fa' id a.onSort =
      identityLinearStateFamily Γ(X, ⊤) m := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [freeChartCarrierNaturalsEquiv_apply, StateMatrices.matrices_toNatural,
    identityLinearStateFamily_matrices]
  funext s
  rw [freeChartCarrierMatricesEquiv_apply, freeChartLinearMapMatrixEquiv_apply,
    ← Category.assoc, frame s]
  change freeSheafLinearMapMatrixEquiv X (m s) (m s) ((fa' s).hom ≫ (fa' s).inv) = 1
  rw [Iso.hom_inv_id]
  exact freeSheafLinearMapMatrix_id X (m s)

/-- If the whole native comparison on each test has identity carrier maps,
all corresponding primitives agree as natural operations. -/
private theorem naturalModel_eq_of_identity_hom {R : Type u} [CommRing R]
    {N N' : NaturalModel R S m}
    (h : ∀ (K : Type u) [CommRing K] [Algebra R K], N.evaluate K ⟶ N'.evaluate K)
    (carrier : ∀ (K : Type u) [CommRing K] [Algebra R K], (h K).hom.onSort = fun _ => id) :
    N = N' := by
  apply Subtype.ext
  apply NaturalStructure.eq_of_operations_eq
  · intro K _ _ op xs
    simpa only [carrier, Assignment.map_id] using (h K).hom.total_comm op xs
  · intro K _ _ q xs
    simpa only [carrier, Assignment.map_id] using (h K).hom.quantity_comm q xs

/-- A primitive-preserving map commuting with the original frames identifies
the full natural models extracted from those frames. -/
theorem SheafPolynomialModel.toChartNaturalModel_eq_of_framed_hom
    (a : A ⟶ A')
    (fa : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (fa' : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A'.str.carrier s)
    (frame : ∀ s, (fa s).hom ≫ a.onSort s = (fa' s).hom) :
    SheafPolynomialModel.toChartNaturalModel d A fa =
      SheafPolynomialModel.toChartNaturalModel d A' fa' := by
  have family := freeChartCarrierNaturalsEquiv_eq_identity d a fa fa' frame
  let h (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R] :
      (SheafPolynomialModel.toChartNaturalModel d A fa).evaluate R ⟶
        (SheafPolynomialModel.toChartNaturalModel d A' fa').evaluate R :=
    (A.freeChartTestModelIso d fa R).inv ≫
      a.toNativeModelHom (Spec (.of R)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R) ≫
      (A'.freeChartTestModelIso d fa' R).hom
  apply naturalModel_eq_of_identity_hom h
  intro R _ _
  funext s x
  let f := sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R
  let c := freeChartCarrierPointEquiv m A.str.carrier fa R s
  let c' := freeChartCarrierPointEquiv m A'.str.carrier fa' R s
  change c' ((A.freeChartTestModelIso d fa R).inv.hom.onSort s x ≫
    (Scheme.Modules.pullback f).map (a.onSort s)) = x
  rw [SheafPolynomialModel.freeChartTestModelIso_inv_apply]
  have reads := freeChartCarrierNaturalsEquiv_point m m A.str.carrier A'.str.carrier
    fa fa' id a.onSort R s (c.symm x)
  rw [family, identityLinearStateFamily_apply] at reads
  exact reads.symm.trans (c.apply_symm_apply x)

/-- A square commuting with its frame maps conjugates to equality. -/
private theorem framedSquare_eq {C : Type*} [Category C] {E F U U' V V' : C}
    (a : U ⟶ U') (b : V ⟶ V') (H : U ⟶ V) (K : U' ⟶ V')
    (fu : E ≅ U) (fu' : E ≅ U') (fv : F ≅ V) (fv' : F ≅ V')
    (hu : fu.hom ≫ a = fu'.hom) (hv : fv.hom ≫ b = fv'.hom)
    (square : H ≫ b = a ≫ K) :
    fu.hom ≫ H ≫ fv.inv = fu'.hom ≫ K ≫ fv'.inv := by
  have inv : fv.inv = b ≫ fv'.inv := by
    apply (cancel_epi fv.hom).1
    rw [Iso.hom_inv_id, ← Category.assoc, hv, Iso.hom_inv_id]
  rw [inv, ← Category.assoc H, square]
  simp only [← Category.assoc, hu]

/-- A commuting square on actual sheaf maps makes the extracted whole
natural state families equal when both endpoint maps commute with the frames. -/
theorem freeChartChangeEquiv_eq_of_framed_square
    (i : Interpretation S T) (a : A ⟶ A') (b : B ⟶ B')
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange i A' B')
    (fa : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (fa' : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A'.str.carrier s)
    (fb : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (n s) ≅ B.str.carrier s)
    (fb' : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (n s) ≅ B'.str.carrier s)
    (frameA : ∀ s, (fa s).hom ≫ a.onSort s = (fa' s).hom)
    (frameB : ∀ s, (fb s).hom ≫ b.onSort s = (fb' s).hom)
    (square : ∀ s, H.onSort s ≫ b.onSort (i.onSort s) = a.onSort s ≫ K.onSort s) :
    (freeChartChangeEquiv d e A B fa fb i H).val =
      (freeChartChangeEquiv d e A' B' fa' fb' i K).val := by
  change freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier fa fb i.onSort H.onSort =
    freeChartCarrierNaturalsEquiv m n A'.str.carrier B'.str.carrier fa' fb' i.onSort K.onSort
  rw [freeChartCarrierNaturalsEquiv_apply, freeChartCarrierNaturalsEquiv_apply]
  apply congrArg StateMatrices.toNatural
  funext s
  rw [freeChartCarrierMatricesEquiv_apply, freeChartCarrierMatricesEquiv_apply,
    freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply]
  exact congrArg (freeSheafLinearMapMatrixEquiv X (m s) (n (i.onSort s)))
    (framedSquare_eq (a.onSort s) (b.onSort (i.onSort s)) (H.onSort s) (K.onSort s)
      (fa s) (fa' s) (fb (i.onSort s)) (fb' (i.onSort s))
      (frameA s) (frameB (i.onSort s)) (square s))

end SHIGURE.PolynomialRealizations
