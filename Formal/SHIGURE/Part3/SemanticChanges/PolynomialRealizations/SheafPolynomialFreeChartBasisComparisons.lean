import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisSheafAutomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels

/-! # Actual free-chart isomorphisms and the existing full basis comparisons

The general state-map classification remains rectangular. This file uses the
same chosen finite ranks only for the existing basis-change ambient. Original
module-sheaf isomorphisms are first conjugated by their actual independent
frames, then classified by the established full general-linear correspondence.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X : Scheme.{u}}

section FramedIsomorphisms
variable {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E F : sig.SortType → X.Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ F s)

/-- Every whole family of original isomorphisms is classified by the existing full GL family in the actual chosen frames. -/
def freeChartCarrierIsoBasisEquiv :
    (∀ s, E s ≅ F s) ≃ PolynomialBasisFamily Γ(X, ⊤) rank where
  toFun a := (polynomialBasisSheafAutomorphismMulEquiv X rank).symm
    (fun s => source s ≪≫ a s ≪≫ (target s).symm)
  invFun G := fun s => (source s).symm ≪≫
    polynomialBasisSheafAutomorphismMulEquiv X rank G s ≪≫ target s
  left_inv a := by
    change (fun s => (source s).symm ≪≫
      polynomialBasisSheafAutomorphismMulEquiv X rank
        ((polynomialBasisSheafAutomorphismMulEquiv X rank).symm
          (fun t => source t ≪≫ a t ≪≫ (target t).symm)) s ≪≫ target s) = a
    rw [(polynomialBasisSheafAutomorphismMulEquiv X rank).apply_symm_apply]
    funext s
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv G := by
    apply (polynomialBasisSheafAutomorphismMulEquiv X rank).injective
    change polynomialBasisSheafAutomorphismMulEquiv X rank
      ((polynomialBasisSheafAutomorphismMulEquiv X rank).symm
        (fun s => source s ≪≫ ((source s).symm ≪≫
          polynomialBasisSheafAutomorphismMulEquiv X rank G s ≪≫ target s) ≪≫
            (target s).symm)) = _
    rw [(polynomialBasisSheafAutomorphismMulEquiv X rank).apply_symm_apply]
    funext s
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Extracting the full GL family retains precisely the raw rectangular-map matrices at every original index. -/
theorem freeChartCarrierIsoBasisEquiv_matrices (a : ∀ s, E s ≅ F s) :
    (freeChartCarrierIsoBasisEquiv rank E F source target a).matrices =
      freeChartCarrierMatricesEquiv rank rank E F source target id (fun s => (a s).hom) := by
  funext s i j
  change (polynomialBasisSheafAutomorphismMulEquiv X rank).symm
      (fun t => source t ≪≫ a t ≪≫ (target t).symm) s i j =
    freeChartLinearMapMatrixEquiv (source s) (target s) (a s).hom i j
  rw [freeChartLinearMapMatrixEquiv_apply, freeSheafLinearMapMatrix_globalBasis]
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using
    polynomialBasisSheafAutomorphism_extract X rank
      (fun t => source t ≪≫ a t ≪≫ (target t).symm) s i j

/-- The full GL forward natural family is the same entire original sheaf-map family in the all-H correspondence. -/
theorem freeChartCarrierIsoBasisEquiv_natural (a : ∀ s, E s ≅ F s) :
    (freeChartCarrierIsoBasisEquiv rank E F source target a).natural =
      freeChartCarrierNaturalsEquiv rank rank E F source target id (fun s => (a s).hom) := by
  change (freeChartCarrierIsoBasisEquiv rank E F source target a).matrices.toNatural = _
  rw [freeChartCarrierIsoBasisEquiv_matrices, freeChartCarrierNaturalsEquiv_apply]

/-- Reconstructing an arbitrary full GL family recovers its whole original sheaf isomorphisms. -/
theorem freeChartCarrierIsoBasisEquiv_left_inv (a : ∀ s, E s ≅ F s) :
    (freeChartCarrierIsoBasisEquiv rank E F source target).symm
      (freeChartCarrierIsoBasisEquiv rank E F source target a) = a :=
  (freeChartCarrierIsoBasisEquiv rank E F source target).symm_apply_apply a

/-- Every full GL family is recovered from the reconstructed original actual isomorphisms. -/
theorem freeChartCarrierIsoBasisEquiv_right_inv (G : PolynomialBasisFamily Γ(X, ⊤) rank) :
    freeChartCarrierIsoBasisEquiv rank E F source target
      ((freeChartCarrierIsoBasisEquiv rank E F source target).symm G) = G :=
  (freeChartCarrierIsoBasisEquiv rank E F source target).apply_symm_apply G

end FramedIsomorphisms


section RawSquares
variable [IsAffine X] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → X.Modules) (F : tau.SortType → X.Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType)

/-- A square of arbitrary original rectangular maps is exactly its native square on every coefficient algebra, in the actual frames. -/
theorem freeChartCarrierSquare_iff
    (H K : ∀ s, E s ⟶ F (sortMap s))
    (a : ∀ s, E s ⟶ E s) (b : ∀ t, F t ⟶ F t) :
    (∀ s, H s ≫ b (sortMap s) = a s ≫ K s) ↔
      ∀ (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R] (s : sig.SortType) (x : Fin (m s) → R),
        (freeChartCarrierNaturalsEquiv m n E F source target sortMap K).app R s
          ((freeChartCarrierNaturalsEquiv m m E E source source id a).app R s x) =
        (freeChartCarrierNaturalsEquiv n n F F target target id b).app R (sortMap s)
          ((freeChartCarrierNaturalsEquiv m n E F source target sortMap H).app R s x) := by
  constructor
  · intro square R _ _ s x
    obtain ⟨y, rfl⟩ := (freeChartCarrierPointEquiv m E source R s).surjective x
    rw [freeChartCarrierNaturalsEquiv_point m m E E source source id a R s y]
    simp only [id_eq]
    rw [freeChartCarrierNaturalsEquiv_point m n E F source target sortMap K,
      freeChartCarrierNaturalsEquiv_point m n E F source target sortMap H]
    have bPoint := freeChartCarrierNaturalsEquiv_point (X := X) (sig := tau) (tau := tau)
      n n F F target target id b R (sortMap s)
      (y ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (H s))
    simp only [id_eq] at bPoint
    have point := congrArg (fun k : E s ⟶ F (sortMap s) =>
      y ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map k) (square s)
    have raw :
        (y ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (a s)) ≫
            (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (K s) =
          (y ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (H s)) ≫
            (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (b (sortMap s)) := by
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using point.symm
    exact (congrArg (freeChartCarrierPointEquiv n F target R (sortMap s)) raw).trans bPoint.symm
  · intro square
    have same : (fun s => H s ≫ b (sortMap s)) = (fun s => a s ≫ K s) := by
      apply (freeChartCarrierNaturalsEquiv m n E F source target sortMap).injective
      apply NaturalLinearStateFamily.ext
      intro R _ _ s x
      obtain ⟨y, rfl⟩ := (freeChartCarrierPointEquiv m E source R s).surjective x
      rw [freeChartCarrierNaturalsEquiv_point, freeChartCarrierNaturalsEquiv_point]
      have point := square R s (freeChartCarrierPointEquiv m E source R s y)
      rw [freeChartCarrierNaturalsEquiv_point m m E E source source id a R s y] at point
      simp only [id_eq] at point
      rw [freeChartCarrierNaturalsEquiv_point m n E F source target sortMap K,
        freeChartCarrierNaturalsEquiv_point m n E F source target sortMap H] at point
      have bPoint := freeChartCarrierNaturalsEquiv_point (X := X) (sig := tau) (tau := tau)
        n n F F target target id b R (sortMap s)
        (y ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (H s))
      simp only [id_eq] at bPoint
      have normalized := point.trans bPoint
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using normalized.symm
    exact fun s => congrFun same s

end RawSquares

section SharedIdentity
variable {sig : Signature.{u}} (rank : sig.SortType → ℕ) (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)

/-- A unit GL component reconstructs the actual shared carrier identity in its chosen frame. -/
theorem freeChartCarrierIsoBasisEquiv_symm_component_one
    (G : PolynomialBasisFamily Γ(X, ⊤) rank) (s : sig.SortType) (same : G s = 1) :
    ((freeChartCarrierIsoBasisEquiv rank E E frame frame).symm G s).hom = 𝟙 (E s) := by
  change (frame s).inv ≫
    ((RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv X (rank s)).symm (G s)).hom ≫
      (frame s).hom = 𝟙 (E s)
  rw [same, map_one]
  change (frame s).inv ≫ 𝟙 _ ≫ (frame s).hom = 𝟙 (E s)
  rw [Category.id_comp, Iso.inv_hom_id]

end SharedIdentity

section ExistingComparisons
variable [IsAffine X] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
    {E₁ : I₁ → ActualPolynomialEquation sig₁}
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
    {D : MovingFixedData Γ(X, ⊤) i m n K ρ}
    (E : sig₀.SortType → X.Modules) (F : sig₁.SortType → X.Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ F t)
    {p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- Every independent comparison in the existing full GL classification reconstructs a square of the entire original sheaf maps. -/
theorem freeChart_basisComparison_rawSquare (c : NaturalLinearComparison p q) :
    let H := (freeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm p.change.val.val
    let L := (freeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm q.change.val.val
    let a := (freeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily
    let b := (freeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily
    ∀ s, H s ≫ (b (i.onSort s)).hom = (a s).hom ≫ L s := by
  dsimp only
  apply (freeChartCarrierSquare_iff m n E F source target i.onSort
    ((freeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm p.change.val.val)
    ((freeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm q.change.val.val)
    (fun s => ((freeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily s).hom)
    (fun t => ((freeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily t).hom)).2
  have sourceReading := freeChartCarrierIsoBasisEquiv_natural m E E source source
    ((freeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily)
  rw [(freeChartCarrierIsoBasisEquiv m E E source source).apply_symm_apply,
    NaturalLinearStateIso.toBasisFamily_natural] at sourceReading
  have targetReading := freeChartCarrierIsoBasisEquiv_natural n F F target target
    ((freeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily)
  rw [(freeChartCarrierIsoBasisEquiv n F F target target).apply_symm_apply,
    NaturalLinearStateIso.toBasisFamily_natural] at targetReading
  intro R _ _ s x
  rw [(freeChartCarrierNaturalsEquiv m n E F source target i.onSort).apply_symm_apply,
    (freeChartCarrierNaturalsEquiv m n E F source target i.onSort).apply_symm_apply,
    ← sourceReading, ← targetReading]
  exact c.comm R s x

omit [IsAffine X] in
/-- The original shared source identity is retained by reconstruction of every full native comparison. -/
theorem freeChart_basisComparison_source_fixed (c : NaturalLinearComparison p q) (s : K.SortType) :
    ((freeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily (D.sourceNames.val.onSort s)).hom =
        𝟙 (E (D.sourceNames.val.onSort s)) :=
  freeChartCarrierIsoBasisEquiv_symm_component_one m E source _ _
    (c.sourceIso.toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq _ (fun R _ _ => c.source_fixed R s))

omit [IsAffine X] in
/-- The original shared target identity is retained independently at the other endpoint. -/
theorem freeChart_basisComparison_target_fixed (c : NaturalLinearComparison p q) (s : K.SortType) :
    ((freeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily (D.targetNames.val.onSort s)).hom =
        𝟙 (F (D.targetNames.val.onSort s)) :=
  freeChartCarrierIsoBasisEquiv_symm_component_one n F target _ _
    (c.targetIso.toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq _ (fun R _ _ => c.target_fixed R s))

/-- The existing action-groupoid equivalence maps every action arrow to a comparison whose full reconstructed original sheaf square holds. -/
theorem freeChart_basedChangeAction_rawSquare
    {p q : MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D)}
    (c : p ⟶ q) :
    let native := (basedChangeActionEquivalence (E₀ := E₀) (E₁ := E₁)
      (d₀ := d₀) (d₁ := d₁) (D := D)).functor.map c
    let H := (freeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm p.point.change.val.val
    let L := (freeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm q.point.change.val.val
    let a := (freeChartCarrierIsoBasisEquiv m E E source source).symm
      native.sourceIso.toNaturalLinearStateIso.toBasisFamily
    let b := (freeChartCarrierIsoBasisEquiv n F F target target).symm
      native.targetIso.toNaturalLinearStateIso.toBasisFamily
    ∀ s, H s ≫ (b (i.onSort s)).hom = (a s).hom ≫ L s :=
  freeChart_basisComparison_rawSquare E F source target
    ((basedChangeActionEquivalence (E₀ := E₀) (E₁ := E₁)
      (d₀ := d₀) (d₁ := d₁) (D := D)).functor.map c)

end ExistingComparisons


/-- The existing entrywise full-GL transport is a whole equivalence through any coefficient-ring isomorphism. -/
def PolynomialBasisFamily.ringEquiv {R R' : Type u} [CommRing R] [CommRing R']
    {σ : Type u} (rank : σ → ℕ) (a : R ≃+* R') :
    PolynomialBasisFamily R rank ≃ PolynomialBasisFamily R' rank where
  toFun := PolynomialBasisFamily.mapRing a.toRingHom
  invFun := PolynomialBasisFamily.mapRing a.symm.toRingHom
  left_inv G := by
    funext s
    apply Units.ext
    funext j k
    exact a.symm_apply_apply (G s j k)
  right_inv G := by
    funext s
    apply Units.ext
    funext j k
    exact a.apply_symm_apply (G s j k)

section SpectrumIsomorphisms
variable {R : Type u} [CommRing R] {sig : Signature.{u}}
    (rank : sig.SortType → ℕ)
    (E F : sig.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ F s)

/-- Original spectrum-carrier isomorphisms correspond to the full GL family over the original ring, through the actual global-sections ring isomorphism. -/
def specFreeChartCarrierIsoBasisEquiv :
    (∀ s, E s ≅ F s) ≃ PolynomialBasisFamily R rank :=
  (freeChartCarrierIsoBasisEquiv rank E F source target).trans
    (PolynomialBasisFamily.ringEquiv rank (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv)

/-- Scalar-normalized full-GL evaluation is exactly the original whole sheaf-map family in the normalized all-H equivalence. -/
theorem specFreeChartCarrierIsoBasisEquiv_natural (a : ∀ s, E s ≅ F s) :
    (specFreeChartCarrierIsoBasisEquiv rank E F source target a).natural =
      specFreeChartCarrierNaturalsEquiv rank rank E F source target id (fun s => (a s).hom) := by
  change (PolynomialBasisFamily.mapRing
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
      (freeChartCarrierIsoBasisEquiv rank E F source target a)).natural = _
  rw [PolynomialBasisFamily.mapRing_natural, freeChartCarrierIsoBasisEquiv_natural,
    specFreeChartCarrierNaturalsEquiv_apply]

end SpectrumIsomorphisms

/-- Extracting an original carrier-isomorphism family in its old frames and
reconstructing it in independent common frames gives the original five-factor
frame conjugation, at every sort, over an arbitrary coefficient ring. -/
theorem specFreeChartCarrierIsoBasisEquiv_reframe_hom
    {R : Type u} [CommRing R] {sig : Signature.{u}}
    (rank : sig.SortType → ℕ)
    (A B E F : sig.SortType → (Spec (.of R)).Modules)
    (oldSource : ∀ s, RealizationFamilies.Marked.freeModuleSheaf
      (Spec (.of R)) (rank s) ≅ A s)
    (oldTarget : ∀ s, RealizationFamilies.Marked.freeModuleSheaf
      (Spec (.of R)) (rank s) ≅ B s)
    (commonSource : ∀ s, RealizationFamilies.Marked.freeModuleSheaf
      (Spec (.of R)) (rank s) ≅ E s)
    (commonTarget : ∀ s, RealizationFamilies.Marked.freeModuleSheaf
      (Spec (.of R)) (rank s) ≅ F s)
    (c : ∀ s, A s ≅ B s) (s : sig.SortType) :
    (((specFreeChartCarrierIsoBasisEquiv rank E F commonSource commonTarget).symm
      (specFreeChartCarrierIsoBasisEquiv rank A B oldSource oldTarget c)) s).hom =
      (commonSource s).inv ≫ (oldSource s).hom ≫ (c s).hom ≫
        (oldTarget s).inv ≫ (commonTarget s).hom := by
  change (((freeChartCarrierIsoBasisEquiv rank E F commonSource commonTarget).symm
    ((PolynomialBasisFamily.ringEquiv rank
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv).symm
      (PolynomialBasisFamily.ringEquiv rank
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
        (freeChartCarrierIsoBasisEquiv rank A B oldSource oldTarget c)))) s).hom = _
  rw [Equiv.symm_apply_apply]
  change (((commonSource s).symm ≪≫
    polynomialBasisSheafAutomorphismMulEquiv (Spec (.of R)) rank
      ((polynomialBasisSheafAutomorphismMulEquiv (Spec (.of R)) rank).symm
        (fun t => oldSource t ≪≫ c t ≪≫ (oldTarget t).symm)) s ≪≫
      commonTarget s).hom) = _
  rw [(polynomialBasisSheafAutomorphismMulEquiv (Spec (.of R)) rank).apply_symm_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]


/-- A fixed normalized GL component reconstructs the literal original shared spectrum-carrier identity. -/
theorem specFreeChartCarrierIsoBasisEquiv_symm_component_one
    {R : Type u} [CommRing R] {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (G : PolynomialBasisFamily R rank) (s : sig.SortType) (same : G s = 1) :
    ((specFreeChartCarrierIsoBasisEquiv rank E E frame frame).symm G s).hom = 𝟙 (E s) := by
  apply freeChartCarrierIsoBasisEquiv_symm_component_one rank E frame
    (PolynomialBasisFamily.mapRing
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom G) s
  change Matrix.GeneralLinearGroup.map
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom (G s) = 1
  rw [same, map_one]

section SpectrumSquares
variable {R : Type u} [CommRing R] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules) (F : tau.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType)

/-- The literal original spectrum-sheaf square is exactly the full native square over all algebras of the original ring. -/
theorem specFreeChartCarrierSquare_iff
    (H K : ∀ s, E s ⟶ F (sortMap s))
    (a : ∀ s, E s ⟶ E s) (b : ∀ t, F t ⟶ F t) :
    (∀ s, H s ≫ b (sortMap s) = a s ≫ K s) ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U] (s : sig.SortType) (x : Fin (m s) → U),
        (specFreeChartCarrierNaturalsEquiv m n E F source target sortMap K).app U s
          ((specFreeChartCarrierNaturalsEquiv m m E E source source id a).app U s x) =
        (specFreeChartCarrierNaturalsEquiv n n F F target target id b).app U (sortMap s)
          ((specFreeChartCarrierNaturalsEquiv m n E F source target sortMap H).app U s x) := by
  let MH := freeChartCarrierNaturalsEquiv m n E F source target sortMap H
  let MK := freeChartCarrierNaturalsEquiv m n E F source target sortMap K
  let MA := freeChartCarrierNaturalsEquiv m m E E source source id a
  let MB := freeChartCarrierNaturalsEquiv n n F F target target id b
  let scalar := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have hH := specFreeChartCarrierNaturalsEquiv_apply m n E F source target sortMap H
  have hK := specFreeChartCarrierNaturalsEquiv_apply m n E F source target sortMap K
  have hA := specFreeChartCarrierNaturalsEquiv_apply m m E E source source id a
  have hB := specFreeChartCarrierNaturalsEquiv_apply n n F F target target id b
  constructor
  · intro square U _ _ s x
    have native : MK.comp MA = MB.comp MH := by
      apply NaturalLinearStateFamily.ext
      intro V _ _ t y
      exact (freeChartCarrierSquare_iff m n E F source target sortMap H K a b).1 square V t y
    have mapped := congrArg (fun N : NaturalLinearStateFamily Γ(Spec (.of R), ⊤) sortMap m n =>
      N.semanticBaseChange scalar.toRingHom) native
    change (MK.semanticBaseChange scalar.toRingHom).comp (MA.semanticBaseChange scalar.toRingHom) =
      (MB.semanticBaseChange scalar.toRingHom).comp (MH.semanticBaseChange scalar.toRingHom) at mapped
    rw [← hK, ← hA, ← hB, ← hH] at mapped
    exact congrArg (fun N : NaturalLinearStateFamily R sortMap m n => N.app U s x) mapped
  · intro square
    have native : MK.comp MA = MB.comp MH := by
      apply NaturalLinearStateFamily.semanticBaseChange_injective scalar
      change (MK.semanticBaseChange scalar.toRingHom).comp (MA.semanticBaseChange scalar.toRingHom) =
        (MB.semanticBaseChange scalar.toRingHom).comp (MH.semanticBaseChange scalar.toRingHom)
      rw [← hK, ← hA, ← hB, ← hH]
      apply NaturalLinearStateFamily.ext
      intro U _ _ s x
      exact square U s x
    apply (freeChartCarrierSquare_iff m n E F source target sortMap H K a b).2
    intro U _ _ s x
    exact congrArg (fun N : NaturalLinearStateFamily Γ(Spec (.of R), ⊤) sortMap m n => N.app U s x) native

end SpectrumSquares

section SpectrumComparisons
variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
    {E₁ : I₁ → ActualPolynomialEquation sig₁}
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
    {D : MovingFixedData R i m n K ρ}
    (E : sig₀.SortType → (Spec (.of R)).Modules) (F : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    {p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- Every independent comparison in the existing full GL classification reconstructs a square of the entire original sheaf maps. -/
theorem specFreeChart_basisComparison_rawSquare (c : NaturalLinearComparison p q) :
    let H := (specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm p.change.val.val
    let L := (specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm q.change.val.val
    let a := (specFreeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily
    let b := (specFreeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily
    ∀ s, H s ≫ (b (i.onSort s)).hom = (a s).hom ≫ L s := by
  dsimp only
  apply (specFreeChartCarrierSquare_iff m n E F source target i.onSort
    ((specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm p.change.val.val)
    ((specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm q.change.val.val)
    (fun s => ((specFreeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily s).hom)
    (fun t => ((specFreeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily t).hom)).2
  have sourceReading := specFreeChartCarrierIsoBasisEquiv_natural m E E source source
    ((specFreeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily)
  rw [(specFreeChartCarrierIsoBasisEquiv m E E source source).apply_symm_apply,
    NaturalLinearStateIso.toBasisFamily_natural] at sourceReading
  have targetReading := specFreeChartCarrierIsoBasisEquiv_natural n F F target target
    ((specFreeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily)
  rw [(specFreeChartCarrierIsoBasisEquiv n F F target target).apply_symm_apply,
    NaturalLinearStateIso.toBasisFamily_natural] at targetReading
  intro R _ _ s x
  rw [(specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).apply_symm_apply,
    (specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).apply_symm_apply,
    ← sourceReading, ← targetReading]
  exact c.comm R s x

/-- The original shared source identity is retained by reconstruction of every full native comparison. -/
theorem specFreeChart_basisComparison_source_fixed (c : NaturalLinearComparison p q) (s : K.SortType) :
    ((specFreeChartCarrierIsoBasisEquiv m E E source source).symm
      c.sourceIso.toNaturalLinearStateIso.toBasisFamily (D.sourceNames.val.onSort s)).hom =
        𝟙 (E (D.sourceNames.val.onSort s)) :=
  specFreeChartCarrierIsoBasisEquiv_symm_component_one m E source _ _
    (c.sourceIso.toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq _ (fun R _ _ => c.source_fixed R s))

/-- The original shared target identity is retained independently at the other endpoint. -/
theorem specFreeChart_basisComparison_target_fixed (c : NaturalLinearComparison p q) (s : K.SortType) :
    ((specFreeChartCarrierIsoBasisEquiv n F F target target).symm
      c.targetIso.toNaturalLinearStateIso.toBasisFamily (D.targetNames.val.onSort s)).hom =
        𝟙 (F (D.targetNames.val.onSort s)) :=
  specFreeChartCarrierIsoBasisEquiv_symm_component_one n F target _ _
    (c.targetIso.toNaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq _ (fun R _ _ => c.target_fixed R s))

/-- The existing action-groupoid equivalence maps every action arrow to a comparison whose full reconstructed original sheaf square holds. -/
theorem specFreeChart_basedChangeAction_rawSquare
    {p q : MovingBasisActionGroupoid (E₀ := E₀) (E₁ := E₁) (d₀ := d₀) (d₁ := d₁) (D := D)}
    (c : p ⟶ q) :
    let native := (basedChangeActionEquivalence (E₀ := E₀) (E₁ := E₁)
      (d₀ := d₀) (d₁ := d₁) (D := D)).functor.map c
    let H := (specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm p.point.change.val.val
    let L := (specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort).symm q.point.change.val.val
    let a := (specFreeChartCarrierIsoBasisEquiv m E E source source).symm
      native.sourceIso.toNaturalLinearStateIso.toBasisFamily
    let b := (specFreeChartCarrierIsoBasisEquiv n F F target target).symm
      native.targetIso.toNaturalLinearStateIso.toBasisFamily
    ∀ s, H s ≫ (b (i.onSort s)).hom = (a s).hom ≫ L s :=
  specFreeChart_basisComparison_rawSquare E F source target
    ((basedChangeActionEquivalence (E₀ := E₀) (E₁ := E₁)
      (d₀ := d₀) (d₁ := d₁) (D := D)).functor.map c)

end SpectrumComparisons


/-- A lawful independent natural model isomorphism supplies the original identity-interpretation primitive change using the existing native-arrow correspondence. -/
private def freeChart_naturalIsoChange {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A B : NaturalModel R T rank} (c : NaturalLinearModelIso A B) :
    NaturalLinearPrimitiveChange (Interpretation.identity T) A B :=
  ⟨c.hom, by
    intro U _ _
    apply (SHIGURE.SemanticChanges.PrimitiveModelMap.preserves_iff_exists_modelHom
      (u := Interpretation.identity T) (A := A.evaluate U) (B := B.evaluate U) (c.hom.app U)).2
    refine ⟨ObjectProperty.homMk (c.structureMap U) ≫ eqToHom
      ((congrArg (fun F : Model T ⥤ Model T => F.obj (B.evaluate U))
        (Interpretation.pullback_identity T)).symm), ?_⟩
    intro s x
    simp only [Model.comp_apply, Model.eqToHom_apply]
    rfl⟩

section OriginalModelIsomorphisms
variable {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    (d e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) T rank e.toSheaf)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ B.str.carrier s)

/-- Every original preserving sheaf endpoint isomorphism generates a lawful native model isomorphism on all algebras, with its entire independent inverse. -/
def specFreeChartEndpointIsoToNatural
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B) :
    NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A source)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) e B target) where
  toNaturalLinearStateIso :=
    (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).toNaturalIso
  total_comm U _ _ f xs := by
    let H := specFreeChartChangeEquiv d e A B source target (Interpretation.identity T) c.toChange
    have family := specFreeChartCarrierIsoBasisEquiv_natural rank A.str.carrier B.str.carrier source target c.onSort
    have same := family.trans
      (specFreeChartChangeEquiv_carriers d e A B source target (Interpretation.identity T) c.toChange).symm
    change (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).natural.app U _
        (((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A source).evaluate U).obj.total f xs) =
      ((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) e B target).evaluate U).obj.total f (xs.map
          ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).natural.app U))
    rw [same]
    have readout : (H.realModelHom U).hom.onSort = H.val.app U :=
      funext (fun s => funext (fun x => NaturalLinearPrimitiveChange.realModelHom_apply H U s x))
    have comm := (H.realModelHom U).hom.total_comm f xs
    rw [readout] at comm
    exact comm
  quantity_comm U _ _ q xs := by
    let H := specFreeChartChangeEquiv d e A B source target (Interpretation.identity T) c.toChange
    have family := specFreeChartCarrierIsoBasisEquiv_natural rank A.str.carrier B.str.carrier source target c.onSort
    have same := family.trans
      (specFreeChartChangeEquiv_carriers d e A B source target (Interpretation.identity T) c.toChange).symm
    change (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).natural.app U _
        (((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A source).evaluate U).obj.quantity q xs) =
      ((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) e B target).evaluate U).obj.quantity q (xs.map
          ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).natural.app U))
    rw [same]
    have readout : (H.realModelHom U).hom.onSort = H.val.app U :=
      funext (fun s => funext (fun x => NaturalLinearPrimitiveChange.realModelHom_apply H U s x))
    have comm := (H.realModelHom U).hom.quantity_comm q xs
    rw [readout] at comm
    exact comm

/-- The entire native model isomorphism and the entire original sheaf endpoint isomorphism determine one another, retaining both inverse families and all primitive graphs. -/
def specFreeChartEndpointIsoEquiv :
    SheafPolynomialEndpointIso (Interpretation.identity T) A B ≃
      NaturalLinearModelIso
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A source)
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) e B target) where
  toFun := specFreeChartEndpointIsoToNatural d e A B source target
  invFun c := {
    onSort := (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).symm
      c.toNaturalLinearStateIso.toBasisFamily
    preserves := by
      apply (specFreeChart_preserves_iff d e A B source target (Interpretation.identity T) _).2
      have reading := specFreeChartCarrierIsoBasisEquiv_natural rank A.str.carrier B.str.carrier source target
        ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).symm
          c.toNaturalLinearStateIso.toBasisFamily)
      rw [(specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).apply_symm_apply,
        NaturalLinearStateIso.toBasisFamily_natural] at reading
      exact reading ▸ (freeChart_naturalIsoChange (R := R) (T := T) (rank := rank) c).property }
  left_inv c := by
    apply SheafPolynomialEndpointIso.ext
    change (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).symm
      ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).toNaturalIso.toBasisFamily) = c.onSort
    rw [PolynomialBasisFamily.toNaturalIso_toBasisFamily,
      (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).symm_apply_apply]
  right_inv c := by
    apply NaturalLinearModelIso.ext
    · change ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target
        ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).symm
          c.toNaturalLinearStateIso.toBasisFamily)).toNaturalIso).hom = c.hom
      rw [(specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).apply_symm_apply]
      exact congrArg NaturalLinearStateIso.hom
        (NaturalLinearStateIso.toBasisFamily_toNaturalIso c.toNaturalLinearStateIso)
    · change ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target
        ((specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).symm
          c.toNaturalLinearStateIso.toBasisFamily)).toNaturalIso).inv = c.inv
      rw [(specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target).apply_symm_apply]
      exact congrArg NaturalLinearStateIso.inv
        (NaturalLinearStateIso.toBasisFamily_toNaturalIso c.toNaturalLinearStateIso)

/-- The native forward model arrow reads every original actual sheaf-isomorphism component on every algebra over the original ring. -/
theorem specFreeChartEndpointIsoEquiv_hom_apply
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B)
    (U : Type u) [CommRing U] [Algebra R U] (s : T.signature.SortType) :
    letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    ∀ x : ModulePoint (A.str.carrier s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U),
      (((specFreeChartEndpointIsoEquiv d e A B source target c).modelIso U).hom.hom.onSort s
        (freeChartCarrierPointEquiv rank A.str.carrier source U s x)) =
        freeChartCarrierPointEquiv rank B.str.carrier target U s
          (x ≫ (Scheme.Modules.pullback
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (c.onSort s).hom) := by
  letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  intro x
  change (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier source target c.onSort).natural.app U s _ = _
  rw [specFreeChartCarrierIsoBasisEquiv_natural]
  exact specFreeChartCarrierNaturalsEquiv_point rank rank A.str.carrier B.str.carrier source target id
    (fun s => (c.onSort s).hom) U s x

/-- The complete independently generated inverse native model arrow reads the inverse of every original actual sheaf isomorphism. -/
theorem specFreeChartEndpointIsoEquiv_inv_apply
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B)
    (U : Type u) [CommRing U] [Algebra R U] (s : T.signature.SortType) :
    letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    ∀ x : ModulePoint (B.str.carrier s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U),
      (((specFreeChartEndpointIsoEquiv d e A B source target c).modelIso U).inv.hom.onSort s
        (freeChartCarrierPointEquiv rank B.str.carrier target U s x)) =
        freeChartCarrierPointEquiv rank A.str.carrier source U s
          (x ≫ (Scheme.Modules.pullback
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (c.onSort s).inv) := by
  letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  intro x
  let P := Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)
  have restore : (x ≫ P.map (c.onSort s).inv) ≫ P.map (c.onSort s).hom = x := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have forward := specFreeChartEndpointIsoEquiv_hom_apply d e A B source target c U s
    (x ≫ P.map (c.onSort s).inv)
  rw [restore] at forward
  change (specFreeChartEndpointIsoEquiv d e A B source target c).inv.app U s
      (freeChartCarrierPointEquiv rank B.str.carrier target U s x) = _
  calc
    _ = (specFreeChartEndpointIsoEquiv d e A B source target c).inv.app U s
        ((specFreeChartEndpointIsoEquiv d e A B source target c).hom.app U s
          (freeChartCarrierPointEquiv rank A.str.carrier source U s (x ≫ P.map (c.onSort s).inv))) :=
      congrArg ((specFreeChartEndpointIsoEquiv d e A B source target c).inv.app U s) forward.symm
    _ = _ := (specFreeChartEndpointIsoEquiv d e A B source target c).toNaturalLinearStateIso.inv_hom_apply U s _

end OriginalModelIsomorphisms


/-- Whole equality of the two original native model endpoints transports the established lawful isomorphism type without expanding Laws. -/
private def freeChart_isoTransportEquiv {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A A' B B' : NaturalModel R T rank} (ha : A = A') (hb : B = B') :
    NaturalLinearModelIso A B ≃ NaturalLinearModelIso A' B' := by
  cases ha
  cases hb
  exact Equiv.refl _

/-- Transporting the model endpoints retains both independent native state families. -/
private theorem freeChart_castNaturalIso_state {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A A' B B' : NaturalModel R T rank} (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A B) :
    (freeChart_isoTransportEquiv ha hb c).toNaturalLinearStateIso = c.toNaturalLinearStateIso := by
  cases ha
  cases hb
  rfl

/-- Inverse endpoint transport also retains both original independent native state families. -/
private theorem freeChart_isoTransportEquiv_symm_state {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A A' B B' : NaturalModel R T rank} (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A' B') :
    ((freeChart_isoTransportEquiv ha hb).symm c).toNaturalLinearStateIso = c.toNaturalLinearStateIso := by
  cases ha
  cases hb
  rfl

section ReconstructedModels
variable {R : Type u} [CommRing R] {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d e : PrimitiveDegreeBounds sig)
    (A B : NaturalModel R (equationTheory equations) rank)
    (boundedA : A.val.HasDegreeBounds d) (boundedB : B.val.HasDegreeBounds e)
    (E F : sig.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ F s)

/-- Independently supplied bounded native equation models and all their lawful native isomorphisms reconstruct the original carrier-sheaf endpoints and every original graph in both whole directions. -/
def specFreeChartReconstructedIsoEquiv :
    SheafPolynomialEndpointIso (Interpretation.identity (equationTheory equations))
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target) ≃ NaturalLinearModelIso A B :=
  (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory equations) (rank := rank) d e
    (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
    (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target) source target).trans
    (freeChart_isoTransportEquiv (R := R) (T := equationTheory equations) (rank := rank)
      (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations B e boundedB F target))

/-- The whole original endpoint isomorphism is recovered after native extraction and reconstruction, including both actual inverse sheaf maps. -/
theorem specFreeChartReconstructedIsoEquiv_left_inv
    (c : SheafPolynomialEndpointIso (Interpretation.identity (equationTheory equations))
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target)) :
    (specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target).symm
      (specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target c) = c :=
  (specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target).symm_apply_apply c

/-- Every independently supplied lawful native isomorphism is recovered as a whole, retaining forward and inverse primitive-preserving arrows. -/
theorem specFreeChartReconstructedIsoEquiv_right_inv (c : NaturalLinearModelIso A B) :
    specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target
      ((specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target).symm c) = c :=
  (specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target).apply_symm_apply c

/-- The two whole model roundtrips preserve both native state families, so the original forward and inverse point readouts survive reconstruction. -/
theorem specFreeChartReconstructedIsoEquiv_state
    (c : SheafPolynomialEndpointIso (Interpretation.identity (equationTheory equations))
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target)) :
    (specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target c).toNaturalLinearStateIso =
      (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory equations) (rank := rank) d e
        (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
        (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target) source target c).toNaturalLinearStateIso :=
  freeChart_castNaturalIso_state (R := R) (T := equationTheory equations) (rank := rank)
    (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations A d boundedA E source)
    (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations B e boundedB F target)
    (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory equations) (rank := rank) d e
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target) source target c)

/-- Inverse native reconstruction retains exactly the original GL-classified carrier sheaf isomorphisms, so every existing comparison square and fixed shared identity applies to the actual lawful endpoints. -/
theorem specFreeChartReconstructedIsoEquiv_symm_onSort (c : NaturalLinearModelIso A B) :
    ((specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target).symm c).onSort =
      (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig) rank E F source target).symm c.toNaturalLinearStateIso.toBasisFamily := by
  change (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig) rank E F source target).symm
    (((freeChart_isoTransportEquiv
      (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations B e boundedB F target)).symm c).toNaturalLinearStateIso.toBasisFamily) = _
  rw [freeChart_isoTransportEquiv_symm_state]

/-- The reconstructed lawful native forward family is precisely the normalized original sheaf-isomorphism action, at every sort and algebra. -/
theorem specFreeChartReconstructedIsoEquiv_hom_carriers
    (c : SheafPolynomialEndpointIso (Interpretation.identity (equationTheory equations))
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations B e boundedB F target)) :
    (specFreeChartReconstructedIsoEquiv (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target c).hom =
      specFreeChartCarrierNaturalsEquiv (R := R) (sig := sig) (tau := sig) rank rank E F source target id (fun s => (c.onSort s).hom) :=
  (congrArg NaturalLinearStateIso.hom
    (specFreeChartReconstructedIsoEquiv_state (R := R) (sig := sig) equations rank d e A B boundedA boundedB E F source target c)).trans
      (specFreeChartCarrierIsoBasisEquiv_natural rank E F source target c.onSort)

end ReconstructedModels


/-- A literal original shared carrier identity generates identity of the reconstructed native component on every original-ring algebra. -/
private theorem freeChart_reconstructedIso_fixes_component
    {R : Type u} [CommRing R] {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d e : PrimitiveDegreeBounds sig) (A B : NaturalModel R (equationTheory equations) rank)
    (boundedA : A.val.HasDegreeBounds d) (boundedB : B.val.HasDegreeBounds e)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (c : SheafPolynomialEndpointIso (Interpretation.identity (equationTheory equations))
      (NaturalModel.toSpecSheafOnCarriers rank equations A d boundedA E frame)
      (NaturalModel.toSpecSheafOnCarriers rank equations B e boundedB E frame))
    (s : sig.SortType) (fixed : (c.onSort s).hom = 𝟙 (E s))
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin (rank s) → U) :
    (specFreeChartReconstructedIsoEquiv equations rank d e A B boundedA boundedB E E frame frame c).hom.app U s x = x := by
  letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  obtain ⟨y, rfl⟩ := (freeChartCarrierPointEquiv rank E frame U s).surjective x
  have reading := specFreeChartReconstructedIsoEquiv_hom_carriers equations rank d e A B boundedA boundedB E E frame frame c
  have action := specFreeChartCarrierNaturalsEquiv_point rank rank E E frame frame id
    (fun s => (c.onSort s).hom) U s y
  let P := Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)
  have mapIdentity := P.map_id (E s)
  have restore : y ≫ P.map (c.onSort s).hom = y :=
    (congrArg (fun k : E s ⟶ E s => y ≫ P.map k) fixed).trans
      ((congrArg (fun k => y ≫ k) mapIdentity).trans (Category.comp_id y))
  exact (congrArg (fun H : NaturalLinearStateFamily R id rank rank => H.app U s
    (freeChartCarrierPointEquiv rank E frame U s y)) reading).trans
      (action.trans (congrArg (freeChartCarrierPointEquiv rank E frame U s) restore))

section RawComparisonProjections
variable {S T S' T' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
    {dA' : SheafPolynomialDegreeBounds S'.signature} {dB' : SheafPolynomialDegreeBounds T'.signature}
    {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}
    {A' : SheafPolynomialModel X S' m' dA'} {B' : SheafPolynomialModel X T' n' dB'}
    {a : Interpretation S S'} {b : Interpretation T T'} {i : Interpretation S T} {j : Interpretation S' T'}
    {α : S ≅ S'} {β : T ≅ T'}
    {ha : Theory.ofInterpretation a = α.hom} {hb : Theory.ofInterpretation b = β.hom}
    {H : SheafPolynomialChange i A B} {L : SheafPolynomialChange j A' B'}
    {q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j}

/-- The established actual raw-square constructor retains its entire independently supplied source endpoint. -/
private theorem freeChart_ofRawSquare_source
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    (square : SheafPolynomialRawComparisonSquare α β ha hb H L q c) :
    (SheafPolynomialChangeComparison.ofRawSquare (α := α) (β := β) (ha := ha) (hb := hb)
      (H := H) (K := L) (q := q) c square).val.1 = c.1 := rfl

/-- The same constructor independently retains the whole supplied target endpoint. -/
private theorem freeChart_ofRawSquare_target
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    (square : SheafPolynomialRawComparisonSquare α β ha hb H L q c) :
    (SheafPolynomialChangeComparison.ofRawSquare (α := α) (β := β) (ha := ha) (hb := hb)
      (H := H) (K := L) (q := q) c square).val.2 = c.2 := rfl

end RawComparisonProjections

/-- The right identity law is fixed at the native scheme-module category before use at concrete reconstructed endpoints. -/
private theorem freeChart_module_comp_id {Y : Scheme.{u}} {E F : Y.Modules} (f : E ⟶ F) :
    f ≫ 𝟙 F = f := Category.comp_id f

section ReconstructedComparisons
variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀} {E₁ : I₁ → ActualPolynomialEquation sig₁}
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
    {D : MovingFixedData R i m n K ρ}
    (E : sig₀.SortType → (Spec (.of R)).Modules) (F : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    {p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- Every original full-GL native comparison constructs an actual lawful sheaf-change comparison, including its original theory equation and both native compositors on every test. -/
def specFreeChartComparisonOfNative (c : NaturalLinearComparison p q) :
    SheafPolynomialChangeComparison
      (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁)) rfl rfl
      ((specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ p.source p.target p.sourceBound p.targetBound E F source target i).symm p.change.val)
      ((specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ q.source q.target q.sourceBound q.targetBound E F source target i).symm q.change.val)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) := by
  let H := (specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ p.source p.target p.sourceBound p.targetBound E F source target i).symm p.change.val
  let L := (specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ q.source q.target q.sourceBound q.targetBound E F source target i).symm q.change.val
  let a := (specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source).symm c.sourceIso
  let b := (specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target).symm c.targetIso
  refine SheafPolynomialChangeComparison.ofRawSquare
    (α := Iso.refl (equationTheory E₀)) (β := Iso.refl (equationTheory E₁))
    (ha := rfl) (hb := rfl) (H := H) (K := L)
    (q := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) (a, b) ?_
  intro s
  change H.onSort s ≫ (b.onSort (i.onSort s)).hom =
    ((a.onSort s).hom ≫ L.onSort s) ≫ 𝟙 (F (i.onSort s))
  apply Eq.trans ?_ (freeChart_module_comp_id
    (Y := Spec (.of R)) (E := E s) (F := F (i.onSort s)) ((a.onSort s).hom ≫ L.onSort s)).symm
  have hp := specFreeChartReconstructedChangeEquiv_symm_onSort E₀ E₁ m n d₀ d₁
    p.source p.target p.sourceBound p.targetBound E F source target i p.change.val
  have hq := specFreeChartReconstructedChangeEquiv_symm_onSort E₀ E₁ m n d₀ d₁
    q.source q.target q.sourceBound q.targetBound E F source target i q.change.val
  have ha := specFreeChartReconstructedIsoEquiv_symm_onSort E₀ m d₀ d₀
    p.source q.source p.sourceBound q.sourceBound E E source source c.sourceIso
  have hb := specFreeChartReconstructedIsoEquiv_symm_onSort E₁ n d₁ d₁
    p.target q.target p.targetBound q.targetBound F F target target c.targetIso
  change H.onSort = _ at hp
  change L.onSort = _ at hq
  change a.onSort = _ at ha
  change b.onSort = _ at hb
  rw [hp, hq, ha, hb]
  exact specFreeChart_basisComparison_rawSquare E F source target c s

/-- The actual full comparison retains exactly the complete reconstructed source endpoint isomorphism. -/
theorem specFreeChartComparisonOfNative_source (c : NaturalLinearComparison p q) :
    (specFreeChartComparisonOfNative E F source target c).val.1 =
      (specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source).symm c.sourceIso := by
  unfold specFreeChartComparisonOfNative
  exact freeChart_ofRawSquare_source _ _

/-- Reading a generic reconstructed comparison at a source sort gives its
raw basis-family reconstruction in the literal common-carrier module category,
before any concrete moving point or bound witness is inserted. -/
theorem specFreeChartComparisonOfNative_source_hom (c : NaturalLinearComparison p q)
    (s : sig₀.SortType) :
    @Eq (E s ⟶ E s)
      ((specFreeChartComparisonOfNative E F source target c).val.1.onSort s).hom
      (((specFreeChartCarrierIsoBasisEquiv m E E source source).symm
        c.sourceIso.toNaturalLinearStateIso.toBasisFamily) s).hom :=
  (congrArg (fun a => (a.onSort s).hom)
    (specFreeChartComparisonOfNative_source E F source target c)).trans
      (congrArg (fun a : ∀ t, E t ≅ E t => (a s).hom)
        (specFreeChartReconstructedIsoEquiv_symm_onSort E₀ m d₀ d₀
          p.source q.source p.sourceBound q.sourceBound E E source source c.sourceIso))

/-- Independently, the actual comparison retains the complete reconstructed target endpoint isomorphism. -/
theorem specFreeChartComparisonOfNative_target (c : NaturalLinearComparison p q) :
    (specFreeChartComparisonOfNative E F source target c).val.2 =
      (specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target).symm c.targetIso := by
  unfold specFreeChartComparisonOfNative
  exact freeChart_ofRawSquare_target _ _

/-- Reading a generic reconstructed comparison at a target sort gives its
raw basis-family reconstruction in the literal common-carrier module category,
before any concrete moving point or bound witness is inserted. -/
theorem specFreeChartComparisonOfNative_target_hom (c : NaturalLinearComparison p q)
    (t : sig₁.SortType) :
    @Eq (F t ⟶ F t)
      ((specFreeChartComparisonOfNative E F source target c).val.2.onSort t).hom
      (((specFreeChartCarrierIsoBasisEquiv n F F target target).symm
        c.targetIso.toNaturalLinearStateIso.toBasisFamily) t).hom :=
  (congrArg (fun b => (b.onSort t).hom)
    (specFreeChartComparisonOfNative_target E F source target c)).trans
      (congrArg (fun b : ∀ s, F s ≅ F s => (b t).hom)
        (specFreeChartReconstructedIsoEquiv_symm_onSort E₁ n d₁ d₁
          p.target q.target p.targetBound q.targetBound F F target target c.targetIso))

/-- Reading both native endpoint isomorphisms from the actual lawful comparison recovers the entire independently supplied original pair. -/
theorem specFreeChartComparisonOfNative_endpoints (c : NaturalLinearComparison p q) :
    specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source
        (specFreeChartComparisonOfNative E F source target c).val.1 = c.sourceIso ∧
      specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target
        (specFreeChartComparisonOfNative E F source target c).val.2 = c.targetIso := by
  constructor
  · exact (congrArg
      (specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source)
      (specFreeChartComparisonOfNative_source E F source target c)).trans
        ((specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source).apply_symm_apply c.sourceIso)
  · exact (congrArg
      (specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target)
      (specFreeChartComparisonOfNative_target E F source target c)).trans
        ((specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target).apply_symm_apply c.targetIso)

/-- The actual reconstructed lawful comparison fixes every original shared source carrier by its literal identity map. -/
theorem specFreeChartComparisonOfNative_source_fixed (c : NaturalLinearComparison p q) (s : K.SortType) :
    ((specFreeChartComparisonOfNative E F source target c).val.1.onSort (D.sourceNames.val.onSort s)).hom =
      𝟙 (E (D.sourceNames.val.onSort s)) := by
  have same := specFreeChartReconstructedIsoEquiv_symm_onSort E₀ m d₀ d₀
    p.source q.source p.sourceBound q.sourceBound E E source source c.sourceIso
  exact (congrArg (fun a => (a.onSort (D.sourceNames.val.onSort s)).hom)
    (specFreeChartComparisonOfNative_source E F source target c)).trans
      ((congrArg (fun a => (a (D.sourceNames.val.onSort s)).hom) same).trans
        (specFreeChart_basisComparison_source_fixed (E := E) (source := source) c s))

/-- The independently reconstructed target endpoint fixes the same original shared data by its actual carrier identities. -/
theorem specFreeChartComparisonOfNative_target_fixed (c : NaturalLinearComparison p q) (s : K.SortType) :
    ((specFreeChartComparisonOfNative E F source target c).val.2.onSort (D.targetNames.val.onSort s)).hom =
      𝟙 (F (D.targetNames.val.onSort s)) := by
  have same := specFreeChartReconstructedIsoEquiv_symm_onSort E₁ n d₁ d₁
    p.target q.target p.targetBound q.targetBound F F target target c.targetIso
  exact (congrArg (fun a => (a.onSort (D.targetNames.val.onSort s)).hom)
    (specFreeChartComparisonOfNative_target E F source target c)).trans
      ((congrArg (fun a => (a (D.targetNames.val.onSort s)).hom) same).trans
        (specFreeChart_basisComparison_target_fixed (F := F) (target := target) c s))


/-- In the existing chosen fixed-theory GL ambient, actual lawful sheaf comparisons fixing the original shared carriers correspond to all original native comparisons in both whole directions. -/
def specFreeChartComparisonEquiv :
    (let H := (specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ p.source p.target p.sourceBound p.targetBound E F source target i).symm p.change.val
     let L := (specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ q.source q.target q.sourceBound q.targetBound E F source target i).symm q.change.val
     {c : SheafPolynomialChangeComparison
       (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
       (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁)) rfl rfl H L
       (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
       (∀ s : K.SortType, (c.val.1.onSort (D.sourceNames.val.onSort s)).hom = 𝟙 (E (D.sourceNames.val.onSort s))) ∧
       (∀ s : K.SortType, (c.val.2.onSort (D.targetNames.val.onSort s)).hom = 𝟙 (F (D.targetNames.val.onSort s)))}) ≃
      NaturalLinearComparison p q where
  toFun C := {
    sourceIso := specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source C.val.val.1
    targetIso := specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target C.val.val.2
    source_fixed U _ _ s x := freeChart_reconstructedIso_fixes_component E₀ m d₀ d₀
      p.source q.source p.sourceBound q.sourceBound E source C.val.val.1
      (D.sourceNames.val.onSort s) (C.property.1 s) U x
    target_fixed U _ _ s x := freeChart_reconstructedIso_fixes_component E₁ n d₁ d₁
      p.target q.target p.targetBound q.targetBound F target C.val.val.2
      (D.targetNames.val.onSort s) (C.property.2 s) U x
    comm U _ _ s x := by
      let H := (specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ p.source p.target p.sourceBound p.targetBound E F source target i).symm p.change.val
      let L := (specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ q.source q.target q.sourceBound q.targetBound E F source target i).symm q.change.val
      have raw := C.val.rawSquare
      have square : ∀ t, H.onSort t ≫ (C.val.val.2.onSort (i.onSort t)).hom =
          (C.val.val.1.onSort t).hom ≫ L.onSort t := by
        intro t
        have h := raw t
        change H.onSort t ≫ (C.val.val.2.onSort (i.onSort t)).hom =
          ((C.val.val.1.onSort t).hom ≫ L.onSort t) ≫ 𝟙 (F (i.onSort t)) at h
        exact h.trans (Category.comp_id _)
      have point := (specFreeChartCarrierSquare_iff m n E F source target i.onSort H.onSort L.onSort
        (fun t => (C.val.val.1.onSort t).hom) (fun t => (C.val.val.2.onSort t).hom)).1 square U s x
      have hp := specFreeChartReconstructedChangeEquiv_carriers E₀ E₁ m n d₀ d₁
        p.source p.target p.sourceBound p.targetBound E F source target i H
      have hq := specFreeChartReconstructedChangeEquiv_carriers E₀ E₁ m n d₀ d₁
        q.source q.target q.sourceBound q.targetBound E F source target i L
      have hH : specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort H.onSort = p.change.val.val :=
        hp.symm.trans (congrArg Subtype.val
          ((specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ p.source p.target p.sourceBound p.targetBound E F source target i).apply_symm_apply p.change.val))
      have hL : specFreeChartCarrierNaturalsEquiv m n E F source target i.onSort L.onSort = q.change.val.val :=
        hq.symm.trans (congrArg Subtype.val
          ((specFreeChartReconstructedChangeEquiv E₀ E₁ m n d₀ d₁ q.source q.target q.sourceBound q.targetBound E F source target i).apply_symm_apply q.change.val))
      have hs := specFreeChartReconstructedIsoEquiv_hom_carriers E₀ m d₀ d₀
        p.source q.source p.sourceBound q.sourceBound E E source source C.val.val.1
      have ht := specFreeChartReconstructedIsoEquiv_hom_carriers E₁ n d₁ d₁
        p.target q.target p.targetBound q.targetBound F F target target C.val.val.2
      rw [hH, hL, ← hs, ← ht] at point
      exact point }
  invFun c := ⟨specFreeChartComparisonOfNative E F source target c,
    specFreeChartComparisonOfNative_source_fixed E F source target c,
    specFreeChartComparisonOfNative_target_fixed E F source target c⟩
  left_inv C := by
    dsimp only
    apply Subtype.ext
    apply SheafPolynomialChangeComparison.ext
    apply Prod.ext
    · exact (specFreeChartComparisonOfNative_source E F source target _).trans
        ((specFreeChartReconstructedIsoEquiv E₀ m d₀ d₀ p.source q.source p.sourceBound q.sourceBound E E source source).symm_apply_apply C.val.val.1)
    · exact (specFreeChartComparisonOfNative_target E F source target _).trans
        ((specFreeChartReconstructedIsoEquiv E₁ n d₁ d₁ p.target q.target p.targetBound q.targetBound F F target target).symm_apply_apply C.val.val.2)
  right_inv c := by
    apply NaturalLinearComparison.ext
    · exact (specFreeChartComparisonOfNative_endpoints E F source target c).1
    · exact (specFreeChartComparisonOfNative_endpoints E F source target c).2

/-- The whole original fixed lawful sheaf comparison is recovered, including its all-test native q/κ square. -/
theorem specFreeChartComparisonEquiv_left_inv :
    Function.LeftInverse (specFreeChartComparisonEquiv (p := p) (q := q) E F source target).symm
      (specFreeChartComparisonEquiv (p := p) (q := q) E F source target) :=
  (specFreeChartComparisonEquiv (p := p) (q := q) E F source target).left_inv

/-- Every independently supplied original native comparison is recovered as a whole, with both primitive-preserving endpoint inverses and the shared identities. -/
theorem specFreeChartComparisonEquiv_right_inv (c : NaturalLinearComparison p q) :
    specFreeChartComparisonEquiv E F source target
      ((specFreeChartComparisonEquiv E F source target).symm c) = c :=
  (specFreeChartComparisonEquiv E F source target).apply_symm_apply c

/-- The inverse full comparison equivalence retains exactly its original whole
native-generated comparison before concrete moving points are substituted. -/
theorem specFreeChartComparisonEquiv_symm_val (c : NaturalLinearComparison p q) :
    ((specFreeChartComparisonEquiv (p := p) (q := q) E F source target).symm c).val =
      specFreeChartComparisonOfNative (p := p) (q := q) E F source target c :=
  rfl

end ReconstructedComparisons

end SHIGURE.PolynomialRealizations
