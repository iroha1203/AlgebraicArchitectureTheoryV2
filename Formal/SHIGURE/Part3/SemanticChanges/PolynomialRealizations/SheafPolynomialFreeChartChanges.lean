import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearStateFamilies
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTestNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearMatrixChanges

/-! # Whole rectangular sheaf maps in actual free frames

The original sheaf morphism is classified before imposing primitive preservation.
Both frame ranks are independent, including zero ranks and the zero ring.
The all-algebra point readout uses the original framed point equivalences.
A shared identity is read as the actual frame transition; no equality of
rank labels is inferred from an isomorphism of the original sheaves.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped Matrix

variable {X : Scheme.{u}}

/-- Actual independent free frames classify every original sheaf map by its
rectangular matrix, using the existing native free-sheaf classification. -/
def freeChartLinearMapMatrixEquiv {E F : X.Modules} {m n : ℕ}
    (source : RealizationFamilies.Marked.freeModuleSheaf X m ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ F) :
    (E ⟶ F) ≃ Matrix (Fin n) (Fin m) Γ(X, ⊤) :=
  ((target.symm.homToEquiv (Z := E)).trans
    (source.symm.homFromEquiv
      (Z := RealizationFamilies.Marked.freeModuleSheaf X n))).trans
        (freeSheafLinearMapMatrixEquiv X m n)

/-- Extraction conjugates the whole original map by the actual source and target frames. -/
theorem freeChartLinearMapMatrixEquiv_apply {E F : X.Modules} {m n : ℕ}
    (source : RealizationFamilies.Marked.freeModuleSheaf X m ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ F) (H : E ⟶ F) :
    freeChartLinearMapMatrixEquiv source target H =
      freeSheafLinearMapMatrixEquiv X m n (source.hom ≫ H ≫ target.inv) := rfl

/-- Reconstruction returns an actual sheaf morphism between the original independently framed carriers. -/
theorem freeChartLinearMapMatrixEquiv_symm_apply {E F : X.Modules} {m n : ℕ}
    (source : RealizationFamilies.Marked.freeModuleSheaf X m ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ F)
    (M : Matrix (Fin n) (Fin m) Γ(X, ⊤)) :
    (freeChartLinearMapMatrixEquiv source target).symm M =
      (source.inv ≫ (freeSheafLinearMapMatrixEquiv X m n).symm M) ≫ target.hom := rfl

/-- Extraction and reconstruction recover every entire original sheaf map. -/
theorem freeChartLinearMapMatrixEquiv_left_inv {E F : X.Modules} {m n : ℕ}
    (source : RealizationFamilies.Marked.freeModuleSheaf X m ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ F) (H : E ⟶ F) :
    (freeChartLinearMapMatrixEquiv source target).symm
      (freeChartLinearMapMatrixEquiv source target H) = H :=
  (freeChartLinearMapMatrixEquiv source target).symm_apply_apply H

/-- Every independently supplied rectangular matrix is recovered in the original frames. -/
theorem freeChartLinearMapMatrixEquiv_right_inv {E F : X.Modules} {m n : ℕ}
    (source : RealizationFamilies.Marked.freeModuleSheaf X m ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ F)
    (M : Matrix (Fin n) (Fin m) Γ(X, ⊤)) :
    freeChartLinearMapMatrixEquiv source target
      ((freeChartLinearMapMatrixEquiv source target).symm M) = M :=
  (freeChartLinearMapMatrixEquiv source target).apply_symm_apply M

/-- The original shared sheaf identity is exactly its actual frame transition,
with independent source and target rank labels. -/
theorem freeChartLinearMapMatrixEquiv_identity_iff {E : X.Modules} {m n : ℕ}
    (source : RealizationFamilies.Marked.freeModuleSheaf X m ≅ E)
    (target : RealizationFamilies.Marked.freeModuleSheaf X n ≅ E) (H : E ⟶ E) :
    freeChartLinearMapMatrixEquiv source target H =
      freeSheafLinearMapMatrixEquiv X m n (source.hom ≫ target.inv) ↔ H = 𝟙 E := by
  have identity : freeChartLinearMapMatrixEquiv source target (𝟙 E) =
      freeSheafLinearMapMatrixEquiv X m n (source.hom ≫ target.inv) := by
    rw [freeChartLinearMapMatrixEquiv_apply, Category.id_comp]
  rw [← identity]
  exact (freeChartLinearMapMatrixEquiv source target).injective.eq_iff

section CarrierFamilies
variable {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → X.Modules) (F : tau.SortType → X.Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ F t)

/-- The rectangular matrix in the native framed bases is precisely the
classification of the whole original sheaf map, at each original finite index. -/
theorem freeChartCarrierBasis_map_matrix (s : sig.SortType) (t : tau.SortType)
    (H : E s ⟶ F t) : by
    classical
    exact LinearMap.toMatrix (freeChartCarrierBasis m E source s)
        (freeChartCarrierBasis n F target t) ((H.val.app (op ⊤)).hom) =
      fun i j => freeChartLinearMapMatrixEquiv (source s) (target t) H i.down j.down := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (freeChartCarrierBasis n F target t).equivFun
    (H.val.app (op ⊤) (freeChartCarrierBasis m E source s j)) i = _
  rw [freeChartCarrierBasis_readout,
    freeChartLinearMapMatrixEquiv_apply, freeSheafLinearMapMatrix_globalBasis]
  simp only [freeChartCarrierBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    freePolynomialCarrierBasis, Pi.basisFun_apply]
  rfl

variable [IsAffine X]

/-- Every scalar algebra and every original carrier point read the same
rectangular matrix action through the native free-chart point equivalences. -/
theorem freeChartLinearMapMatrix_point (s : sig.SortType) (t : tau.SortType)
    (H : E s ⟶ F t) (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S]
    (x : ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) :
    freeChartCarrierPointEquiv n F target S t
        (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).map H) =
      (freeChartLinearMapMatrixEquiv (source s) (target t) H).map (algebraMap Γ(X, ⊤) S) *ᵥ
        freeChartCarrierPointEquiv m E source S s x := by
  classical
  have normalizedNativeEntry (i : ULift.{u} (Fin (n t))) (j : ULift.{u} (Fin (m s))) :
      (freeChartCarrierBasis n F target t).repr
        (H.val.app (op ⊤) (freeChartCarrierBasis m E source s j)) i =
          freeChartLinearMapMatrixEquiv (source s) (target t) H i.down j.down := by
    have nativeEntry := congrFun
      (congrFun (freeChartCarrierBasis_map_matrix m n E F source target s t H) i) j
    rw [LinearMap.toMatrix_apply] at nativeEntry
    exact nativeEntry
  letI : DecidableEq (ULift.{u} (Fin (m s))) := Classical.decEq _
  letI : DecidableEq (ULift.{u} (Fin (n t))) := Classical.decEq _
  have matrixEq :
      LinearMap.toMatrix (freeChartCarrierBasis m E source s)
        (freeChartCarrierBasis n F target t) ((H.val.app (op ⊤)).hom) =
          (fun (i : ULift.{u} (Fin (n t))) (j : ULift.{u} (Fin (m s))) =>
            freeChartLinearMapMatrixEquiv (source s) (target t) H i.down j.down) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact normalizedNativeEntry i j
  have h := affinePolynomialModuleMap_point H
    (freeChartCarrier_rank m E source s).1.quasiCoherent
    (freeChartCarrier_rank n F target t).1.quasiCoherent
    ⟨⊤, isAffineOpen_top X⟩ (freeChartCarrierBasis m E source s)
    (freeChartCarrierBasis n F target t) S x
  change _ =
    (LinearMap.toMatrix (freeChartCarrierBasis m E source s)
      (freeChartCarrierBasis n F target t) ((H.val.app (op ⊤)).hom)).map
        (algebraMap Γ(X, ⊤) S) *ᵥ _ at h
  rw [matrixEq] at h
  funext i
  have point := congrFun h (⟨i⟩ : ULift.{u} (Fin (n t)))
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at point ⊢
  exact point.trans (Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl))

end CarrierFamilies

section WholeFamilies
variable {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → X.Modules) (F : tau.SortType → X.Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType)

/-- Every entire original carrier family corresponds to every rectangular matrix family in the actual independent frames. -/
def freeChartCarrierMatricesEquiv :
    (∀ s, E s ⟶ F (sortMap s)) ≃ StateMatrices Γ(X, ⊤) sortMap m n :=
  Equiv.piCongrRight (fun s => freeChartLinearMapMatrixEquiv (source s) (target (sortMap s)))

/-- The all-sort matrix extraction is the existing whole sheaf-map extraction at each original sort. -/
theorem freeChartCarrierMatricesEquiv_apply (H : ∀ s, E s ⟶ F (sortMap s)) (s : sig.SortType) :
    freeChartCarrierMatricesEquiv m n E F source target sortMap H s =
      freeChartLinearMapMatrixEquiv (source s) (target (sortMap s)) (H s) := rfl

/-- All natural linear state families arise uniquely from the original sheaf maps, through the existing matrix equivalence. -/
def freeChartCarrierNaturalsEquiv :
    (∀ s, E s ⟶ F (sortMap s)) ≃ NaturalLinearStateFamily Γ(X, ⊤) sortMap m n :=
  (freeChartCarrierMatricesEquiv m n E F source target sortMap).trans stateMatrixEquiv

/-- Reading a classified family uses the original matrix evaluator on all algebras. -/
theorem freeChartCarrierNaturalsEquiv_apply (H : ∀ s, E s ⟶ F (sortMap s)) :
    freeChartCarrierNaturalsEquiv m n E F source target sortMap H =
      (freeChartCarrierMatricesEquiv m n E F source target sortMap H).toNatural := rfl

/-- Reconstruction recovers the whole original sheaf-map family at every sort. -/
theorem freeChartCarrierNaturalsEquiv_left_inv (H : ∀ s, E s ⟶ F (sortMap s)) :
    (freeChartCarrierNaturalsEquiv m n E F source target sortMap).symm
      (freeChartCarrierNaturalsEquiv m n E F source target sortMap H) = H :=
  (freeChartCarrierNaturalsEquiv m n E F source target sortMap).symm_apply_apply H

/-- Extraction recovers each independently supplied natural family on all coefficient algebras. -/
theorem freeChartCarrierNaturalsEquiv_right_inv
    (H : NaturalLinearStateFamily Γ(X, ⊤) sortMap m n) :
    freeChartCarrierNaturalsEquiv m n E F source target sortMap
      ((freeChartCarrierNaturalsEquiv m n E F source target sortMap).symm H) = H :=
  (freeChartCarrierNaturalsEquiv m n E F source target sortMap).apply_symm_apply H

/-- The family equivalence reads every original pulled-back carrier map on every chart algebra. -/
theorem freeChartCarrierNaturalsEquiv_point [IsAffine X]
    (H : ∀ s, E s ⟶ F (sortMap s))
    (S : Type u) [CommRing S] [Algebra Γ(X, ⊤) S] (s : sig.SortType)
    (x : ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)) :
    (freeChartCarrierNaturalsEquiv m n E F source target sortMap H).app S s
        (freeChartCarrierPointEquiv m E source S s x) =
      freeChartCarrierPointEquiv n F target S (sortMap s)
        (x ≫ (Scheme.Modules.pullback
          (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ S)).map (H s)) := by
  rw [freeChartLinearMapMatrix_point m n E F source target s (sortMap s) (H s)]
  funext j
  change (∑ k : ULift.{u} (Fin (m s)),
      algebraMap Γ(X, ⊤) S
          (freeChartLinearMapMatrixEquiv (source s) (target (sortMap s)) (H s) j k.down) *
        freeChartCarrierPointEquiv m E source S s x k.down) = _
  exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)

end WholeFamilies

section AllTestReflection
open SHIGURE.SemanticChanges
variable [IsAffine X] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}

omit [IsAffine X] in
/-- Every raw sheaf map commutes with the original module-point test restriction. -/
private theorem freeChart_point_map {E F : X.Modules} (H : E ⟶ F)
    {Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y) (x : ModulePoint E g) :
    modulePointPullback g h F (x ≫ (Scheme.Modules.pullback g).map H) =
      modulePointPullback g h E x ≫ (Scheme.Modules.pullback (h ≫ g)).map H :=
  (SheafNaturalMap.ofModuleHom H).naturality g h x

omit [IsAffine X] in
/-- Mapping each original argument by the raw sheaf family commutes with every actual test restriction, including merged sort maps. -/
private theorem freeChart_translatedAssignment (i : Interpretation S T)
    (H : SheafPolynomialCarrierMaps i A B) {Γ : List S.signature.SortType}
    {Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y)
    (xs : Assignment (fun s => ModulePoint (A.str.carrier s) g) Γ) :
    ((xs.map (H.eval Y g)).mapSorts i.onSort).map
        (fun s => modulePointPullback g h (B.str.carrier s)) =
      ((xs.map (fun s => modulePointPullback g h (A.str.carrier s))).map
        (H.eval Z (h ≫ g))).mapSorts i.onSort := by
  apply Assignment.ext_mapSorts i.onSort
  intro s v
  simp only [Assignment.map_apply, Assignment.mapSorts_apply]
  exact (SheafNaturalMap.ofModuleHom (H s)).naturality g h (xs v)

/-- Equality of the actual source and translated target term values on all chart algebras reflects to every original test scheme. -/
theorem SheafPolynomialCarrierMaps.term_equation_of_chartAlgebras
    (i : Interpretation S T) (H : SheafPolynomialCarrierMaps i A B)
    {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (a : Term S.signature Γ s) (b : Term T.signature (Γ.map i.onSort) (i.onSort s))
    (chartEq : ∀ (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R] (xs),
      a.totalValue (A.str.toStructure (Spec (.of R))
          (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)) xs ≫
          (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (H s) =
        b.totalValue (B.str.toStructure (Spec (.of R))
          (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))
          ((xs.map (H.eval _ (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))).mapSorts i.onSort)) :
    ∀ (Y : Scheme.{u}) (g : Y ⟶ X) (xs),
      a.totalValue (A.str.toStructure Y g) xs ≫ (Scheme.Modules.pullback g).map (H s) =
        b.totalValue (B.str.toStructure Y g) ((xs.map (H.eval Y g)).mapSorts i.onSort) := by
  intro Y g xs
  apply modulePoint_eq_of_affine_pullbacks g (B.str.carrier (i.onSort s))
  intro V
  rw [freeChart_point_map,
    A.str.term_totalValue_test_naturality, B.str.term_totalValue_test_naturality]
  let inside : V.1 ≤ g ⁻¹ᵁ (⊤ : X.Opens) := by simp
  letI : Algebra Γ(X, ⊤) (Y.presheaf.obj (op V.1)) :=
    (g.appLE ⊤ V.1 inside).hom.toAlgebra
  have test : sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩
      (Y.presheaf.obj (op V.1)) = V.property.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top X) V.property inside
  have h := chartEq (Y.presheaf.obj (op V.1))
  rw [test] at h
  rw [h]
  exact congrArg (b.totalValue _)
    (freeChart_translatedAssignment i H g V.property.fromSpec xs).symm

/-- The original total value graph is equivalent to equality with its actual total value. -/
private theorem freeChart_evaluates_iff_totalValue {sig : Signature.{u}} [IsEmpty sig.Partial]
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (M : Structure sig) (xs : Assignment M.carrier Γ) (y : M.carrier s) :
    t.Evaluates M xs y ↔ t.totalValue M xs = y := by
  constructor
  · intro h
    exact Term.evaluates_unique M t xs (Term.evaluates_totalValue M t xs) h
  · intro h
    exact h ▸ Term.evaluates_totalValue M t xs

/-- Every chart-algebra translated graph generates its original primitive graph on every test scheme, for the fixed arbitrary interpretation. -/
theorem SheafPolynomialPreserves.of_chartAlgebras (i : Interpretation S T)
    (H : SheafPolynomialCarrierMaps i A B)
    (chartPreserves : ∀ (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R],
      PrimitivePreserves i
        (A.toModel (Spec (.of R)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))
        (B.toModel (Spec (.of R)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))
        (H.eval _ (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))) :
    SheafPolynomialPreserves i A B H := by
  intro Y g
  refine {
    total := ?_
    relation := fun r => isEmptyElim r
    partialDomain := fun p => isEmptyElim p
    partialValue := fun p => isEmptyElim p
    quantity := ?_ }
  · intro op xs
    apply (freeChart_evaluates_iff_totalValue (i.translation.operation (.total op)) _ _ _).2
    symm
    apply SheafPolynomialCarrierMaps.term_equation_of_chartAlgebras i H
      (Term.app (.total op) (fun v => .var v)) (i.translation.operation (.total op)) ?_ Y g xs
    intro R _ _ ys
    exact ((freeChart_evaluates_iff_totalValue (i.translation.operation (.total op)) _ _ _).1
      ((chartPreserves R).total op ys)).symm
  · intro q xs
    apply (freeChart_evaluates_iff_totalValue (i.translation.operation (.quantity q)) _ _ _).2
    symm
    apply SheafPolynomialCarrierMaps.term_equation_of_chartAlgebras i H
      (Term.app (.quantity q) (fun v => .var v)) (i.translation.operation (.quantity q)) ?_ Y g xs
    intro R _ _ ys
    exact ((freeChart_evaluates_iff_totalValue (i.translation.operation (.quantity q)) _ _ _).1
      ((chartPreserves R).quantity q ys)).symm

end AllTestReflection


/-- The established actual test-structure isomorphism transports the complete original model into its independent chart model. -/
def SheafPolynomialModel.freeChartTestModelIso [IsAffine X] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s)
    (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R] :
    A.toModel (Spec (.of R)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R) ≅
      (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := rank) d A frame).evaluate R :=
  ObjectProperty.isoMk _ (A.str.freeChartTestStructureIso rank d A.bounded frame R)

section PreservingFamilies
open SHIGURE.SemanticChanges
variable [IsAffine X] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X S m d.toSheaf) (B : SheafPolynomialModel X T n e.toSheaf)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ B.str.carrier t)
    (i : Interpretation S T)

omit [IsAffine X] [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] in
/-- Original primitive graphs are invariant under an actual commuting square of independently supplied endpoint model isomorphisms. -/
private theorem freeChart_preserves_iff_of_isos
    {A₀ A₁ : Model S} {B₀ B₁ : Model T}
    (a : A₀ ≅ A₁) (b : B₀ ≅ B₁)
    (H : CarrierMaps i A₀ B₀) (K : CarrierMaps i A₁ B₁)
    (square : ∀ s x, b.hom.hom.onSort (i.onSort s) (H s x) =
      K s (a.hom.hom.onSort s x)) :
    PrimitivePreserves i A₀ B₀ H ↔ PrimitivePreserves i A₁ B₁ K := by
  constructor
  · intro preserves
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom K).2
    refine ⟨a.inv ≫ preserves.toModelHom ≫ i.pullback.map b.hom, ?_⟩
    intro s x
    change b.hom.hom.onSort (i.onSort s) (H s (a.inv.hom.onSort s x)) = K s x
    rw [square]
    have point := congrArg (fun f : A₁ ⟶ A₁ => f.hom.onSort s x) a.inv_hom_id
    exact congrArg (K s) (by simpa only [Model.comp_apply, Model.id_apply] using point)
  · intro preserves
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom H).2
    refine ⟨a.hom ≫ preserves.toModelHom ≫ i.pullback.map b.inv, ?_⟩
    intro s x
    change b.inv.hom.onSort (i.onSort s) (K s (a.hom.hom.onSort s x)) = H s x
    rw [← square]
    have point := congrArg (fun f : B₀ ⟶ B₀ => f.hom.onSort (i.onSort s) (H s x)) b.hom_inv_id
    simpa only [Model.comp_apply, Model.id_apply] using point

/-- At every coefficient algebra the raw sheaf family and independent natural family satisfy precisely the same original primitive equations. -/
theorem freeChart_preserves_iff_at_algebra
    (H : SheafPolynomialCarrierMaps i A B)
    (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R] :
    PrimitivePreserves i
        (A.toModel (Spec (.of R)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))
        (B.toModel (Spec (.of R)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R))
        (H.eval _ (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)) ↔
      PrimitivePreserves i ((SheafPolynomialModel.toChartNaturalModel (X := X) (T := S) (rank := m) d A source).evaluate R)
        ((SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := n) e B target).evaluate R)
        ((freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort H).app R) := by
  apply freeChart_preserves_iff_of_isos i
    (SheafPolynomialModel.freeChartTestModelIso (X := X) (T := S) (rank := m) d A source R)
    (SheafPolynomialModel.freeChartTestModelIso (X := X) (T := T) (rank := n) e B target R)
  intro s x
  exact (freeChartCarrierNaturalsEquiv_point m n A.str.carrier B.str.carrier
    source target i.onSort H R s x).symm

/-- All original tests and all coefficient algebras impose the same preservation predicate on every raw sheaf family. -/
theorem freeChart_preserves_iff (H : SheafPolynomialCarrierMaps i A B) :
    SheafPolynomialPreserves i A B H ↔
      LinearPreservesAll i (SheafPolynomialModel.toChartNaturalModel (X := X) (T := S) (rank := m) d A source) (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := n) e B target)
        (freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort H) := by
  constructor
  · intro preserves R _ _
    exact (freeChart_preserves_iff_at_algebra d e A B source target i H R).1 (preserves _ _)
  · intro preserves
    apply SheafPolynomialPreserves.of_chartAlgebras i H
    intro R _ _
    exact (freeChart_preserves_iff_at_algebra d e A B source target i H R).2 (preserves R)

/-- Every original preserving sheaf change and every independent preserving natural linear change correspond, with both entire raw families retained. -/
def freeChartChangeEquiv : SheafPolynomialChange i A B ≃
    NaturalLinearPrimitiveChange i (SheafPolynomialModel.toChartNaturalModel (X := X) (T := S) (rank := m) d A source) (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := n) e B target) where
  toFun H := ⟨freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort H.onSort,
    (freeChart_preserves_iff d e A B source target i H.onSort).1 H.preserves⟩
  invFun H := {
    onSort := (freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort).symm H.val
    preserves := (freeChart_preserves_iff d e A B source target i _).2 (by
      rw [(freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort).apply_symm_apply]
      exact H.property) }
  left_inv H := by
    rcases H with ⟨maps, preserves⟩
    dsimp only
    congr 1
    exact (freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier
      source target i.onSort).symm_apply_apply maps
  right_inv H := Subtype.ext
    ((freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort).apply_symm_apply H.val)

/-- The all-H correspondence reads the actual original sheaf-map action on every algebra and every original point. -/
theorem freeChartChangeEquiv_toModelHom_apply
    (H : SheafPolynomialChange i A B) (R : Type u) [CommRing R] [Algebra Γ(X, ⊤) R]
    (s : S.signature.SortType)
    (x : ModulePoint (A.str.carrier s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)) :
    ((freeChartChangeEquiv d e A B source target i H).toModelHom R).hom.onSort s
        (freeChartCarrierPointEquiv m A.str.carrier source R s x) =
      freeChartCarrierPointEquiv n B.str.carrier target R (i.onSort s)
        (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ R)).map (H.onSort s)) :=
  freeChartCarrierNaturalsEquiv_point m n A.str.carrier B.str.carrier source target i.onSort H.onSort R s x

/-- The original all-test sheaf changes are all solutions of the existing rectangular coefficient equations, through the established natural-linear correspondence. -/
def freeChartChangeMatrixEquiv : SheafPolynomialChange i A B ≃
    LinearMatrixChange i (SheafPolynomialModel.toChartNaturalModel (X := X) (T := S) (rank := m) d A source) (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := n) e B target) :=
  (freeChartChangeEquiv d e A B source target i).trans
    (linearChangeMatrixEquiv i (SheafPolynomialModel.toChartNaturalModel (X := X) (T := S) (rank := m) d A source) (SheafPolynomialModel.toChartNaturalModel (X := X) (T := T) (rank := n) e B target)).symm

end PreservingFamilies


/-- Entrywise transport through a coefficient-ring isomorphism is a whole equivalence of all rectangular state-matrix families. -/
def StateMatrices.ringEquiv {R R' : Type u} [CommRing R] [CommRing R']
    {σ τ : Type u} (a : R ≃+* R') (sortMap : σ → τ) (m : σ → ℕ) (n : τ → ℕ) :
    StateMatrices R sortMap m n ≃ StateMatrices R' sortMap m n :=
  Equiv.piCongrRight (fun s => Equiv.piCongrRight
    (fun (_j : Fin (n (sortMap s))) => Equiv.piCongrRight
      (fun (_k : Fin (m s)) => a.toEquiv)))

/-- The entire rectangular-family equivalence acts by the existing entrywise coefficient transport. -/
theorem StateMatrices.ringEquiv_apply {R R' : Type u} [CommRing R] [CommRing R']
    {σ τ : Type u} (a : R ≃+* R') (sortMap : σ → τ) (m : σ → ℕ) (n : τ → ℕ)
    (M : StateMatrices R sortMap m n) :
    StateMatrices.ringEquiv a sortMap m n M = M.map a.toRingHom := rfl

/-- Scalar transport through a ring isomorphism reflects whole independent natural families. -/
theorem NaturalLinearStateFamily.semanticBaseChange_injective {R R' : Type u}
    [CommRing R] [CommRing R'] {σ τ : Type u} {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}
    (a : R ≃+* R') : Function.Injective
      (fun H : NaturalLinearStateFamily R sortMap m n => H.semanticBaseChange a.toRingHom) := by
  intro H K same
  apply NaturalLinearStateFamily.matrices_injective
  have matrices := congrArg NaturalLinearStateFamily.matrices same
  rw [NaturalLinearStateFamily.matrices_semanticBaseChange,
    NaturalLinearStateFamily.matrices_semanticBaseChange] at matrices
  funext s j k
  exact a.injective (congrFun (congrFun (congrFun matrices s) j) k)

section ScalarIsomorphism
open MvPolynomial
variable {R R' : Type u} [CommRing R] [CommRing R'] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}

/-- A coefficient-ring isomorphism transports every solution of the original rectangular residual equations in both whole directions. -/
def linearMatrixChangeRingEquiv (a : R ≃+* R') (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) :
    LinearMatrixChange i A B ≃
      LinearMatrixChange i (A.baseChange a.toRingHom) (B.baseChange a.toRingHom) := by
  refine (StateMatrices.ringEquiv a i.onSort m n).subtypeEquiv ?_
  intro M
  constructor
  · intro solved
    exact (LinearMatrixChange.baseChange (⟨M, solved⟩ : LinearMatrixChange i A B) a.toRingHom).property
  · intro solved
    constructor
    · intro f j k
      apply a.injective
      change a.toRingHom (coeff k (totalLinearResidual i A B M f j)) = a.toRingHom 0
      rw [← totalLinearResidual_coeff_baseChange i A B M a.toRingHom f j k]
      exact (solved.1 f j k).trans (map_zero a.toRingHom).symm
    · intro q j k
      apply a.injective
      change a.toRingHom (coeff k (quantityLinearResidual i A B M q j)) = a.toRingHom 0
      rw [← quantityLinearResidual_coeff_baseChange i A B M a.toRingHom q j k]
      exact (solved.2 q j k).trans (map_zero a.toRingHom).symm

/-- The entire forward solution transport is the existing coefficient base change, including all original entries. -/
theorem linearMatrixChangeRingEquiv_apply (a : R ≃+* R') (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) (H : LinearMatrixChange i A B) :
    linearMatrixChangeRingEquiv a i A B H = H.baseChange a.toRingHom := Subtype.ext rfl

/-- Whole preserving natural linear changes transport reversibly through a ring isomorphism using the established full matrix equivalence. -/
def naturalLinearChangeRingEquiv (a : R ≃+* R') (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) :
    NaturalLinearPrimitiveChange i A B ≃
      NaturalLinearPrimitiveChange i (A.baseChange a.toRingHom) (B.baseChange a.toRingHom) :=
  (linearChangeMatrixEquiv i A B).symm.trans
    ((linearMatrixChangeRingEquiv a i A B).trans
      (linearChangeMatrixEquiv i (A.baseChange a.toRingHom) (B.baseChange a.toRingHom)))

/-- Forward whole transport retains the original semantic family on every algebra over the target ring. -/
theorem naturalLinearChangeRingEquiv_apply (a : R ≃+* R') (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n) (H : NaturalLinearPrimitiveChange i A B) :
    naturalLinearChangeRingEquiv a i A B H = H.baseChange a.toRingHom := by
  change linearChangeMatrixEquiv i (A.baseChange a.toRingHom) (B.baseChange a.toRingHom)
    (linearMatrixChangeRingEquiv a i A B ((linearChangeMatrixEquiv i A B).symm H)) = _
  rw [linearMatrixChangeRingEquiv_apply, linearChangeMatrixEquiv_baseChange,
    (linearChangeMatrixEquiv i A B).apply_symm_apply]

/-- Through a ring isomorphism, all original primitive equations are reflected as well as preserved on the entire independent natural state family. -/
theorem linearPreservesAll_ringEquiv_iff (a : R ≃+* R') (i : Interpretation S T)
    (A : NaturalModel R S m) (B : NaturalModel R T n)
    (H : NaturalLinearStateFamily R i.onSort m n) :
    LinearPreservesAll i A B H ↔
      LinearPreservesAll i (A.baseChange a.toRingHom) (B.baseChange a.toRingHom)
        (H.semanticBaseChange a.toRingHom) := by
  constructor
  · exact fun h => h.semanticBaseChange a.toRingHom
  · intro h
    have family : (H.matrices.map a.toRingHom).toNatural = H.semanticBaseChange a.toRingHom :=
      (StateMatrices.toNatural_map H.matrices a.toRingHom).trans
        (congrArg (fun K => K.semanticBaseChange a.toRingHom) H.toNatural_matrices)
    have mapped := (linearPreservesAll_iff_coeff_zero i
      (A.baseChange a.toRingHom) (B.baseChange a.toRingHom) (H.matrices.map a.toRingHom)).1 (family.symm ▸ h)
    have source : LinearPreservesAll i A B H.matrices.toNatural := by
      apply (linearPreservesAll_iff_coeff_zero i A B H.matrices).2
      constructor
      · intro f j k
        apply a.injective
        change a.toRingHom (MvPolynomial.coeff k (totalLinearResidual i A B H.matrices f j)) = a.toRingHom 0
        rw [← totalLinearResidual_coeff_baseChange i A B H.matrices a.toRingHom f j k]
        exact (mapped.1 f j k).trans (map_zero a.toRingHom).symm
      · intro q j k
        apply a.injective
        change a.toRingHom (MvPolynomial.coeff k (quantityLinearResidual i A B H.matrices q j)) = a.toRingHom 0
        rw [← quantityLinearResidual_coeff_baseChange i A B H.matrices a.toRingHom q j k]
        exact (mapped.2 q j k).trans (map_zero a.toRingHom).symm
    exact H.toNatural_matrices ▸ source

end ScalarIsomorphism

section SpectrumCarriers
variable {R : Type u} [CommRing R] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules) (F : tau.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType)

/-- All raw original spectrum sheaf maps correspond to all natural linear families over the original ring, with no preservation or invertibility condition. -/
def specFreeChartCarrierNaturalsEquiv :
    (∀ s, E s ⟶ F (sortMap s)) ≃ NaturalLinearStateFamily R sortMap m n :=
  (freeChartCarrierMatricesEquiv m n E F source target sortMap).trans
    ((StateMatrices.ringEquiv (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
      sortMap m n).trans stateMatrixEquiv)

/-- Every original raw family is normalized by precisely the existing semantic ring transport. -/
theorem specFreeChartCarrierNaturalsEquiv_apply (H : ∀ s, E s ⟶ F (sortMap s)) :
    specFreeChartCarrierNaturalsEquiv m n E F source target sortMap H =
      (freeChartCarrierNaturalsEquiv m n E F source target sortMap H).semanticBaseChange
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom :=
  StateMatrices.toNatural_map
    (freeChartCarrierMatricesEquiv m n E F source target sortMap H)
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom

/-- The normalized raw family reads the original actual point action on every algebra over the original ring. -/
theorem specFreeChartCarrierNaturalsEquiv_point
    (H : ∀ s, E s ⟶ F (sortMap s)) (U : Type u) [CommRing U] [Algebra R U] (s : sig.SortType) :
    letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    ∀ x : ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U),
      (specFreeChartCarrierNaturalsEquiv m n E F source target sortMap H).app U s
          (freeChartCarrierPointEquiv m E source U s x) =
        freeChartCarrierPointEquiv n F target U (sortMap s)
          (x ≫ (Scheme.Modules.pullback
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (H s)) := by
  letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  intro x
  rw [specFreeChartCarrierNaturalsEquiv_apply]
  exact freeChartCarrierNaturalsEquiv_point m n E F source target sortMap H U s x

end SpectrumCarriers

section SpectrumChanges
variable {R : Type u} [CommRing R] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
    (i : Interpretation S T)

/-- All original sheaf primitive graphs and all primitive equations over the original spectrum ring impose exactly the same predicate on each raw family. -/
theorem specFreeChart_preserves_iff (H : SheafPolynomialCarrierMaps i A B) :
    SheafPolynomialPreserves i A B H ↔
      LinearPreservesAll i
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := S) (rank := m) d A source)
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := n) e B target)
        (specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort H) := by
  rw [specFreeChartCarrierNaturalsEquiv_apply]
  exact (freeChart_preserves_iff (X := Spec (.of R)) d e A B source target i H).trans
    (linearPreservesAll_ringEquiv_iff (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv i
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := S) (rank := m) d A source)
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := n) e B target)
      (freeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort H))

/-- On an actual spectrum, every original all-test sheaf change corresponds to every independently supplied natural linear change over the original coefficient ring. -/
def specFreeChartChangeEquiv : SheafPolynomialChange i A B ≃
    NaturalLinearPrimitiveChange i
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := S) (rank := m) d A source)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := n) e B target) :=
  (freeChartChangeEquiv (X := Spec (.of R)) d e A B source target i).trans
    (naturalLinearChangeRingEquiv (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv i
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := S) (rank := m) d A source)
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := n) e B target))

/-- The whole original spectrum change is recovered, including every arbitrary rectangular component and primitive graph. -/
theorem specFreeChartChangeEquiv_left_inv (H : SheafPolynomialChange i A B) :
    (specFreeChartChangeEquiv d e A B source target i).symm
      (specFreeChartChangeEquiv d e A B source target i H) = H :=
  (specFreeChartChangeEquiv d e A B source target i).symm_apply_apply H

/-- Every independent natural preserving change over the original ring is recovered on every coefficient algebra. -/
theorem specFreeChartChangeEquiv_right_inv
    (H : NaturalLinearPrimitiveChange i
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := S) (rank := m) d A source)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := n) e B target)) :
    specFreeChartChangeEquiv d e A B source target i
      ((specFreeChartChangeEquiv d e A B source target i).symm H) = H :=
  (specFreeChartChangeEquiv d e A B source target i).apply_symm_apply H

/-- Scalar normalization is the existing semantic base change of the original whole family through the actual global-sections ring isomorphism. -/
theorem specFreeChartChangeEquiv_val (H : SheafPolynomialChange i A B) :
    (specFreeChartChangeEquiv d e A B source target i H).val =
      (freeChartChangeEquiv (X := Spec (.of R)) d e A B source target i H).val.semanticBaseChange
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom :=
  congrArg Subtype.val
    (naturalLinearChangeRingEquiv_apply (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv i
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := S) (rank := m) d A source)
      (SheafPolynomialModel.toChartNaturalModel (X := Spec (.of R)) (T := T) (rank := n) e B target)
      (freeChartChangeEquiv (X := Spec (.of R)) d e A B source target i H))

/-- Preserving-change normalization and the independent all-raw-H normalization have exactly the same original state family. -/
theorem specFreeChartChangeEquiv_carriers (H : SheafPolynomialChange i A B) :
    (specFreeChartChangeEquiv d e A B source target i H).val =
      specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier source target i.onSort H.onSort := by
  rw [specFreeChartChangeEquiv_val, specFreeChartCarrierNaturalsEquiv_apply]
  rfl

/-- The normalized native model arrow retains every original pulled-back sheaf value on all algebras over the original ring. -/
theorem specFreeChartChangeEquiv_toModelHom_apply
    (H : SheafPolynomialChange i A B) (U : Type u) [CommRing U] [Algebra R U]
    (s : S.signature.SortType) :
    letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    ∀ x : ModulePoint (A.str.carrier s)
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U),
      ((specFreeChartChangeEquiv d e A B source target i H).toModelHom U).hom.onSort s
          (freeChartCarrierPointEquiv m A.str.carrier source U s x) =
        freeChartCarrierPointEquiv n B.str.carrier target U (i.onSort s)
          (x ≫ (Scheme.Modules.pullback
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (H.onSort s)) := by
  letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  intro x
  change (specFreeChartChangeEquiv d e A B source target i H).val.app U s
      (freeChartCarrierPointEquiv m A.str.carrier source U s x) = _
  rw [specFreeChartChangeEquiv_val]
  exact freeChartChangeEquiv_toModelHom_apply (X := Spec (.of R)) d e A B source target i H U s x

end SpectrumChanges


/-- Equality of the two independent whole model endpoints transports the existing native change type without unfolding any Law proof. -/
private def freeChart_changeTransportEquiv {R : Type u} [CommRing R] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ} (i : Interpretation S T)
    {A A' : NaturalModel R S m} {B B' : NaturalModel R T n} (ha : A = A') (hb : B = B') :
    NaturalLinearPrimitiveChange i A B ≃ NaturalLinearPrimitiveChange i A' B' := by
  cases ha
  cases hb
  exact Equiv.refl _

/-- Whole endpoint transport retains the entire independent natural state family. -/
private theorem freeChart_castNaturalChange_val {R : Type u} [CommRing R] {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ} (i : Interpretation S T)
    {A A' : NaturalModel R S m} {B B' : NaturalModel R T n} (ha : A = A') (hb : B = B')
    (H : NaturalLinearPrimitiveChange i A B) :
    (freeChart_changeTransportEquiv i ha hb H).val = H.val := by
  cases ha
  cases hb
  rfl

section ReconstructedChanges
variable {R : Type u} [CommRing R] {sig₀ sig₁ : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} (equations₀ : I₀ → ActualPolynomialEquation sig₀)
    (equations₁ : I₁ → ActualPolynomialEquation sig₁) (m : sig₀.SortType → ℕ) (n : sig₁.SortType → ℕ)
    (d : PrimitiveDegreeBounds sig₀) (e : PrimitiveDegreeBounds sig₁)
    (A : NaturalModel R (equationTheory equations₀) m) (B : NaturalModel R (equationTheory equations₁) n)
    (boundedA : A.val.HasDegreeBounds d) (boundedB : B.val.HasDegreeBounds e)
    (E : sig₀.SortType → (Spec (.of R)).Modules) (F : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n s) ≅ F s)
    (i : Interpretation (equationTheory equations₀) (equationTheory equations₁))

/-- All independently supplied preserving natural changes reconstruct actual lawful sheaf changes between the whole reconstructed endpoint models, in both directions. -/
def specFreeChartReconstructedChangeEquiv :
    SheafPolynomialChange i
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₁) n equations₁ B e boundedB F target) ≃ NaturalLinearPrimitiveChange i A B :=
  (specFreeChartChangeEquiv (R := R) (S := equationTheory equations₀) (T := equationTheory equations₁)
    (m := m) (n := n) d e
    (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
    (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₁) n equations₁ B e boundedB F target) source target i).trans
    (freeChart_changeTransportEquiv (R := R) (S := equationTheory equations₀) (T := equationTheory equations₁)
      (m := m) (n := n) i
      (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
      (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig₁) n equations₁ B e boundedB F target))

/-- The whole model roundtrips retain exactly the original raw sheaf-map family under the normalized all-H classification. -/
theorem specFreeChartReconstructedChangeEquiv_carriers
    (H : SheafPolynomialChange i
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₁) n equations₁ B e boundedB F target)) :
    (specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁) equations₀ equations₁ m n d e A B boundedA boundedB E F source target i H).val =
      specFreeChartCarrierNaturalsEquiv (R := R) (sig := sig₀) (tau := sig₁) m n E F source target i.onSort H.onSort :=
  (freeChart_castNaturalChange_val (R := R) (S := equationTheory equations₀) (T := equationTheory equations₁) (m := m) (n := n) i
    (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
    (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig₁) n equations₁ B e boundedB F target)
    (specFreeChartChangeEquiv (R := R) (S := equationTheory equations₀) (T := equationTheory equations₁) (m := m) (n := n) d e
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₁) n equations₁ B e boundedB F target) source target i H)).trans
    (specFreeChartChangeEquiv_carriers (R := R) (S := equationTheory equations₀) (T := equationTheory equations₁) (m := m) (n := n) d e
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₀) m equations₀ A d boundedA E source)
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig₁) n equations₁ B e boundedB F target) source target i H)

/-- Reconstruction of any independent preserving native change returns exactly its full raw sheaf-map family, with no selected maps or extra preservation certificate. -/
theorem specFreeChartReconstructedChangeEquiv_symm_onSort (H : NaturalLinearPrimitiveChange i A B) :
    ((specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁) equations₀ equations₁ m n d e A B boundedA boundedB E F source target i).symm H).onSort =
      (specFreeChartCarrierNaturalsEquiv (R := R) (sig := sig₀) (tau := sig₁) m n E F source target i.onSort).symm H.val := by
  apply (specFreeChartCarrierNaturalsEquiv (R := R) (sig := sig₀) (tau := sig₁) m n E F source target i.onSort).injective
  calc
    _ = (specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁) equations₀ equations₁ m n d e A B boundedA boundedB E F source target i
        ((specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁) equations₀ equations₁ m n d e A B boundedA boundedB E F source target i).symm H)).val :=
      (specFreeChartReconstructedChangeEquiv_carriers (R := R) (sig₀ := sig₀) (sig₁ := sig₁) equations₀ equations₁ m n d e A B boundedA boundedB E F source target i _).symm
    _ = H.val := congrArg Subtype.val
      ((specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁) equations₀ equations₁ m n d e A B boundedA boundedB E F source target i).apply_symm_apply H)
    _ = _ := (specFreeChartCarrierNaturalsEquiv (R := R) (sig := sig₀) (tau := sig₁) m n E F source target i.onSort).apply_symm_apply H.val |>.symm

end ReconstructedChanges

end SHIGURE.PolynomialRealizations
