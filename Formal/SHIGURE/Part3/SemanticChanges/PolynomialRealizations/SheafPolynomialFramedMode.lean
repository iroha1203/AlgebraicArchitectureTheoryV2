import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationFramedDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartBasisComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonTransport
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms
import Formal.SHIGURE.Part2.Marked.AffineMarkedPullbackComparison
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence

/-! # Whole framed bounded objects and all original interpreted Hom families

Completed C2 chart equivalences are connected to the original mode.
This consumer composes the existing all-H equivalences. It introduces no
new realization-mode object, excludes no rectangular or noninvertible map,
and retains the original coefficient-ring normalization in both directions.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section CanonicalFramePoints

variable {X Y Z : Scheme.{u}}

/-- Actual frame coordinates before any affine chart or coefficient ring is
supplied. This private core is used to identify the existing chart reading. -/
private def framedModulePoint {n : ℕ} {E : X.Modules}
    (frame : RealizationFamilies.Marked.freeModuleSheaf X n ≅ E)
    (g : Y ⟶ X) (x : ModulePoint E g) :
    unitModule Y ⟶ RealizationFamilies.Marked.freeModuleSheaf Y n :=
  x ≫ (Scheme.Modules.pullback g).map frame.inv ≫ (freeModuleSheafPullbackIso g n).hom

/-- The canonical pulled frame reads every original test point by the same
whole map as the original frame at its actual composite test. -/
private theorem framedModulePoint_pullback {n : ℕ} {E : X.Modules}
    (frame : RealizationFamilies.Marked.freeModuleSheaf X n ≅ E)
    (f : Y ⟶ X) (g : Z ⟶ Y)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    framedModulePoint ((freeModuleSheafPullbackIso f n).symm ≪≫
        (Scheme.Modules.pullback f).mapIso frame) g x =
      framedModulePoint frame (g ≫ f)
        (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) := by
  change x ≫ (Scheme.Modules.pullback g).map
      ((Scheme.Modules.pullback f).map frame.inv ≫ (freeModuleSheafPullbackIso f n).hom) ≫
        (freeModuleSheafPullbackIso g n).hom =
    (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
      (Scheme.Modules.pullback (g ≫ f)).map frame.inv ≫
        (freeModuleSheafPullbackIso (g ≫ f) n).hom
  rw [CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [freeModuleSheafPullbackIso_comp f g n]
  have natural := (Scheme.Modules.pullbackComp g f).hom.naturality frame.inv
  simpa only [CategoryTheory.Functor.comp_map, Category.assoc] using
    congrArg (fun k => x ≫ k ≫ (freeModuleSheafPullbackIso (g ≫ f) n).hom) natural

variable [IsAffine X] {sig : Signature.{u}} (rank : sig.SortType → ℕ)
  (E : sig.SortType → X.Modules)
  (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)

/-- Original framed sections, pulled to any affine test, have exactly the
scalar-extended original basis coordinates. Named free generators supply
the equation, so the coordinate compatibility is not an input premise. -/
private theorem framedSectionCoordinates_pullback (s : sig.SortType)
    {Y : Scheme.{u}} (g : Y ⟶ X) (V : Y.affineOpens)
    (inside : V.1 ≤ g ⁻¹ᵁ (⊤ : X.Opens)) (y : (E s).val.obj (op ⊤)) :
    freeModuleSheafSectionsEquiv Y V.1 (rank s)
      ((freeModuleSheafPullbackIso g (rank s)).hom.val.app (op V.1)
        (((Scheme.Modules.pullback g).map (frame s).inv).val.app (op V.1)
          (affinePullbackSectionsMap g (E s) ⟨⊤, isAffineOpen_top X⟩ V inside y))) =
      fun j => (g.appLE ⊤ V.1 inside)
        ((freeChartCarrierBasis rank E frame s).equivFun y ⟨j⟩) := by
  rw [affinePullbackSectionsMap_naturality]
  have reads := freeModuleSheafPullbackSections_coordinates g (rank s)
    ⟨⊤, isAffineOpen_top X⟩ V inside
    (freeModuleSheafSectionsEquiv X ⊤ (rank s) ((frame s).inv.val.app (op ⊤) y))
  rw [LinearEquiv.symm_apply_apply] at reads
  simpa only [freeChartCarrierBasis_readout] using reads

/-- The existing C2 all-algebra coordinate reading is the native actual
frame-point reading, normalized by the original ΓSpecIso, on every K. -/
private theorem freeChartCarrierPointEquiv_native (K : Type u) [CommRing K]
    [Algebra Γ(X, ⊤) K] (s : sig.SortType)
    (x : ModulePoint (E s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K)) (j : Fin (rank s)) :
    freeChartCarrierPointEquiv rank E frame K s x j =
      (Scheme.ΓSpecIso (.of K)).hom
        (freeModuleSheafSectionsEquiv (Spec (.of K)) ⊤ (rank s)
          ((framedModulePoint (frame s)
            (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K) x).val.app (op ⊤) (1 : Γ(Spec (.of K), ⊤))) j) := by
  classical
  let g := sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K
  let V : (Spec (.of K)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let b := freeChartCarrierBasis rank E frame s
  let coord := sheafAffineAlgebraPointEquiv (E s)
    (freeChartCarrier_rank rank E frame s).1.quasiCoherent ⟨⊤, isAffineOpen_top X⟩ b K
  obtain ⟨z, rfl⟩ := coord.symm.surjective x
  change (coord (coord.symm z)) ⟨j⟩ = _
  rw [Equiv.apply_symm_apply]
  have sections := sheafAffineAlgebraPointEquiv_symm_top (E s)
    (freeChartCarrier_rank rank E frame s).1.quasiCoherent ⟨⊤, isAffineOpen_top X⟩ b K z
  have inside : V.1 ≤ g ⁻¹ᵁ (⊤ : X.Opens) := by simp
  have basisRead (r : ULift.{u} (Fin (rank s))) :
      freeModuleSheafSectionsEquiv (Spec (.of K)) ⊤ (rank s)
        ((freeModuleSheafPullbackIso g (rank s)).hom.val.app (op ⊤)
          (((Scheme.Modules.pullback g).map (frame s).inv).val.app (op ⊤)
            (affinePullbackSectionsMap g (E s) ⟨⊤, isAffineOpen_top X⟩ V inside (b r)))) =
        Pi.single r.down 1 := by
    calc
      _ = fun j => (g.appLE ⊤ V.1 inside) (b.equivFun (b r) ⟨j⟩) := by
        simpa only [b, V] using
          (framedSectionCoordinates_pullback (X := X) (sig := sig) rank E frame s
            (Y := Spec (.of K)) g V inside (b r))
      _ = Pi.single r.down 1 := by
        cases r with
        | up r =>
          funext k
          simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have unnormalized :
      freeModuleSheafSectionsEquiv (Spec (.of K)) ⊤ (rank s)
        ((framedModulePoint (frame s) g (coord.symm z)).val.app (op ⊤) (1 : Γ(Spec (.of K), ⊤))) j =
      (Scheme.ΓSpecIso (.of K)).inv (z ⟨j⟩) := by
    change (freeModuleSheafSectionsEquiv (Spec (.of K)) ⊤ (rank s)
      ((freeModuleSheafPullbackIso g (rank s)).hom.val.app (op ⊤)
        (((Scheme.Modules.pullback g).map (frame s).inv).val.app (op ⊤)
          ((coord.symm z).val.app (op ⊤) (1 : Γ(Spec (.of K), ⊤)))))) j = _
    rw [← modulePointTopEquiv_apply (E s) g (coord.symm z),
      sections, map_sum, map_sum, map_sum]
    simp_rw [map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    let summand (r : ULift.{u} (Fin (rank s))) : Γ(Spec (.of K), ⊤) :=
      (Scheme.ΓSpecIso (.of K)).inv (z r) *
        (Pi.single r.down (1 : Γ(Spec (.of K), ⊤)) :
          Fin (rank s) → Γ(Spec (.of K), ⊤)) j
    calc
      _ = ∑ r, summand r := by
        apply Finset.sum_congr rfl
        intro r _
        exact congrArg (fun v : Fin (rank s) → Γ(Spec (.of K), ⊤) =>
          (Scheme.ΓSpecIso (.of K)).inv (z r) * v j) (basisRead r)
      _ = summand (⟨j⟩ : ULift.{u} (Fin (rank s))) := by
        apply Finset.sum_eq_single (⟨j⟩ : ULift.{u} (Fin (rank s)))
        · intro r _ hr
          have neq : r.down ≠ j := by
            intro same
            exact hr (ULift.ext _ _ same)
          simp [summand, Pi.single_apply, Ne.symm neq]
        · simp
      _ = _ := by simp [summand]
  rw [unnormalized]
  exact ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.apply_symm_apply (z ⟨j⟩)).symm

end CanonicalFramePoints

/-- Read the existing chart model iso on carriers before a concrete pulled model is inserted. -/
private theorem framedTestModelIso_hom_apply {X : Scheme.{u}} [IsAffine X]
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s)
    (K : Type u) [CommRing K] [Algebra Γ(X, ⊤) K] (s : T.signature.SortType)
    (x : ModulePoint (A.str.carrier s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K)) :
    (A.freeChartTestModelIso d frame K).hom.hom.onSort s x =
      freeChartCarrierPointEquiv rank A.str.carrier frame K s x := rfl

/-- Read the original bounded model pullback comparison as its native whole module map. -/
private theorem framedPullbackTestModelIso_hom_apply {X Y Z : Scheme.{u}}
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (f : Y ⟶ X) (g : Z ⟶ Y) (s)
    (x : ModulePoint ((A.pullback f).str.carrier s) g) :
    (A.pullbackTestModelIso f Z g).hom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) := rfl

/-- Equality of the actual test morphisms reads the original module pullback-congruence map. -/
private theorem framedTestModelCongr_hom_apply {X Y : Scheme.{u}}
    {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) {g h : Y ⟶ X} (same : g = h) (s)
    (x : ModulePoint (A.str.carrier s) g) :
    (eqToIso (congrArg (fun t => A.toModel Y t) same)).hom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackCongr same).hom.app (A.str.carrier s) := by
  cases same
  simp only [eqToIso_refl, Iso.refl_hom, Model.id_apply,
    Scheme.Modules.pullbackCongr, NatTrans.id_app, Category.comp_id]

/-- Whole natural models are identified from actual test isos with identity carrier readout, before a chart or coefficient morphism is specialized. -/
private theorem naturalModel_eq_baseChange_of_native
    {R S : Type u} [CommRing R] [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (N : NaturalModel S T rank)
    (M : NaturalModel R T rank) (f : R →+* S)
    (natives : ∀ (K : Type u) [CommRing K] [Algebra S K],
      letI : Algebra R K := Algebra.compHom K f
      N.evaluate K ≅ M.evaluate K)
    (reads : ∀ (K : Type u) [CommRing K] [Algebra S K],
      ∀ s (x : Fin (rank s) → K), (natives K).hom.hom.onSort s x = x) :
    N = M.baseChange f := by
  apply Subtype.ext
  rw [NaturalModel.baseChange_val]
  apply NaturalStructure.eq_of_toStructure_eq
  intro K _ _
  letI : Algebra R K := Algebra.compHom K f
  rw [NaturalStructure.toStructure_baseChange]
  let native := natives K
  have raw : native.hom.hom.onSort = fun _ => id := by
    funext s x
    exact reads K s x
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext op xs
    simpa only [raw, Assignment.map_id] using native.hom.hom.total_comm op xs
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs
    simpa only [raw, Assignment.map_id] using native.hom.hom.quantity_comm q xs

/-- Package the original pullback test iso and the actual test-arrow equality
before any affine coefficient test is supplied. -/
private def framedNativePullbackIso {X Y Z : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (f : Y ⟶ X) (g : Z ⟶ Y)
    (h : Z ⟶ X) (same : g ≫ f = h) :
    (A.pullback f).toModel Z g ≅ A.toModel Z h :=
  A.pullbackTestModelIso f Z g ≪≫
    eqToIso (congrArg (fun t => A.toModel Z t) same)

/-- The packaged native test iso retains the whole original module action
on every original test point. -/
private theorem framedNativePullbackIso_hom_apply {X Y Z : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (f : Y ⟶ X) (g : Z ⟶ Y)
    (h : Z ⟶ X) (same : g ≫ f = h) (s : T.signature.SortType)
    (x : ModulePoint ((A.pullback f).str.carrier s) g) :
    (framedNativePullbackIso A f g h same).hom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) ≫
        (Scheme.Modules.pullbackCongr same).hom.app (A.str.carrier s) := by
  subst h
  simpa only [framedNativePullbackIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
    Model.comp_apply, Model.id_apply, Scheme.Modules.pullbackCongr,
    NatTrans.id_app, Category.comp_id] using
    framedPullbackTestModelIso_hom_apply A f g s x

/-- Conjugate an arbitrary native test iso by its two original chart isos,
with all model endpoints fixed before any concrete chart is inserted. -/
private def framedNativeComparison {T : Theory.{u}} {P Q C D : Model T}
    (source : P ≅ Q) (transition : P ≅ C) (target : C ≅ D) : Q ≅ D :=
  source.symm ≪≫ transition ≪≫ target

/-- Read the generic conjugated test iso without expanding any concrete
chart model or its Law proofs. -/
private theorem framedNativeComparison_hom_apply {T : Theory.{u}} {P Q C D : Model T}
    (source : P ≅ Q) (transition : P ≅ C) (target : C ≅ D)
    (s : T.signature.SortType) (x : Q.obj.carrier s) :
    (framedNativeComparison source transition target).hom.hom.onSort s x =
      target.hom.hom.onSort s
        (transition.hom.hom.onSort s (source.inv.hom.onSort s x)) := rfl

section WholeCoefficientFrames

variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]

/-- The actual transported frame uses the canonical free-module comparison
and the actual module pullback, with no new trivialization choice. -/
def canonicalPulledFrame {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (f : Y ⟶ X) (s : sig.SortType) :
    RealizationFamilies.Marked.freeModuleSheaf Y (rank s) ≅ (Scheme.Modules.pullback f).obj (E s) :=
  (freeModuleSheafPullbackIso f (rank s)).symm ≪≫ (Scheme.Modules.pullback f).mapIso (frame s)

/-- The coefficient algebra test after an affine base change is its original
composite test. The actual affine ring map generates the required algebra. -/
private theorem affineCoefficientTest_comp (f : Y ⟶ X) (K : Type u) [CommRing K]
    [Algebra Γ(Y, ⊤) K] :
    letI : Algebra Γ(X, ⊤) K := Algebra.compHom K
      (f.appLE ⊤ ⊤ (by simp)).hom
    sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K =
      sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top Y⟩ K ≫ f := by
  letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
  change Spec.map ((f.appLE ⊤ ⊤ (by simp)) ≫
      CommRingCat.ofHom (algebraMap Γ(Y, ⊤) K)) ≫ (isAffineOpen_top X).fromSpec = _
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top X) (isAffineOpen_top Y)]
  rfl

omit [IsAffine X] in
/-- The native frame-point reading respects the actual equality comparison
between two test morphisms. This applies before chart coordinates are used. -/
private theorem framedModulePoint_congr {n : ℕ} {E : X.Modules}
    (frame : RealizationFamilies.Marked.freeModuleSheaf X n ≅ E)
    {K : Scheme.{u}} {g g' : K ⟶ X} (same : g = g') (x : ModulePoint E g) :
    framedModulePoint frame g x =
      framedModulePoint frame g' (x ≫ (Scheme.Modules.pullbackCongr same).hom.app E) := by
  subst g'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id]

omit [IsAffine X] [IsAffine Y] in
/-- Compose the two original native point comparisons on arbitrary test arrows,
so actual affine tests specialize one already typed point equality. -/
private theorem framedModulePoint_pullback_congr {n : ℕ} {E : X.Modules}
    (frame : RealizationFamilies.Marked.freeModuleSheaf X n ≅ E)
    (f : Y ⟶ X) {Z : Scheme.{u}} (g : Z ⟶ Y) (h : Z ⟶ X)
    (same : g ≫ f = h) (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    framedModulePoint ((freeModuleSheafPullbackIso f n).symm ≪≫
        (Scheme.Modules.pullback f).mapIso frame) g x =
      framedModulePoint frame h
        (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E ≫
          (Scheme.Modules.pullbackCongr same).hom.app E) := by
  have first := framedModulePoint_pullback frame f g x
  have second := framedModulePoint_congr frame same
    (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E)
  simpa only [Category.assoc] using first.trans second

/-- Every coordinate on every coefficient algebra reads the canonical
pulled frame by the original native point comparison. No coordinate or
frame-naturality compatibility is accepted as an external premise. -/
private theorem freeChartCarrierPointEquiv_pullback {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E : sig.SortType → X.Modules)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    (f : Y ⟶ X) (K : Type u) [CommRing K] [Algebra Γ(Y, ⊤) K] (s : sig.SortType) :
    letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
    ∀ x : ModulePoint ((Scheme.Modules.pullback f).obj (E s))
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top Y⟩ K),
      freeChartCarrierPointEquiv rank (fun s => (Scheme.Modules.pullback f).obj (E s))
          (canonicalPulledFrame rank E frame f) K s x =
        freeChartCarrierPointEquiv rank E frame K s
          (x ≫ (Scheme.Modules.pullbackComp
              (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top Y⟩ K) f).hom.app (E s) ≫
            (Scheme.Modules.pullbackCongr (affineCoefficientTest_comp f K).symm).hom.app (E s)) := by
  letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
  intro x
  funext j
  rw [freeChartCarrierPointEquiv_native, freeChartCarrierPointEquiv_native]
  apply congrArg (fun p : unitModule (Spec (.of K)) ⟶
      RealizationFamilies.Marked.freeModuleSheaf (Spec (.of K)) (rank s) =>
    (Scheme.ΓSpecIso (.of K)).hom
      (freeModuleSheafSectionsEquiv (Spec (.of K)) ⊤ (rank s)
        (p.val.app (op ⊤) (1 : Γ(Spec (.of K), ⊤))) j))
  exact framedModulePoint_pullback_congr (frame s) f
    (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top Y⟩ K)
    (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K)
    (affineCoefficientTest_comp f K).symm x

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- Whole affine framed-model extraction commutes with arbitrary coefficient
change. The actual native test-model iso and the generated point equality
prove all primitive equations together; no source boundedness is assumed. -/
theorem SheafPolynomialModel.toChartNaturalModel_pullback
    (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ A.str.carrier s)
    (f : Y ⟶ X) :
    SheafPolynomialModel.toChartNaturalModel d (A.pullback f)
        (canonicalPulledFrame rank A.str.carrier frame f) =
      (SheafPolynomialModel.toChartNaturalModel d A frame).baseChange
        (f.appLE ⊤ ⊤ (by simp)).hom := by
  let frame' := canonicalPulledFrame rank A.str.carrier frame f
  let native (K : Type u) [CommRing K] [Algebra Γ(Y, ⊤) K] :
      letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
      (SheafPolynomialModel.toChartNaturalModel d (A.pullback f) frame').evaluate K ≅
        (SheafPolynomialModel.toChartNaturalModel d A frame).evaluate K := by
    letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
    let g := sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top Y⟩ K
    exact framedNativeComparison
      (SheafPolynomialModel.freeChartTestModelIso d (A.pullback f) frame' K)
      (framedNativePullbackIso A f g
        (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K)
        (affineCoefficientTest_comp f K).symm)
      (SheafPolynomialModel.freeChartTestModelIso d A frame K)
  apply naturalModel_eq_baseChange_of_native
    (SheafPolynomialModel.toChartNaturalModel d (A.pullback f) frame')
    (SheafPolynomialModel.toChartNaturalModel d A frame)
    (f.appLE ⊤ ⊤ (by simp)).hom native
  intro K _ _
  letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
  intro s x
  let e := freeChartCarrierPointEquiv rank (A.pullback f).str.carrier frame' K s
  simp only [native, framedNativeComparison_hom_apply,
    SheafPolynomialModel.freeChartTestModelIso_inv_apply,
    framedNativePullbackIso_hom_apply, framedTestModelIso_hom_apply]
  exact (freeChartCarrierPointEquiv_pullback rank A.str.carrier frame f K s
    (e.symm x)).symm.trans (e.apply_symm_apply x)

end WholeCoefficientFrames

section SpectrumCoefficientModels

variable {R R' : Type u} [CommRing R] [CommRing R'] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- Over the original coefficient rings the whole extracted pulled model is
the original whole coefficient-changed model. ΓSpecIso naturality identifies
the ring maps only after the all-test model equality has been established. -/
theorem SheafPolynomialModel.toSpecNaturalModel_pullback
    (d : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (frame : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (b : R →+* R') :
    SheafPolynomialModel.toSpecNaturalModel d (A.pullback (Spec.map (CommRingCat.ofHom b)))
        (canonicalPulledFrame rank A.str.carrier frame (Spec.map (CommRingCat.ofHom b))) =
      (SheafPolynomialModel.toSpecNaturalModel d A frame).baseChange b := by
  rw [SheafPolynomialModel.toSpecNaturalModel_eq_baseChange,
    SheafPolynomialModel.toChartNaturalModel_pullback, NaturalModel.baseChange_comp,
    SheafPolynomialModel.toSpecNaturalModel_eq_baseChange, NaturalModel.baseChange_comp]
  apply congrArg (fun c => (SheafPolynomialModel.toChartNaturalModel d A frame).baseChange c)
  have square := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom b)
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at square
  exact congrArg CommRingCat.Hom.hom square

end SpectrumCoefficientModels

section WholeCoefficientArrows

variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}

omit [IsAffine X] [IsAffine Y] in
/-- Actual composite-test module comparisons preserve every original raw H;
the comparison is the same native module natural isomorphism for all H. -/
private theorem compositeFramePoint_map (f : Y ⟶ X) {Z : Scheme.{u}}
    (g : Z ⟶ Y) (q : Z ⟶ X) (same : g ≫ f = q)
    {E F : X.Modules} (H : E ⟶ F)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    (x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map H)) ≫
        (Scheme.Modules.pullbackComp g f).hom.app F ≫
        (Scheme.Modules.pullbackCongr same).hom.app F =
      (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E ≫
        (Scheme.Modules.pullbackCongr same).hom.app E) ≫ (Scheme.Modules.pullback q).map H := by
  let c := Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr same
  exact (by
    simpa only [c, Functor.comp_map, Iso.trans_hom, NatTrans.comp_app, Category.assoc] using
      congrArg (fun h => x ≫ h) (c.hom.naturality H))

/-- All-H coordinate extraction commutes with the same actual affine base
change as the whole model. The generated point equality is reused for both
endpoints, and native module naturality transports the arbitrary H itself. -/
theorem freeChartChangeEquiv_pullback_val
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel X S m d.toSheaf) (B : SheafPolynomialModel X T n e.toSheaf)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ A.str.carrier s)
    (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ B.str.carrier t)
    (i : Interpretation S T) (H : SheafPolynomialChange i A B) (f : Y ⟶ X) :
    (freeChartChangeEquiv d e (A.pullback f) (B.pullback f)
      (canonicalPulledFrame m A.str.carrier source f)
      (canonicalPulledFrame n B.str.carrier target f) i (H.pullback f)).val =
    (freeChartChangeEquiv d e A B source target i H).val.semanticBaseChange
      (f.appLE ⊤ ⊤ (by simp)).hom := by
  apply NaturalLinearStateFamily.ext
  intro K _ _ s x
  letI : Algebra Γ(X, ⊤) K := Algebra.compHom K (f.appLE ⊤ ⊤ (by simp)).hom
  let g := sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top Y⟩ K
  let q := sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ K
  let sa := canonicalPulledFrame m A.str.carrier source f
  let sb := canonicalPulledFrame n B.str.carrier target f
  let ea := freeChartCarrierPointEquiv m (A.pullback f).str.carrier sa K s
  let z := ea.symm x
  let z' := z ≫ (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) ≫
    (Scheme.Modules.pullbackCongr (affineCoefficientTest_comp f K).symm).hom.app (A.str.carrier s)
  have inputReads : freeChartCarrierPointEquiv m A.str.carrier source K s z' = x := by
    rw [← freeChartCarrierPointEquiv_pullback m A.str.carrier source f K s]
    exact ea.apply_symm_apply x
  have newReads := freeChartChangeEquiv_toModelHom_apply d e (A.pullback f) (B.pullback f)
    sa sb i (H.pullback f) K s z
  have oldReads := freeChartChangeEquiv_toModelHom_apply d e A B source target i H K s z'
  have outputReads := freeChartCarrierPointEquiv_pullback n B.str.carrier target f K (i.onSort s)
    (z ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (H.onSort s)))
  have maps := compositeFramePoint_map f g q (affineCoefficientTest_comp f K).symm (H.onSort s) z
  change (freeChartChangeEquiv d e (A.pullback f) (B.pullback f) sa sb i (H.pullback f)).val.app K s x =
    (freeChartChangeEquiv d e A B source target i H).val.app K s x
  change (freeChartChangeEquiv d e (A.pullback f) (B.pullback f) sa sb i (H.pullback f)).val.app K s (ea z) = _ at newReads
  rw [ea.apply_symm_apply] at newReads
  change freeChartCarrierPointEquiv n (B.pullback f).str.carrier sb K (i.onSort s)
      (z ≫ (Scheme.Modules.pullback g).map ((H.pullback f).onSort s)) = _ at outputReads
  rw [newReads, outputReads, maps]
  rw [inputReads] at oldReads
  exact oldReads.symm

end WholeCoefficientArrows

section SpectrumCoefficientArrows

variable {R R' : Type u} [CommRing R] [CommRing R'] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
  (B : SheafPolynomialModel (Spec (.of R)) T n e.toSheaf)
  (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
  (target : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
  (i : Interpretation S T) (H : SheafPolynomialChange i A B) (b : R →+* R')

/-- The original coefficient-ring normalization commutes with actual
pullback for the complete raw family, using the already proved whole-model
base-change equation at both endpoints. -/
theorem specFreeChartChangeEquiv_pullback_val :
    (specFreeChartChangeEquiv d e
      (A.pullback (Spec.map (CommRingCat.ofHom b)))
      (B.pullback (Spec.map (CommRingCat.ofHom b)))
      (canonicalPulledFrame m A.str.carrier source (Spec.map (CommRingCat.ofHom b)))
      (canonicalPulledFrame n B.str.carrier target (Spec.map (CommRingCat.ofHom b)))
      i (H.pullback (Spec.map (CommRingCat.ofHom b)))).val =
      (specFreeChartChangeEquiv d e A B source target i H).val.semanticBaseChange b := by
  rw [specFreeChartChangeEquiv_val, freeChartChangeEquiv_pullback_val,
    NaturalLinearStateFamily.semanticBaseChange_comp,
    specFreeChartChangeEquiv_val, NaturalLinearStateFamily.semanticBaseChange_comp]
  apply congrArg (fun f => (freeChartChangeEquiv d e A B source target i H).val.semanticBaseChange f)
  have square := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom b)
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at square
  exact congrArg CommRingCat.Hom.hom square

/-- Whole independently specified endpoint equalities and whole raw-family
equality determine an equality of the original dependent change types. -/
private theorem naturalChange_heq_of_models_eq
    {U : Type u} [CommRing U] {A A' : NaturalModel U S m} {B B' : NaturalModel U T n}
    (sameA : A = A') (sameB : B = B')
    (h : NaturalLinearPrimitiveChange i A B) (h' : NaturalLinearPrimitiveChange i A' B')
    (sameH : h.val = h'.val) : HEq h h' := by
  cases sameA
  cases sameB
  exact heq_of_eq (Subtype.ext sameH)

/-- Whole all-H coefficient naturality retains the independently specified
source/target models and every primitive-preservation proof, rather than
only coefficient matrices or a family at one test ring. -/
theorem specFreeChartChangeEquiv_pullback :
    HEq
      (specFreeChartChangeEquiv d e
        (A.pullback (Spec.map (CommRingCat.ofHom b)))
        (B.pullback (Spec.map (CommRingCat.ofHom b)))
        (canonicalPulledFrame m A.str.carrier source (Spec.map (CommRingCat.ofHom b)))
        (canonicalPulledFrame n B.str.carrier target (Spec.map (CommRingCat.ofHom b)))
        i (H.pullback (Spec.map (CommRingCat.ofHom b))))
      ((specFreeChartChangeEquiv d e A B source target i H).baseChange b) :=
  naturalChange_heq_of_models_eq i
    (A.toSpecNaturalModel_pullback d source b) (B.toSpecNaturalModel_pullback e target b)
    _ _ (specFreeChartChangeEquiv_pullback_val d e A B source target i H b)

end SpectrumCoefficientArrows

section SpectrumCoefficientGL

variable {R R' : Type u} [CommRing R] [CommRing R'] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- The C2 whole endpoint-iso correspondence and the all-H correspondence
read exactly the same forward natural family, retaining the original GL. -/
private theorem specEndpointIso_hom_as_change
    (d e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) T rank e.toSheaf)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ B.str.carrier s)
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B) :
    (specFreeChartEndpointIsoEquiv d e A B source target c).hom =
      (specFreeChartChangeEquiv d e A B source target (Interpretation.identity T) c.toChange).val :=
  (specFreeChartCarrierIsoBasisEquiv_natural rank A.str.carrier B.str.carrier source target c.onSort).trans
    (specFreeChartChangeEquiv_carriers d e A B source target (Interpretation.identity T) c.toChange).symm

/-- Inverse uniqueness recovers the entire original GL iso from equality
of its forward family after the independently proved whole endpoint Eq. -/
private theorem naturalIso_heq_of_models_hom
    {U : Type u} [CommRing U] {A A' B B' : NaturalModel U T rank}
    (sameA : A = A') (sameB : B = B')
    (c : NaturalLinearModelIso A B) (c' : NaturalLinearModelIso A' B')
    (sameH : c.hom = c'.hom) : HEq c c' := by
  cases sameA
  cases sameB
  apply heq_of_eq
  apply NaturalLinearModelIso.ext sameH
  apply NaturalLinearStateFamily.ext
  intro K _ _ s x
  calc
    c.inv.app K s x = c.inv.app K s (c'.hom.app K s (c'.inv.app K s x)) :=
      congrArg (c.inv.app K s) (c'.toNaturalLinearStateIso.hom_inv_apply K s x).symm
    _ = c.inv.app K s (c.hom.app K s (c'.inv.app K s x)) := by rw [sameH]
    _ = c'.inv.app K s x := c.toNaturalLinearStateIso.inv_hom_apply K s _

/-- The whole fixed-theory GL correspondence commutes with arbitrary
coefficient maps, including all inverse maps. It is derived from the same
all-K frame equality as the whole models and all arbitrary H. -/
theorem specFreeChartEndpointIsoEquiv_pullback
    (d e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) T rank e.toSheaf)
    (source : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (target : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ B.str.carrier s)
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B) (b : R →+* R') :
    HEq
      (specFreeChartEndpointIsoEquiv d e
        (A.pullback (Spec.map (CommRingCat.ofHom b)))
        (B.pullback (Spec.map (CommRingCat.ofHom b)))
        (canonicalPulledFrame rank A.str.carrier source (Spec.map (CommRingCat.ofHom b)))
        (canonicalPulledFrame rank B.str.carrier target (Spec.map (CommRingCat.ofHom b)))
        (c.pullback (Spec.map (CommRingCat.ofHom b))))
      ((specFreeChartEndpointIsoEquiv d e A B source target c).baseChange b) := by
  apply naturalIso_heq_of_models_hom
    (A.toSpecNaturalModel_pullback d source b) (B.toSpecNaturalModel_pullback e target b)
  change (specFreeChartEndpointIsoEquiv d e
      (A.pullback (Spec.map (CommRingCat.ofHom b)))
      (B.pullback (Spec.map (CommRingCat.ofHom b)))
      (canonicalPulledFrame rank A.str.carrier source (Spec.map (CommRingCat.ofHom b)))
      (canonicalPulledFrame rank B.str.carrier target (Spec.map (CommRingCat.ofHom b)))
      (c.pullback (Spec.map (CommRingCat.ofHom b)))).hom =
    (specFreeChartEndpointIsoEquiv d e A B source target c).hom.semanticBaseChange b
  rw [specEndpointIso_hom_as_change, specEndpointIso_hom_as_change]
  exact specFreeChartChangeEquiv_pullback_val d e A B source target
    (Interpretation.identity T) c.toChange b

end SpectrumCoefficientGL

section FramedChanges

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

/-- Proposition 7.9's framed all-H comparison connects the actual unrestricted
sheaf-mode Hom to the actual natural-mode Hom for every typed interpretation. -/
def specFramedModeHomEquiv :
    (LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i) ≃
    ((⟨m, SheafPolynomialModel.toSpecNaturalModel d A source⟩ : NaturalModels R S) ⟶
      (interpretationPullbackFunctor i).obj
        ⟨n, SheafPolynomialModel.toSpecNaturalModel e B target⟩) :=
  (LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).symm.trans
    ((specFreeChartChangeEquiv d e A B source target i).trans
      (naturalChangeHomEquiv i
        (SheafPolynomialModel.toSpecNaturalModel d A source)
        (SheafPolynomialModel.toSpecNaturalModel e B target)))

/-- The forward equivalence uses exactly the original raw carrier family and
the original ΓSpecIso coefficient transport, on every coefficient algebra. -/
theorem specFramedModeHomEquiv_val
    (H : LocallyFreePolynomialModels.ofBounded A ⟶
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback i) :
    (specFramedModeHomEquiv d e A B source target i H).val =
      specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier
        source target i.onSort H.onSort := by
  exact (specFreeChartChangeEquiv_carriers d e A B source target i
    ((LocallyFreePolynomialModels.boundedChangeHomEquiv i A B).symm H))

/-- The inverse equivalence retains every raw sheaf map under the inverse
of the same independently supplied carrier-family equivalence. -/
theorem specFramedModeHomEquiv_symm_onSort
    (H : (⟨m, SheafPolynomialModel.toSpecNaturalModel d A source⟩ : NaturalModels R S) ⟶
      (interpretationPullbackFunctor i).obj
        ⟨n, SheafPolynomialModel.toSpecNaturalModel e B target⟩) :
    ((specFramedModeHomEquiv d e A B source target i).symm H).onSort =
      (specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier
        source target i.onSort).symm H.val := by
  apply (specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier
    source target i.onSort).injective
  rw [Equiv.apply_symm_apply]
  have keeps := specFramedModeHomEquiv_val d e A B source target i
    ((specFramedModeHomEquiv d e A B source target i).symm H)
  rw [Equiv.apply_symm_apply] at keeps
  exact keeps.symm

end FramedChanges

/-- The actual evaluation functor retains the existing native raw-map reading on all sheaf arrows. -/
private theorem modeEvaluate_map_apply {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {A B : LocallyFreePolynomialModels X T} (H : A ⟶ B)
    (Y : Scheme.{u}) (g : Y ⟶ X) (s) (x : ModulePoint (A.str.carrier s) g) :
    ((LocallyFreePolynomialModels.evaluate Y g).map H).hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map (H.onSort s) := rfl

section ActualEndpoints

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  (a : Interpretation S T) (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)

/-- All original arbitrary-theory endpoint isomorphisms are exactly the
isomorphisms into the actual unrestricted model pullback, with both inverses. -/
def endpointModeIsoEquiv : SheafPolynomialEndpointIso a A B ≃
    (LocallyFreePolynomialModels.ofBounded A ≅
      (LocallyFreePolynomialModels.ofBounded B).interpretationPullback a) where
  toFun c := LocallyFreePolynomialModels.Hom.isoOfCarrierIso
    (LocallyFreePolynomialModels.boundedChangeHomEquiv a A B c.toChange)
    c.onSort (fun _ => rfl)
  invFun c := {
    onSort := fun s => (LocallyFreePolynomialModels.carrier s).mapIso c
    preserves := ((LocallyFreePolynomialModels.boundedChangeHomEquiv a A B).symm c.hom).preserves }
  left_inv c := by
    apply SheafPolynomialEndpointIso.ext
    funext s
    apply Iso.ext
    rfl
  right_inv c := by
    apply Iso.ext
    apply LocallyFreePolynomialModels.Hom.ext
    rfl

/-- The complete forward and inverse actual-mode components are the original
module isomorphisms; this also handles nonidentity theory/sort maps. -/
theorem endpointModeIsoEquiv_hom_onSort (c : SheafPolynomialEndpointIso a A B) (s) :
    (endpointModeIsoEquiv a A B c).hom.onSort s = (c.onSort s).hom := rfl

/-- The original endpoint inverse survives in the actual mode. -/
theorem endpointModeIsoEquiv_inv_onSort (c : SheafPolynomialEndpointIso a A B) (s) :
    (endpointModeIsoEquiv a A B c).inv.onSort s = (c.onSort s).inv := rfl

/-- Whole native evaluation of the actual-mode endpoint agrees with the
original C2 endpoint, retaining the original interpretation and inverse. -/
theorem endpointModeIsoEquiv_native (c : SheafPolynomialEndpointIso a A B)
    (Y : Scheme.{u}) (g : Y ⟶ X) :
    (LocallyFreePolynomialModels.evaluate Y g).mapIso (endpointModeIsoEquiv a A B c) ≪≫
        eqToIso ((LocallyFreePolynomialModels.ofBounded B).interpretationPullback_toModel a Y g) =
      c.toNativeModelIso Y g := by
  apply Iso.ext
  apply Model.hom_ext
  intro s x
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Model.comp_apply,
    Model.eqToHom_apply, modeEvaluate_map_apply, endpointModeIsoEquiv_hom_onSort,
    SheafPolynomialEndpointIso.toNativeModelIso_hom_apply, cast_eq]

end ActualEndpoints

section NaturalIsomorphisms

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} {A B : NaturalModel R T rank}

/-- Existing independent all-algebra linear isomorphisms give actual
isomorphisms in the natural-model fiber; inverse graphs come from the native
model iso rather than a separate preservation input. -/
def NaturalLinearModelIso.toModeIso (c : NaturalLinearModelIso A B) :
    (⟨rank, A⟩ : NaturalModels R T) ≅ ⟨rank, B⟩ where
  hom := NaturalModels.homOfNative c.hom
    (fun K _ _ => (c.modelIso K).hom) (fun _ _ _ _ _ => rfl)
  inv := NaturalModels.homOfNative c.inv
    (fun K _ _ => (c.modelIso K).inv) (fun _ _ _ _ _ => rfl)
  hom_inv_id := by
    apply NaturalModels.hom_ext
    intro K _ _ s x
    exact c.toNaturalLinearStateIso.inv_hom_apply K s x
  inv_hom_id := by
    apply NaturalModels.hom_ext
    intro K _ _ s x
    exact c.toNaturalLinearStateIso.hom_inv_apply K s x

/-- The whole actual natural-fiber iso evaluates to the original native iso,
so all fixed-carrier equalities and GL inverse data have the same readout. -/
theorem NaturalLinearModelIso.toModeIso_evaluate (c : NaturalLinearModelIso A B)
    (K : Type u) [CommRing K] [Algebra R K] :
    (NaturalModels.evaluate K).mapIso c.toModeIso = c.modelIso K := by
  apply Iso.ext
  apply Model.hom_ext
  intro s x
  simp only [Functor.mapIso_hom, NaturalModels.evaluate_map_apply,
    NaturalLinearModelIso.modelIso_hom_apply, NaturalLinearModelIso.toModeIso,
    NaturalModels.homOfNative_val]

/-- Every actual natural-fiber isomorphism is recovered by the original
independent linear-isomorphism type; both whole inverse families survive. -/
def naturalModeIsoEquiv : NaturalLinearModelIso A B ≃
    ((⟨rank, A⟩ : NaturalModels R T) ≅ ⟨rank, B⟩) where
  toFun := NaturalLinearModelIso.toModeIso
  invFun c := {
    toNaturalLinearStateIso := {
      hom := c.hom.val
      inv := c.inv.val
      hom_inv_id := congrArg Subtype.val c.hom_inv_id
      inv_hom_id := congrArg Subtype.val c.inv_hom_id }
    total_comm K _ _ f xs := by
      have h := (c.hom.realModelHom K).hom.total_comm f xs
      have values : (c.hom.realModelHom K).hom.onSort = c.hom.val.app K := by
        funext s x
        exact NaturalLinearPrimitiveChange.realModelHom_apply c.hom K s x
      simpa only [values] using h
    quantity_comm K _ _ q xs := by
      have h := (c.hom.realModelHom K).hom.quantity_comm q xs
      have values : (c.hom.realModelHom K).hom.onSort = c.hom.val.app K := by
        funext s x
        exact NaturalLinearPrimitiveChange.realModelHom_apply c.hom K s x
      simpa only [values] using h }
  left_inv c := by apply NaturalLinearModelIso.ext <;> rfl
  right_inv c := by apply Iso.ext; apply Subtype.ext; rfl

end NaturalIsomorphisms

/-- Specialize the existing natural-model category before inserting an equation-theory projection; this returns the original category dictionary unchanged. -/
private def naturalModelCategoryAt (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    Category.{u+1,u+1} (NaturalModels R T) := inferInstance

section OriginalGLComparisons

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial]
  [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData R i m n K ρ} {p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- Use the original natural-model category at the independently specified source equation theory. -/
local instance sourceEquationNaturalCategory : Category.{u+1,u+1} (NaturalModels R (equationTheory E₀)) :=
  naturalModelCategoryAt R (equationTheory E₀)

/-- The independently specified target uses the same existing category constructor. -/
local instance targetEquationNaturalCategory : Category.{u+1,u+1} (NaturalModels R (equationTheory E₁)) :=
  naturalModelCategoryAt R (equationTheory E₁)

/-- Every original fixed-theory GL comparison gives the whole actual natural
mode square. This consumes all-algebra natural linear isos, with no claim
that maps on a single test algebra determine a whole arrow. -/
theorem NaturalLinearComparison.mode_square (c : NaturalLinearComparison p q) :
    c.sourceIso.toModeIso.hom ≫ naturalChangeHomEquiv i q.source q.target q.change.val =
      naturalChangeHomEquiv i p.source p.target p.change.val ≫
        (interpretationPullbackFunctor i).map c.targetIso.toModeIso.hom := by
  apply NaturalModels.hom_ext
  intro U _ _ s x
  exact c.comm U s x

/-- Original shared source carriers remain identities inside the actual
mode comparison; no fresh fixed-carrier certificate is introduced. -/
theorem NaturalLinearComparison.mode_source_fixed (c : NaturalLinearComparison p q)
    (U : Type u) [CommRing U] [Algebra R U] (s : K.SortType)
    (x : Fin (m (D.sourceNames.val.onSort s)) → U) :
    c.sourceIso.toModeIso.hom.val.app U (D.sourceNames.val.onSort s) x = x :=
  c.source_fixed U s x

/-- The original independent shared target identities have the same actual
mode readout, together with the original inverse endpoint maps. -/
theorem NaturalLinearComparison.mode_target_fixed (c : NaturalLinearComparison p q)
    (U : Type u) [CommRing U] [Algebra R U] (s : K.SortType)
    (x : Fin (n (D.targetNames.val.onSort s)) → U) :
    c.targetIso.toModeIso.hom.val.app U (D.targetNames.val.onSort s) x = x :=
  c.target_fixed U s x

end OriginalGLComparisons

/-- The original ordinary scheme-row map is the existing unrestricted theory pullback. -/
private theorem polynomialModeRow_map {X : Scheme.{u}} {P Q : PolynomialTheory.{u}}
    (i : P ⟶ Q) :
    ((LocallyFreePolynomialModels.schemeRows.row (op X)).map i.op).toFunctor =
      LocallyFreePolynomialModels.PolynomialTheory.modelPullback (X := X) i := rfl

/-- Read composition in the stored actual scheme-row category before inserting
any concrete bounded model or endpoint comparison. -/
private theorem polynomialModeRow_comp_onSort {X : Scheme.{u}} {P : PolynomialTheory.{u}}
    {A B C : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op P)}
    (H : A ⟶ B) (K : B ⟶ C) (s : P.obj.signature.SortType) :
    (@CategoryStruct.comp
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op P))
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op P)).str.toCategoryStruct
      A B C H K).onSort s = H.onSort s ≫ K.onSort s := rfl

/-- Whole native arrow equality is reflected by the original carrier family;
component readouts are used as opaque equations on abstract endpoints. -/
private theorem polynomialModeStateSquare_iff_components
    {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {M N : LocallyFreePolynomialModels X T}
    (left right : M ⟶ N) (L R : LocallyFreePolynomialModels.CarrierMaps M N)
    (leftRead : ∀ s, left.onSort s = L s)
    (rightRead : ∀ s, HEq (right.onSort s) (R s)) :
    right = left ↔ ∀ s, L s = R s := by
  have rightEq (s) : right.onSort s = R s := eq_of_heq (rightRead s)
  constructor
  · intro same s
    exact (leftRead s).symm.trans
      ((congrArg (fun H : M ⟶ N => H.onSort s) same.symm).trans (rightEq s))
  · intro same
    apply LocallyFreePolynomialModels.Hom.ext
    funext s
    exact (rightEq s).trans ((same s).symm.trans (leftRead s).symm)


/-- Read a triple entirely in the stored category of one actual scheme row;
all intermediate objects stay in that row, without literal-model retyping. -/
private theorem polynomialModeActualRowTriple_onSort
    {X : Scheme.{u}} (P : PolynomialTheory.{u})
    {A B C D : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op P)}
    (H : A ⟶ B) (K : B ⟶ C) (L : C ⟶ D) (s : P.obj.signature.SortType) :
    (H ≫ K ≫ L).onSort s = H.onSort s ≫ K.onSort s ≫ L.onSort s := by
  rw [polynomialModeRow_comp_onSort (P := P),
    polynomialModeRow_comp_onSort (P := P)]

/-- A representative acts on arbitrary arrows of the actual row at its
original sort; both arrow endpoints retain their owning row-object types. -/
private theorem polynomialModeActualRowRepresentativeMap_onSort
    {X : Scheme.{u}} (P Q : PolynomialTheory.{u})
    (i : Interpretation P.obj Q.obj)
    {A B : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op Q)}
    (H : A ⟶ B) (s : P.obj.signature.SortType) :
    (((LocallyFreePolynomialModels.schemeRows.row (op X)).map
      (ObjectProperty.homMk (Theory.ofInterpretation i) : P ⟶ Q).op).toFunctor.map H).onSort s =
      H.onSort (i.onSort s) := rfl

/-- Read a whole original total left state with its own objects and category
still abstract; its source base is retained rather than rebuilt from a theory. -/
private theorem polynomialModeTotalLeftState_onSort
    {X : Scheme.{u}}
    {M N M' N' : SHIGURE.SemanticChanges.TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (d : SHIGURE.SemanticChanges.TotalComparisonData
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') M N M' N')
    (h : M ⟶ N) (s : M.base.obj.signature.SortType) :
    (d.leftState h).onSort s =
      h.fiber.onSort s ≫
        ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          h.base.op.toLoc).toFunctor.map d.target.stateIso.hom).onSort s ≫
        (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
          d.target.theoryIso.hom.op.toLoc h.base.op.toLoc).inv.toNatTrans.app N'.fiber).onSort s := by
  exact polynomialModeActualRowTriple_onSort M.base h.fiber
    ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      h.base.op.toLoc).toFunctor.map d.target.stateIso.hom)
    (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
      d.target.theoryIso.hom.op.toLoc h.base.op.toLoc).inv.toNatTrans.app N'.fiber) s

/-- The original ordinary compositor inverse is its actual Cat equality transport,
with the row and every theory endpoint still abstract. -/
private theorem polynomialModeOrdinaryKappa_inv_eq
    {I : Type*} [Category* I] (F : I ⥤ Cat.{u,u+1})
    {P Q V : I} (f : V ⟶ Q) (g : Q ⟶ P) :
    (F.toPseudoFunctor'.mapComp f.toLoc g.toLoc).inv =
      eqToHom (F.map_comp f g).symm := by
  rw [Functor.toPseudoFunctor'_mapComp]
  rfl

/-- Equality-induced functor transport after an arbitrary original native Hom
changes no carrier map. Equality elimination occurs before concrete models are supplied. -/
private theorem polynomialModeNativeFunctorTransportComp_heq
    {C : Cat.{u,u+1}} {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (F G : C ⟶ Cat.of (LocallyFreePolynomialModels X T)) (same : F = G)
    (B : C) {A A₁ : LocallyFreePolynomialModels X T}
    (H : A ⟶ A₁) (K : A₁ ⟶ F.toFunctor.obj B) (s : T.signature.SortType) :
    HEq ((H ≫ K ≫ (eqToHom same).toNatTrans.app B).onSort s) ((H ≫ K).onSort s) := by
  cases same
  simpa only [eqToHom_refl, Cat.Hom₂.id_app] using
    heq_of_eq (congrArg (fun k : A₁ ⟶ F.toFunctor.obj B => (H ≫ k).onSort s)
      (CategoryTheory.Category.comp_id K))

/-- The same actual row compositor after every original native Hom has no
carrier action, without a bounded model or component-equation input. -/
private theorem polynomialModeNativeRowCompositor_afterHom_heq
    {X : Scheme.{u}} (P Q V : PolynomialTheory.{u})
    (f : op V ⟶ op Q) (g : op Q ⟶ op P)
    (B : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op V))
    {A C : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op P)}
    (H : A ⟶ C)
    (K : C ⟶ (((LocallyFreePolynomialModels.schemeRows.row (op X)).map f).toFunctor ⋙
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).map g).toFunctor).obj B)
    (s : P.obj.signature.SortType) :
    HEq ((H ≫ K ≫ (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
      f.toLoc g.toLoc).inv.toNatTrans.app B)).onSort s) ((H ≫ K).onSort s) := by
  rw [polynomialModeOrdinaryKappa_inv_eq]
  exact polynomialModeNativeFunctorTransportComp_heq (X := X) (T := P.obj)
    ((LocallyFreePolynomialModels.schemeRows.row (op X)).map f ≫
      (LocallyFreePolynomialModels.schemeRows.row (op X)).map g)
    ((LocallyFreePolynomialModels.schemeRows.row (op X)).map (f ≫ g))
    ((LocallyFreePolynomialModels.schemeRows.row (op X)).map_comp f g).symm B H K s

/-- Read the complete left state on arbitrary original total objects, Hom and
endpoint data. The original compositor is removed at native Hom level before
any bounded wrapper is inserted. -/
private theorem polynomialModeNativeLeftState_heq
    {X : Scheme.{u}}
    {M N M' N' : SHIGURE.SemanticChanges.TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (d : SHIGURE.SemanticChanges.TotalComparisonData
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') M N M' N')
    (h : M ⟶ N) (s : M.base.obj.signature.SortType) :
    HEq ((d.leftState h).onSort s)
      (h.fiber.onSort s ≫
        ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          h.base.op.toLoc).toFunctor.map d.target.stateIso.hom).onSort s) := by
  have transport := polynomialModeNativeRowCompositor_afterHom_heq
    M.base N.base N'.base d.target.theoryIso.hom.op h.base.op N'.fiber
    h.fiber ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      h.base.op.toLoc).toFunctor.map d.target.stateIso.hom) s
  have composite := polynomialModeRow_comp_onSort (P := M.base) h.fiber
    ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      h.base.op.toLoc).toFunctor.map d.target.stateIso.hom) s
  exact transport.trans (heq_of_eq composite)


/-- Every original native right state followed by a native comparison arrow
retains its actual source, mapped target change, original compositor and forced
final transport. Every domain remains explicit before bounded endpoints are supplied. -/
private theorem polynomialModeNativeRightComposite_onSort
    {X : Scheme.{u}}
    {M N M' N' : SHIGURE.SemanticChanges.TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (d : SHIGURE.SemanticChanges.TotalComparisonData
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') M N M' N')
    (h : M' ⟶ N')
    {R : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op M.base)}
    (Q : (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      (d.source.theoryIso.hom ≫ h.base).op.toLoc).toFunctor.obj N'.fiber ⟶ R)
    (s : M.base.obj.signature.SortType) :
    ((d.rightState h ≫ Q).onSort s) =
      (d.source.stateIso.hom.onSort s ≫
        ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          d.source.theoryIso.hom.op.toLoc).toFunctor.map h.fiber).onSort s ≫
        (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
          h.base.op.toLoc d.source.theoryIso.hom.op.toLoc).inv.toNatTrans.app N'.fiber).onSort s) ≫
          Q.onSort s := by
  have inner := polynomialModeActualRowTriple_onSort M.base d.source.stateIso.hom
    ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      d.source.theoryIso.hom.op.toLoc).toFunctor.map h.fiber)
    (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
      h.base.op.toLoc d.source.theoryIso.hom.op.toLoc).inv.toNatTrans.app N'.fiber) s
  have outer := polynomialModeRow_comp_onSort (P := M.base) (d.rightState h) Q s
  exact outer.trans (congrArg (fun k => k ≫ Q.onSort s) inner)

/-- The original theory equality is read in its own actual row-object type,
with its forced sort equality retained and the native target model arbitrary. -/
private theorem polynomialModeActualRowEquality_onSort
    {X : Scheme.{u}} (P Q P' Q' : PolynomialTheory.{u})
    (i : Interpretation P.obj Q.obj) (b : Interpretation Q.obj Q'.obj)
    (a : Interpretation P.obj P'.obj) (j : Interpretation P'.obj Q'.obj)
    (q : Theory.ofInterpretation i ≫ Theory.ofInterpretation b =
      Theory.ofInterpretation a ≫ Theory.ofInterpretation j)
    (B : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op Q'))
    (s : P.obj.signature.SortType) (sortEq : b.onSort (i.onSort s) = j.onSort (a.onSort s)) :
    (eqToHom (congrArg
      (fun k : P ⟶ Q' =>
        (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          k.op.toLoc).toFunctor.obj B)
      (ObjectProperty.hom_ext _ q).symm)).onSort s =
      eqToHom (congrArg B.str.carrier sortEq.symm) := by
  exact LocallyFreePolynomialModels.theoryEquality_onSort i b a j q B s sortEq


/-- Pair the complete original native source/map prefix with its still-typed
compositor and final transport, before any bounded objects are substituted. -/
private theorem polynomialModeNativeRightPair_heq
    {X : Scheme.{u}}
    {M N M' N' : SHIGURE.SemanticChanges.TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (d : SHIGURE.SemanticChanges.TotalComparisonData
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') M N M' N')
    (h : M' ⟶ N')
    {R : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op M.base)}
    (Q : (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      (d.source.theoryIso.hom ≫ h.base).op.toLoc).toFunctor.obj N'.fiber ⟶ R)
    (s : M.base.obj.signature.SortType) :
    HEq ((d.rightState h ≫ Q).onSort s)
      ((d.source.stateIso.hom.onSort s ≫
        ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          d.source.theoryIso.hom.op.toLoc).toFunctor.map h.fiber).onSort s) ≫
        ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
          h.base.op.toLoc d.source.theoryIso.hom.op.toLoc).inv.toNatTrans.app N'.fiber).onSort s ≫
          Q.onSort s)) := by
  have state := polynomialModeNativeRightComposite_onSort d h Q s
  simpa only [Category.assoc] using heq_of_eq state

/-- Read the original compositor and quotient-theory transport together on an
arbitrary native target model. No completed carrier equality is an input. -/
private theorem polynomialModeNativeKappaEquality_onSort
    {X : Scheme.{u}} (P Q P' Q' : PolynomialTheory.{u})
    (i : Interpretation P.obj Q.obj) (b : Interpretation Q.obj Q'.obj)
    (a : Interpretation P.obj P'.obj) (j : Interpretation P'.obj Q'.obj)
    (q : Theory.ofInterpretation i ≫ Theory.ofInterpretation b =
      Theory.ofInterpretation a ≫ Theory.ofInterpretation j)
    (B : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op Q'))
    (s : P.obj.signature.SortType) (sortEq : b.onSort (i.onSort s) = j.onSort (a.onSort s)) :
    ((fun {p : Prop} (_ : p) => p)
      (let compositor := LocallyFreePolynomialModels.theoryCompositor_onSort a j B s
       let equality := polynomialModeActualRowEquality_onSort P Q P' Q' i b a j q B s sortEq
       let readout := congrArg₂ (fun f g => f ≫ g) compositor equality
       readout.trans (Category.id_comp _))) :=
  let compositor := LocallyFreePolynomialModels.theoryCompositor_onSort a j B s
  let equality := polynomialModeActualRowEquality_onSort P Q P' Q' i b a j q B s sortEq
  let readout := congrArg₂ (fun f g => f ≫ g) compositor equality
  readout.trans (Category.id_comp _)
/-- Equality transport after any actual row Hom preserves its heterogeneous
carrier readout. Object equality is eliminated before any native total data is supplied. -/
private theorem polynomialModeNativeObjectTransport_afterHom_heq
    {X : Scheme.{u}} (P : PolynomialTheory.{u})
    {A B C : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op P)}
    (same : B = C) (H : A ⟶ B) (s : P.obj.signature.SortType) :
    HEq ((H ≫ eqToHom same).onSort s) (H.onSort s) := by
  cases same
  exact heq_of_eq (congrArg (fun K : A ⟶ B => K.onSort s) (Category.comp_id H))

/-- Read every original native right state before its final theory-square
transport. The original compositor is removed by its existing native Hom readout. -/
private theorem polynomialModeNativeRightState_heq
    {X : Scheme.{u}}
    {M N M' N' : SHIGURE.SemanticChanges.TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (d : SHIGURE.SemanticChanges.TotalComparisonData
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') M N M' N')
    (H : M' ⟶ N') (s : M.base.obj.signature.SortType) :
    HEq ((d.rightState H).onSort s)
      (d.source.stateIso.hom.onSort s ≫
        ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          d.source.theoryIso.hom.op.toLoc).toFunctor.map H.fiber).onSort s) := by
  have transport := polynomialModeNativeRowCompositor_afterHom_heq
    M.base M'.base N'.base H.base.op d.source.theoryIso.hom.op N'.fiber
    d.source.stateIso.hom
    ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      d.source.theoryIso.hom.op.toLoc).toFunctor.map H.fiber) s
  have composite := polynomialModeRow_comp_onSort (P := M.base) d.source.stateIso.hom
    ((((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
      d.source.theoryIso.hom.op.toLoc).toFunctor.map H.fiber) s
  exact transport.trans (heq_of_eq composite)

/-- The original whole total objects, comparison data and Hom remain native inputs.
Only original representative equalities are eliminated in the proof; no object
or comparison is rebuilt. Q is generated internally from their original q. -/
private theorem polynomialModeNativeRightFused_heq
    {X : Scheme.{u}}
    {M N M' N' : SHIGURE.SemanticChanges.TotalCategory ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (d : SHIGURE.SemanticChanges.TotalComparisonData ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') M N M' N')
    (H : M' ⟶ N')
    (i : Interpretation M.base.obj N.base.obj) (b : Interpretation N.base.obj N'.base.obj)
    (a : Interpretation M.base.obj M'.base.obj) (j : Interpretation M'.base.obj N'.base.obj)
    (ha : (ObjectProperty.homMk (Theory.ofInterpretation a) : M.base ⟶ M'.base) = d.source.theoryIso.hom)
    (hb : (ObjectProperty.homMk (Theory.ofInterpretation b) : N.base ⟶ N'.base) = d.target.theoryIso.hom)
    (hj : (ObjectProperty.homMk (Theory.ofInterpretation j) : M'.base ⟶ N'.base) = H.base)
    (q : Theory.ofInterpretation i ≫ Theory.ofInterpretation b =
      Theory.ofInterpretation a ≫ Theory.ofInterpretation j)
    (s : M.base.obj.signature.SortType) (sortEq : b.onSort (i.onSort s) = j.onSort (a.onSort s)) :
  let qBase : (ObjectProperty.homMk (Theory.ofInterpretation i) : M.base ⟶ N.base) ≫
      d.target.theoryIso.hom = d.source.theoryIso.hom ≫ H.base :=
    (congrArg (fun k : N.base ⟶ N'.base =>
      (ObjectProperty.homMk (Theory.ofInterpretation i) : M.base ⟶ N.base) ≫ k) hb.symm).trans
        ((ObjectProperty.hom_ext _ q).trans (congrArg₂ (fun f g => f ≫ g) ha hj))
  let nativeTransport := eqToHom (congrArg
    (fun k : M.base ⟶ N'.base => (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map k.op.toLoc).toFunctor.obj N'.fiber) qBase.symm)
  let sourceShift := eqToHom (congrArg
    (fun k : M.base ⟶ M'.base => (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map k.op.toLoc).toFunctor.obj M'.fiber) ha.symm)
  let changeShift := eqToHom (congrArg
    (fun k : M'.base ⟶ N'.base => (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map k.op.toLoc).toFunctor.obj N'.fiber) hj.symm)
  let sourceCanonical := d.source.stateIso.hom ≫ sourceShift
  let changeCanonical := H.fiber ≫ changeShift
  HEq ((d.rightState H ≫ nativeTransport).onSort s)
    ((sourceCanonical.onSort s ≫ changeCanonical.onSort (a.onSort s)) ≫
      eqToHom (congrArg N'.fiber.str.carrier sortEq.symm)) :=
  let qBase : (ObjectProperty.homMk (Theory.ofInterpretation i) : M.base ⟶ N.base) ≫
      d.target.theoryIso.hom = d.source.theoryIso.hom ≫ H.base :=
    (congrArg (fun k : N.base ⟶ N'.base =>
      (ObjectProperty.homMk (Theory.ofInterpretation i) : M.base ⟶ N.base) ≫ k) hb.symm).trans
        ((ObjectProperty.hom_ext _ q).trans (congrArg₂ (fun f g => f ≫ g) ha hj))
  let nativeTransport := eqToHom (congrArg
    (fun k : M.base ⟶ N'.base => (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map k.op.toLoc).toFunctor.obj N'.fiber) qBase.symm)
  let sourceShift := eqToHom (congrArg
    (fun k : M.base ⟶ M'.base => (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map k.op.toLoc).toFunctor.obj M'.fiber) ha.symm)
  let changeShift := eqToHom (congrArg
    (fun k : M'.base ⟶ N'.base => (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map k.op.toLoc).toFunctor.obj N'.fiber) hj.symm)
  let sourceCanonical := d.source.stateIso.hom ≫ sourceShift
  let changeCanonical := H.fiber ≫ changeShift
  let native := polynomialModeNativeObjectTransport_afterHom_heq M.base
    (congrArg
      (fun k : M.base ⟶ N'.base =>
        (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor').map
          k.op.toLoc).toFunctor.obj N'.fiber) qBase.symm) (d.rightState H) s
  let right := polynomialModeNativeRightState_heq d H s
  let statement : Prop := HEq ((d.rightState H ≫ nativeTransport).onSort s)
    ((sourceCanonical.onSort s ≫ changeCanonical.onSort (a.onSort s)) ≫
      eqToHom (congrArg N'.fiber.str.carrier sortEq.symm))
  show statement from by
    rcases d with ⟨⟨α, sourceState⟩, ⟨β, targetState⟩⟩
    rcases α with ⟨αh, αi, αhi, αih⟩
    rcases β with ⟨βh, βi, βhi, βih⟩
    rcases H with ⟨hbase, hstate⟩
    change (ObjectProperty.homMk (Theory.ofInterpretation a) : M.base ⟶ M'.base) = αh at ha
    change (ObjectProperty.homMk (Theory.ofInterpretation b) : N.base ⟶ N'.base) = βh at hb
    change (ObjectProperty.homMk (Theory.ofInterpretation j) : M'.base ⟶ N'.base) = hbase at hj
    subst αh
    subst βh
    subst hbase
    simp only [statement, nativeTransport, sourceCanonical, changeCanonical,
      sourceShift, changeShift, eqToHom_refl, Category.comp_id] at native right ⊢
    have mapped := polynomialModeActualRowRepresentativeMap_onSort M.base M'.base a hstate s
    have components := congrArg (fun k => sourceState.hom.onSort s ≫ k) mapped
    have rawTransport := CategoryTheory.comp_eqToHom_heq
      (sourceState.hom.onSort s ≫ hstate.onSort (a.onSort s))
      (congrArg N'.fiber.str.carrier sortEq.symm)
    exact (native.trans right).trans ((heq_of_eq components).trans rawTransport.symm)

section WholeModeComparisons

open SHIGURE.SemanticChanges

variable {X : Scheme.{u}} {S T S' T' : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
  [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  {d' : SheafPolynomialDegreeBounds S'.signature} {e' : SheafPolynomialDegreeBounds T'.signature}

/-- An original bounded model is an object of the actual theory/scheme mode
total category through the already existing full bounded embedding. -/
def boundedModeObject (A : SheafPolynomialModel X S m d) :
    TotalCategory ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') :=
  ⟨⟨S, inferInstance, inferInstance⟩, LocallyFreePolynomialModels.ofBounded A⟩

/-- Every original interpreted H is the same actual total-mode change,
including its original theory quotient arrow and all raw sheaf components. -/
def boundedModeChange (i : Interpretation S T)
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialChange i A B) : boundedModeObject A ⟶ boundedModeObject B :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i),
    LocallyFreePolynomialModels.boundedChangeHomEquiv i A B H⟩

/-- Retargeting an original endpoint along its representative equality is
an equivalence on the whole state isomorphism, including its inverse. -/
def boundedModeEndpointStateEquiv (a : Interpretation S S') (α : S ≅ S')
    (ha : Theory.ofInterpretation a = α.hom)
    (A : SheafPolynomialModel X S m d) (A' : SheafPolynomialModel X S' m' d') :
    SheafPolynomialEndpointIso a A A' ≃
      (LocallyFreePolynomialModels.ofBounded A ≅
        (LocallyFreePolynomialModels.PolynomialTheory.modelPullback
          (ObjectProperty.homMk α.hom :
            (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
              ⟨S', inferInstance, inferInstance⟩)).obj
          (LocallyFreePolynomialModels.ofBounded A')) := by
  let transport := eqToIso (congrArg (fun f : S ⟶ S' =>
    (LocallyFreePolynomialModels.PolynomialTheory.modelPullback
      (ObjectProperty.homMk f : (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
        ⟨S', inferInstance, inferInstance⟩)).obj (LocallyFreePolynomialModels.ofBounded A')) ha)
  exact (endpointModeIsoEquiv a A A').trans {
    toFun := fun e => e ≪≫ transport
    invFun := fun e => e ≪≫ transport.symm
    left_inv := fun e => by simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    right_inv := fun e => by simp only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl] }

/-- In canonical representative form the original endpoint transport keeps
the whole original sheaf-isomorphism component, independently of other endpoints. -/
private theorem boundedModeEndpointStateEquiv_representative_hom_onSort
    {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    (a : Interpretation S T) (A : SheafPolynomialModel X S m d)
    (B : SheafPolynomialModel X T n e) (inverse : T ⟶ S)
    (hom_inv : Theory.ofInterpretation a ≫ inverse = 𝟙 S)
    (inv_hom : inverse ≫ Theory.ofInterpretation a = 𝟙 T)
    (c : SheafPolynomialEndpointIso a A B) (s : S.signature.SortType) :
    (boundedModeEndpointStateEquiv a
      (⟨Theory.ofInterpretation a, inverse, hom_inv, inv_hom⟩ : S ≅ T) rfl A B c).hom.onSort s =
      (c.onSort s).hom := by
  simpa only [boundedModeEndpointStateEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    eqToIso_refl, Iso.trans_refl] using endpointModeIsoEquiv_hom_onSort a A B c s

/-- Independent original α and sheaf endpoint data yield the actual whole
mode endpoint iso, with the original representative equality transport. -/
def boundedModeEndpoint (a : Interpretation S S') (α : S ≅ S')
    (ha : Theory.ofInterpretation a = α.hom)
    (A : SheafPolynomialModel X S m d) (A' : SheafPolynomialModel X S' m' d')
    (c : SheafPolynomialEndpointIso a A A') :
    TotalEndpointIso ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (boundedModeObject A) (boundedModeObject A') where
  theoryIso := ObjectProperty.isoMk _ α
  stateIso := boundedModeEndpointStateEquiv a α ha A A' c

variable {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
  {A' : SheafPolynomialModel X S' m' d'} {B' : SheafPolynomialModel X T' n' e'}
  {a : Interpretation S S'} {b : Interpretation T T'}
  {i : Interpretation S T} {j : Interpretation S' T'}
  (α : S ≅ S') (β : T ≅ T')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)

/-- The independent original endpoint pair is the actual mode's original
four-isomorphism data; α, β and both inverse carrier maps are retained. -/
def boundedModeComparisonData
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B') :
    TotalComparisonData ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (boundedModeObject A) (boundedModeObject B) (boundedModeObject A') (boundedModeObject B') :=
  ⟨boundedModeEndpoint a α ha A A' c.1, boundedModeEndpoint b β hb B B' c.2⟩

/-- Read the original theory square after the original representative equalities
have been eliminated; inverse fields come from the original endpoint isomorphisms. -/
private theorem boundedModeComparison_transport_onSort
    {X : Scheme.{u}} {S T S' T' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
    {n' : T'.signature.SortType → ℕ} {e' : SheafPolynomialDegreeBounds T'.signature}
    {B' : SheafPolynomialModel X T' n' e'}
    {a : Interpretation S S'} {b : Interpretation T T'}
    {i : Interpretation S T} {j : Interpretation S' T'}
    (αi : S' ⟶ S) (βi : T' ⟶ T)
    (αhi : Theory.ofInterpretation a ≫ αi = 𝟙 S)
    (αih : αi ≫ Theory.ofInterpretation a = 𝟙 S')
    (βhi : Theory.ofInterpretation b ≫ βi = 𝟙 T)
    (βih : βi ≫ Theory.ofInterpretation b = 𝟙 T')
    (q : Theory.ofInterpretation i ≫ Theory.ofInterpretation b =
      Theory.ofInterpretation a ≫ Theory.ofInterpretation j)
    (s : S.signature.SortType) :
    (eqToHom (congrArg
      (fun k : (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
          ⟨T', inferInstance, inferInstance⟩ =>
        (LocallyFreePolynomialModels.PolynomialTheory.modelPullback (X := X) k).obj
          (LocallyFreePolynomialModels.ofBounded B'))
      (ObjectProperty.hom_ext _ q.symm))).onSort s =
      eqToHom (congrArg B'.str.carrier
        (polynomialComparisonSortEq
          (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
          (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s).symm) := by
  exact LocallyFreePolynomialModels.theoryEquality_onSort i b a j q
    (LocallyFreePolynomialModels.ofBounded B') s
    (polynomialComparisonSortEq
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s)

/-- The original left state reads every raw source change and target endpoint
in the canonical representative form of the original independent theory isos. -/
private theorem boundedModeComparison_leftState_onSort
    {X : Scheme.{u}} {S T S' T' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {d' : SheafPolynomialDegreeBounds S'.signature} {e' : SheafPolynomialDegreeBounds T'.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    {A' : SheafPolynomialModel X S' m' d'} {B' : SheafPolynomialModel X T' n' e'}
    {a : Interpretation S S'} {b : Interpretation T T'}
    {i : Interpretation S T}
    (αi : S' ⟶ S) (βi : T' ⟶ T)
    (αhi : Theory.ofInterpretation a ≫ αi = 𝟙 S)
    (αih : αi ≫ Theory.ofInterpretation a = 𝟙 S')
    (βhi : Theory.ofInterpretation b ≫ βi = 𝟙 T)
    (βih : βi ≫ Theory.ofInterpretation b = 𝟙 T')
    (H : SheafPolynomialChange i A B)
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    (s : S.signature.SortType) :
      ((boundedModeComparisonData
        (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
        (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl c).leftState
          (boundedModeChange i A B H)).onSort s =
        H.onSort s ≫ (c.2.onSort (i.onSort s)).hom := by
  have native := polynomialModeNativeLeftState_heq
    (boundedModeComparisonData
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl c)
    (boundedModeChange i A B H) s
  have source := congrFun
    (LocallyFreePolynomialModels.boundedChangeHomEquiv_onSort i A B H) s
  have mapped := polynomialModeActualRowRepresentativeMap_onSort
    (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory)
    (⟨T, inferInstance, inferInstance⟩ : PolynomialTheory) i
    (boundedModeEndpoint b
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl B B' c.2).stateIso.hom s
  have endpoint := boundedModeEndpointStateEquiv_representative_hom_onSort
    b B B' βi βhi βih c.2 (i.onSort s)
  have components := congrArg₂ (fun f g => f ≫ g) source (mapped.trans endpoint)
  exact eq_of_heq (native.trans (heq_of_eq components))

/-- The original right state retains its complete original change and forced
sort transport in the same canonical representative form. -/
private theorem boundedModeComparison_rightState_onSort
    {X : Scheme.{u}} {S T S' T' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {d' : SheafPolynomialDegreeBounds S'.signature} {e' : SheafPolynomialDegreeBounds T'.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    {A' : SheafPolynomialModel X S' m' d'} {B' : SheafPolynomialModel X T' n' e'}
    {a : Interpretation S S'} {b : Interpretation T T'}
    {i : Interpretation S T} {j : Interpretation S' T'}
    (αi : S' ⟶ S) (βi : T' ⟶ T)
    (αhi : Theory.ofInterpretation a ≫ αi = 𝟙 S)
    (αih : αi ≫ Theory.ofInterpretation a = 𝟙 S')
    (βhi : Theory.ofInterpretation b ≫ βi = 𝟙 T)
    (βih : βi ≫ Theory.ofInterpretation b = 𝟙 T')
    (K : SheafPolynomialChange j A' B')
    (q : Theory.ofInterpretation i ≫ Theory.ofInterpretation b =
      Theory.ofInterpretation a ≫ Theory.ofInterpretation j)
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    (s : S.signature.SortType) :
    ((fun {p : Prop} (_ : p) => p)
      (let native := polynomialModeNativeRightFused_heq
         (boundedModeComparisonData
           (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
           (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl c)
         (boundedModeChange j A' B' K) i b a j rfl rfl rfl q s (polynomialComparisonSortEq
           (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
           (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s)
       let endpointRaw := boundedModeEndpointStateEquiv_representative_hom_onSort
         a A A' αi αhi αih c.1 s
       let endpoint := (show ((boundedModeEndpoint a
           (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S') rfl A A' c.1).stateIso.hom ≫ 𝟙 _).onSort s = (c.1.onSort s).hom from by
         simpa only [Category.comp_id] using endpointRaw)
       let targetRaw := congrFun
         (LocallyFreePolynomialModels.boundedChangeHomEquiv_onSort j A' B' K) (a.onSort s)
       let target := (show ((boundedModeChange j A' B' K).fiber ≫ 𝟙 _).onSort (a.onSort s) =
           K.onSort (a.onSort s) from by
         simpa only [Category.comp_id] using targetRaw)
       let casts :
           eqToHom (congrArg ((boundedModeObject B').fiber).str.carrier (polynomialComparisonSortEq
           (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
           (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s).symm) =
           eqToHom (congrArg B'.str.carrier (polynomialComparisonSortEq
           (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
           (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s).symm) := rfl
       let components := congrArg₂ (fun f g => f ≫ g)
         (congrArg₂ (fun f g => f ≫ g) endpoint target) casts
       native.trans (heq_of_eq components))) :=
  let native := polynomialModeNativeRightFused_heq
    (boundedModeComparisonData
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl c)
    (boundedModeChange j A' B' K) i b a j rfl rfl rfl q s (polynomialComparisonSortEq
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s)
  let endpointRaw := boundedModeEndpointStateEquiv_representative_hom_onSort
    a A A' αi αhi αih c.1 s
  let endpoint := (show ((boundedModeEndpoint a
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S') rfl A A' c.1).stateIso.hom ≫ 𝟙 _).onSort s = (c.1.onSort s).hom from by
    simpa only [Category.comp_id] using endpointRaw)
  let targetRaw := congrFun
    (LocallyFreePolynomialModels.boundedChangeHomEquiv_onSort j A' B' K) (a.onSort s)
  let target := (show ((boundedModeChange j A' B' K).fiber ≫ 𝟙 _).onSort (a.onSort s) =
      K.onSort (a.onSort s) from by
    simpa only [Category.comp_id] using targetRaw)
  let casts :
      eqToHom (congrArg ((boundedModeObject B').fiber).str.carrier (polynomialComparisonSortEq
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s).symm) =
      eqToHom (congrArg B'.str.carrier (polynomialComparisonSortEq
      (⟨Theory.ofInterpretation a, αi, αhi, αih⟩ : S ≅ S')
      (⟨Theory.ofInterpretation b, βi, βhi, βih⟩ : T ≅ T') rfl rfl q s).symm) := rfl
  let components := congrArg₂ (fun f g => f ≫ g)
    (congrArg₂ (fun f g => f ≫ g) endpoint target) casts
  native.trans (heq_of_eq components)

/-- This is the exact normalization goal for general changing-theory mode
comparisons. It retains both original κ transports and the original q. -/
theorem boundedModeComparison_stateSquare_iff
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B') :
    (boundedModeComparisonData α β ha hb c).StateSquare
        (boundedModeChange i A B H) (boundedModeChange j A' B' K)
        (ObjectProperty.hom_ext _ q) ↔
      SheafPolynomialRawComparisonSquare α β ha hb H K q c := by
  rcases α with ⟨αh, αi, αhi, αih⟩
  rcases β with ⟨βh, βi, βhi, βih⟩
  change Theory.ofInterpretation a = αh at ha
  change Theory.ofInterpretation b = βh at hb
  subst αh
  subst βh
  have normalized := polynomialModeStateSquare_iff_components
    (X := X) (T := S) _ _ _ _
    (boundedModeComparison_leftState_onSort
      (αi := αi) (βi := βi) (αhi := αhi) (αih := αih) (βhi := βhi) (βih := βih) (H := H) c)
    (boundedModeComparison_rightState_onSort
      (αi := αi) (βi := βi) (αhi := αhi) (αih := αih) (βhi := βhi) (βih := βih) (K := K) (q := q) c)
  exact normalized

end WholeModeComparisons

end SHIGURE.PolynomialRealizations
