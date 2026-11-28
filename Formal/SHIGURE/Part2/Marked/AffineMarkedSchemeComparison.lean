import Formal.SHIGURE.Part2.Marked.MarkedRealizations
import Formal.SHIGURE.Part2.Marked.ChartRingRepresentation
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections

/-! # Affine marked realizations and their actual sheaf charts

The affine-to-scheme comparison retains the original surjective marking
maps on actual module sheaves. Coordinate normalization along a carrier
basis preserves the original primitive operations and all written Laws.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- On a spectrum the original named free sheaf is the associated sheaf
of the standard finite free coefficient module. -/
def freeModuleSheafAffineIso (R : CommRingCat.{u}) (m : ℕ) :
    freeModuleSheaf (Spec R) m ≅ tilde (ModuleCat.of R (Fin m → R)) :=
  SchemeDescent.freeModuleSheafAffineIso R m

/-- The associated-sheaf coproduct comparison retains each original
coefficient generator as the corresponding free-sheaf summand. -/
private theorem tildeFinsupp_ιFree (R : CommRingCat.{u}) (m : ℕ)
    (a : ULift.{u} (Fin m)) :
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle a) :
      ModuleCat.of R R ⟶ ModuleCat.of R (ULift.{u} (Fin m) →₀ R)) ≫
      (tildeFinsupp (R := R) (ULift.{u} (Fin m))).hom =
        SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) a := by
  let H : IsColimit ((tilde.functor R).mapCocone
      (ModuleCat.finsuppCocone R R (ULift.{u} (Fin m)))) :=
    isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R (ULift.{u} (Fin m)))
  let e : (Discrete.functor (fun _ : ULift.{u} (Fin m) => ModuleCat.of R R)) ⋙ tilde.functor R ≅
      Discrete.functor (fun _ => SheafOfModules.unit (Spec R).ringCatSheaf) :=
    Discrete.natIso (fun _ => tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm _).symm H) (coproductIsCoproduct _) (Discrete.mk a)
  simpa [e, ModuleCat.finsuppCocone, SheafOfModules.ιFree, tildeSelf] using h

/-- The affine free-source comparison preserves the actual named
generators, as maps from the structure sheaf into the free source. -/
theorem freeModuleSheafAffineIso_ιFree (R : CommRingCat.{u}) (m : ℕ) (a : Fin m) :
    SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m)) ≫
        (freeModuleSheafAffineIso R m).hom =
      tilde.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R (Fin m → R) (Pi.single a 1))) := by
  classical
  rw [← tildeFinsupp_ιFree R m (⟨a⟩ : ULift.{u} (Fin m))]
  simp only [freeModuleSheafAffineIso, SchemeDescent.freeModuleSheafAffineIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  change (tilde.functor R).map (ModuleCat.ofHom (Finsupp.lsingle (⟨a⟩ : ULift.{u} (Fin m)))) ≫ _ =
    (tilde.functor R).map _
  rw [← Functor.map_comp]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  funext b
  change Finsupp.single (⟨a⟩ : ULift.{u} (Fin m)) (r : R) (⟨b⟩ : ULift.{u} (Fin m)) =
    (r : R) * ((Pi.single a (1 : R) : Fin m → R) b)
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Selection of actual named free-sheaf columns is transported to the
same coefficient linear-combination map by the affine source comparison. -/
theorem freeModuleSheafAffineIso_freeMap (R : CommRingCat.{u}) {m n : ℕ}
    (j : Fin n → Fin m) :
    SheafOfModules.freeMap (R := (Spec R).ringCatSheaf)
        (fun a : ULift.{u} (Fin n) => (⟨j a.down⟩ : ULift.{u} (Fin m))) ≫
        (freeModuleSheafAffineIso R m).hom =
      (freeModuleSheafAffineIso R n).hom ≫
        tilde.map (ModuleCat.ofHom (Fintype.linearCombination R (fun a => Pi.single (j a) 1))) := by
  classical
  apply Sigma.hom_ext
  rintro ⟨a⟩
  change SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin n)) ≫ _ =
    SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin n)) ≫ _
  rw [← Category.assoc, SheafOfModules.ιFree_freeMap (R := (Spec R).ringCatSheaf), freeModuleSheafAffineIso_ιFree,
    ← Category.assoc, freeModuleSheafAffineIso_ιFree]
  change (tilde.functor R).map _ = (tilde.functor R).map _ ≫ (tilde.functor R).map _
  rw [← Functor.map_comp]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (r : R) • (Pi.single (j a) (1 : R) : Fin m → R) =
    Fintype.linearCombination R (fun a => (Pi.single (j a) (1 : R) : Fin m → R))
      ((r : R) • (Pi.single a (1 : R) : Fin n → R))
  rw [map_smul, Fintype.linearCombination_apply_single, one_smul]

/-- The affine-to-scheme comparison carries an actual surjective marking
to the original named free sheaf on the coefficient spectrum. -/
def affineMarkedToScheme {R : Type u} [CommRing R] {c : k →+* R}
    (A : AffineMarkedRealization P generators rank c) :
    SchemeMarkedRealization P generators rank (Spec.map (CommRingCat.ofHom c)) := by
  let B : SchemeRealization P rank (Spec.map (CommRingCat.ofHom c)) :=
    (affineSchemeRealizationFunctor (R := CommRingCat.of R) P rank c).obj A.val.realization
  let marking (s : sig.SortType) : freeModuleSheaf (Spec (CommRingCat.of R)) (generators s) ⟶
      B.obj.carrier s :=
    (freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫
      (tilde.functor (CommRingCat.of R)).map
        (ModuleCat.ofHom (A.val.marking s) :
          ModuleCat.of R (Fin (generators s) → R) ⟶ A.val.realization.obj.carrier s)
  refine ⟨{ realization := B, marking := marking }, fun s => ?_⟩
  obtain ⟨t, ht⟩ := affineMarking_split P generators rank A s
  let q : ModuleCat.of R (Fin (generators s) → R) ⟶ A.val.realization.obj.carrier s :=
    ModuleCat.ofHom (A.val.marking s)
  let t' : A.val.realization.obj.carrier s ⟶ ModuleCat.of R (Fin (generators s) → R) :=
    ModuleCat.ofHom t
  have hsplit : t' ≫ q = 𝟙 _ := by
    apply ModuleCat.hom_ext
    exact ht
  let T := tilde.functor (CommRingCat.of R)
  letI : IsSplitEpi (T.map q) := ⟨⟨⟨T.map t', by rw [← T.map_comp, hsplit, T.map_id]⟩⟩⟩
  change Epi ((freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫ T.map q)
  infer_instance

section AffineNormalization

variable {R : Type u} [CommRing R] [Algebra k R]

/-- Coordinate normalization of an actual marked affine realization along
specified carrier bases retains the original primitive operations. -/
def basisNormalizedAffineData
    (A : AffineMarkedRealization P generators rank (algebraMap k R))
    (basis : ∀ s, Basis (Fin (rank s)) R (A.val.realization.obj.carrier s)) :
    FreeMarkedData (sig := sig) R generators rank where
  realization :=
    { carrier := fun s => ModuleCat.of R (Fin (rank s) → R)
      total := fun f => (basis _).equivFun.toLinearMap.compMultilinearMap
        ((A.val.realization.obj.total f).compLinearMap
          (fun i => (basis i.1).equivFun.symm.toLinearMap))
      quantity := fun q => (basis _).equivFun.toLinearMap.compMultilinearMap
        ((A.val.realization.obj.quantity q).compLinearMap
          (fun i => (basis i.1).equivFun.symm.toLinearMap)) }
  carrier_eq _ := rfl
  marking s := (basis s).equivFun.toLinearMap.comp (A.val.marking s)

/-- The normalized coordinates recover the actual original tensor
structure through the specified carrier bases. -/
def basisNormalizedAffineIso
    (A : AffineMarkedRealization P generators rank (algebraMap k R))
    (basis : ∀ s, Basis (Fin (rank s)) R (A.val.realization.obj.carrier s)) :
    (basisNormalizedAffineData P generators rank A basis).realization ≅ A.val.realization.obj :=
  TensorRealization.structureIsoOfCarrierEquiv
    { onSort := fun s => (basis s).equivFun.symm.toLinearMap
      preservesTotal := fun _ _ => (basis _).equivFun.symm_apply_apply _
      preservesQuantity := fun _ _ => (basis _).equivFun.symm_apply_apply _ }
    (fun s => (basis s).equivFun.symm) (fun _ => rfl)

/-- A basis selected from the actual named marking produces a point of
the unchanged Law-quotient chart. The original Laws are transported
through the carrier isomorphism, rather than imposed as extra input. -/
def basisNormalizedAffineMarked
    (I : ChartIndex (sig := sig) generators rank)
    (A : AffineMarkedRealization P generators rank (algebraMap k R))
    (basis : ∀ s, Basis (Fin (rank s)) R (A.val.realization.obj.carrier s))
    (selected : ∀ s a, A.val.marking s (Pi.single (I s a) 1) = basis s a) :
    NormalizedMarkedFreeRealization (R := R) k I P := by
  let D := basisNormalizedAffineData P generators rank A basis
  have hD : affineProperty P rank (algebraMap k R) D.realization :=
    (affineProperty_iff_of_iso P rank (algebraMap k R)
      (basisNormalizedAffineIso P generators rank A basis)).mpr A.val.realization.property
  refine ⟨D, ?_, hD.2.2⟩
  intro s a
  simp only [D, basisNormalizedAffineData, FreeMarkedData.carrierBasis,
    FreeMarkedData.carrierEquiv, Basis.map_apply]
  change (basis s).equivFun (A.val.marking s (Pi.single (I s a) 1)) = freeBasis rank R s a
  rw [selected]
  ext b
  simp only [Basis.equivFun_self, freeBasis_apply, Pi.single_apply, eq_comm]

omit [Finite sig.SortType] in
/-- Coordinate normalization preserves every original named marking,
through the actual structure comparison. -/
theorem basisNormalizedAffineIso_marking
    (A : AffineMarkedRealization P generators rank (algebraMap k R))
    (basis : ∀ s, Basis (Fin (rank s)) R (A.val.realization.obj.carrier s)) (s : sig.SortType) :
    ((basisNormalizedAffineIso P generators rank A basis).hom.onSort s).comp
      ((basisNormalizedAffineData P generators rank A basis).marking s) = A.val.marking s := by
  apply LinearMap.ext
  intro x
  exact (basis s).equivFun.symm_apply_apply _

omit [Finite sig.SortType] in
/-- Every actual affine marked object with the indicated selected basis
is obtained from a point of the original Law-quotient chart, through a
marking-preserving isomorphism on the actual carrier modules. -/
theorem exists_chartPoint_of_selected_basis
    (I : ChartIndex (sig := sig) generators rank)
    (A : AffineMarkedRealization P generators rank (algebraMap k R))
    (basis : ∀ s, Basis (Fin (rank s)) R (A.val.realization.obj.carrier s))
    (selected : ∀ s a, A.val.marking s (Pi.single (I s a) 1) = basis s a) :
    ∃ f : ChartRing rank I P →ₐ[k] R,
      ∃ e : (realizationOfChartHom k I P f).val.realization ≅ A.val.realization.obj,
        ∀ s x, e.hom.onSort s ((realizationOfChartHom k I P f).val.marking s x) = A.val.marking s x := by
  let D := basisNormalizedAffineMarked P generators rank I A basis selected
  refine ⟨(chartPointEquiv (R := R) k I P).symm D, ?_⟩
  have recovered : realizationOfChartHom k I P ((chartPointEquiv (R := R) k I P).symm D) = D :=
    (chartPointEquiv (R := R) k I P).apply_symm_apply D
  rw [recovered]
  exact ⟨basisNormalizedAffineIso P generators rank A basis,
    fun s x => LinearMap.congr_fun (basisNormalizedAffineIso_marking P generators rank A basis s) x⟩

end AffineNormalization

end
end SHIGURE.RealizationFamilies.Marked
