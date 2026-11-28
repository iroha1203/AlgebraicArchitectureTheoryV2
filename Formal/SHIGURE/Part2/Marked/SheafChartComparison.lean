import Formal.SHIGURE.Part2.Marked.AffineMarkedSchemeComparison
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Formal.SHIGURE.Part2.MinimalScheme.PullbackEpiLocus
import Formal.SHIGURE.Part2.MinimalScheme.AffineComparison
import Formal.SHIGURE.Part2.MinimalScheme.FiniteLocallyFreeIsomorphism
import Formal.SHIGURE.Part2.MinimalScheme.SelectedColumns
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finset.Sort

/-! # Actual free sheaves and the basis-column locus

The comparisons supporting Construction 6.4 use the original free sheaves,
actual open sections and actual stalk maps. The invertibility locus is
constructed from finite-target stalk epimorphy and the prescribed ranks.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped Matrix

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The actual finite free sheaf is also the finite product of the unit
sheaf, retaining each originally named generator. -/
def freeModuleSheafProductIso (X : Scheme.{u}) (m : ℕ) :
    freeModuleSheaf X m ≅ ∏ᶜ (fun _ : ULift.{u} (Fin m) =>
      SheafOfModules.unit X.ringCatSheaf) := SchemeDescent.freeSheafProductIso X m

/-- The original selected free generator pairs with its matching coordinate. -/
theorem freeModuleSheafProductIso_ι_π (X : Scheme.{u}) (m : ℕ)
    (a b : ULift.{u} (Fin m)) :
    SheafOfModules.ιFree (R := X.ringCatSheaf) a ≫ (freeModuleSheafProductIso X m).hom ≫
      Pi.π (fun _ : ULift.{u} (Fin m) => SheafOfModules.unit X.ringCatSheaf) b =
        if a = b then 𝟙 _ else 0 := SchemeDescent.freeSheafProductIso_ι_π X m a b

/-- Actual sections of the named finite free source use the generic
finite-product comparison, on every open of the test scheme. -/
def freeModuleSheafSectionsEquiv (X : Scheme.{u}) (U : X.Opens) (m : ℕ) :
    (freeModuleSheaf X m).val.obj (.op U) ≃ₗ[Γ(X, U)] (Fin m → Γ(X, U)) :=
  SchemeDescent.freeModuleSheafSectionsEquiv X U m

/-- The actual named generators have exactly their standard section coordinates. -/
theorem freeModuleSheafSectionsEquiv_ιFree (X : Scheme.{u}) (U : X.Opens) (m : ℕ)
    (a : Fin m) (r : Γ(X, U)) :
    freeModuleSheafSectionsEquiv X U m
      ((SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨a⟩ : ULift.{u} (Fin m))).val.app (.op U) r) =
        Pi.single a r := SchemeDescent.freeModuleSheafSectionsEquiv_ιFree X U m a r

omit [Finite sig.SortType] in
/-- The selected-column map retains the original generator names on sections. -/
theorem freeModuleSheafSectionsEquiv_selectedGeneratorMap (X : Scheme.{u}) (U : X.Opens)
    (I : ChartIndex (sig := sig) generators rank) (s : sig.SortType) (a : Fin (rank s)) :
    freeModuleSheafSectionsEquiv X U (generators s)
      ((selectedGeneratorMap generators rank I s).val.app (.op U)
        ((freeModuleSheafSectionsEquiv X U (rank s)).symm (Pi.single a 1))) =
      Pi.single (I s a) 1 :=
  SchemeDescent.freeModuleSheafSectionsEquiv_freeMap X U (fun a => I s a) a

/-- API for the chart basis condition: arbitrary pullback of the named
finite free sheaf is canonically free on the same named generators. -/
def freeSheafPullbackIso {X Y : Scheme.{u}} (f : Y ⟶ X) (m : ℕ) :
    (Scheme.Modules.pullback f).obj (freeModuleSheaf X m) ≅ freeModuleSheaf Y m :=
  SchemeDescent.freeModuleSheafPullbackIso f m

omit [Finite sig.SortType] in
/-- The canonical free-sheaf comparison preserves the original selected
column maps under arbitrary scheme pullback. -/
theorem freeSheafPullbackIso_selectedGeneratorMap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    (Scheme.Modules.pullback f).map (selectedGeneratorMap generators rank I s) ≫
        (freeSheafPullbackIso f (generators s)).hom =
      (freeSheafPullbackIso f (rank s)).hom ≫ selectedGeneratorMap generators rank I s := by
  letI : (TopologicalSpace.Opens.map f.base).Final := ⟨fun U => by
    let T : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
      StructuredArrow.mk (homOfLE (show U ≤ f ⁻¹ᵁ (⊤ : X.Opens) from by simp))
    exact isConnected_of_isTerminal (StructuredArrow U (TopologicalSpace.Opens.map f.base)) (x := T)
      { lift := fun A => StructuredArrow.homMk (homOfLE le_top)
        uniq := fun A m _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _) }⟩
  exact SheafOfModules.pullbackObjFreeIso_hom_naturality f.toRingCatSheafHom
    (fun a : ULift.{u} (Fin (rank s)) => (⟨I s a.down⟩ : ULift.{u} (Fin (generators s))))

omit [Finite sig.SortType] in
/-- Pullback retains the actual selected marking map, using the canonical
free-sheaf comparison on its source. -/
theorem schemeMarkedPullback_selectedColumns {X Y : Scheme.{u}} (f : Y ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k)) (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    selectedGeneratorMap generators rank I s ≫
        ((schemeMarkedPullback P generators rank f b).obj A).obj.marking s =
      (freeSheafPullbackIso f (rank s)).inv ≫
        (Scheme.Modules.pullback f).map
          (selectedGeneratorMap generators rank I s ≫ A.obj.marking s) := by
  change selectedGeneratorMap generators rank I s ≫
      ((freeSheafPullbackIso f (generators s)).inv ≫
        (Scheme.Modules.pullback f).map (A.obj.marking s)) = _
  rw [Functor.map_comp]
  have h := freeSheafPullbackIso_selectedGeneratorMap generators rank f I s
  have hi : selectedGeneratorMap generators rank I s ≫
      (freeSheafPullbackIso f (generators s)).inv =
      (freeSheafPullbackIso f (rank s)).inv ≫
        (Scheme.Modules.pullback f).map (selectedGeneratorMap generators rank I s) := by
    apply (cancel_mono (freeSheafPullbackIso f (generators s)).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hi, Category.assoc]

/-- API for the chart basis condition: the actual free sheaf has rank `m`
on an arbitrary scheme, including the empty scheme and rank zero. -/
theorem freeModuleSheaf_finiteLocallyFreeOfRank (X : Scheme.{u}) (m : ℕ) :
    IsFiniteLocallyFreeOfRank (freeModuleSheaf X m) m := by
  let R := Γ(X, ⊤)
  let N : ModuleCat.{u} R := ModuleCat.of R (ULift.{u} (Fin m) →₀ R)
  have hN : IsFiniteLocallyFreeOfRank ((tilde.functor R).obj N) m := by
    apply (affineTilde_finiteLocallyFreeOfRank_iff N m).mpr
    refine ⟨CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
      ⟨inferInstance, inferInstance⟩, fun p => ?_⟩
    letI : Nontrivial R := p.nontrivial
    change Module.rankAtStalk (R := R) (ULift.{u} (Fin m) →₀ R) p = m
    simp [Module.rankAtStalk_eq_finrank_of_free]
  have hFree : IsFiniteLocallyFreeOfRank (freeModuleSheaf (Spec R) m) m :=
    hN.ofIso (tildeFinsupp _)
  exact hFree.pullback.ofIso (freeSheafPullbackIso X.toSpecΓ m)

/-- An affine quasi-coherent sheaf is the associated sheaf of its actual
open sections, using the canonical affine section comparison. -/
def affineActualSectionsIso {X : Scheme.{u}} (U : X.affineOpens)
    (M : X.Modules) (hM : IsQuasiCoherentModule M) :
    tilde (M.val.obj (.op U.1)) ≅ M.restrict U.property.fromSpec := by
  letI : IsIso (M.restrict U.property.fromSpec).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr (hM U)
  exact (tilde.functor Γ(X, U.1)).mapIso (affineModuleSectionsIso U.property M).symm ≪≫
    asIso (M.restrict U.property.fromSpec).fromTildeΓ

/-- The affine actual-section presentation is natural in the original
sheaf morphism, so it preserves the selected-column calculation. -/
theorem affineActualSectionsIso_naturality {X : Scheme.{u}} (U : X.affineOpens)
    {M N : X.Modules} (g : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) :
    tilde.map (g.val.app (.op U.1)) ≫ (affineActualSectionsIso U N hN).hom =
      (affineActualSectionsIso U M hM).hom ≫
        (Scheme.Modules.restrictFunctor U.property.fromSpec).map g := by
  have sections : g.val.app (.op U.1) ≫ (affineModuleSectionsIso U.property N).inv =
      (affineModuleSectionsIso U.property M).inv ≫
        moduleSpecΓFunctor.map ((Scheme.Modules.restrictFunctor U.property.fromSpec).map g) := by
    apply (cancel_mono (affineModuleSectionsIso U.property N).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      affineModuleSectionsIso_naturality, Iso.inv_hom_id_assoc]
  simp only [affineActualSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom]
  change (tilde.functor Γ(X, U.1)).map (g.val.app (.op U.1)) ≫
      (tilde.functor Γ(X, U.1)).map (affineModuleSectionsIso U.property N).inv ≫ _ = _
  rw [← Functor.map_comp_assoc, sections, Functor.map_comp, Category.assoc]
  exact congrArg ((tilde.functor Γ(X, U.1)).map
    (affineModuleSectionsIso U.property M).inv ≫ ·)
      (Scheme.Modules.fromTildeΓNatTrans.naturality
        ((Scheme.Modules.restrictFunctor U.property.fromSpec).map g))

/-- On any affine neighborhood the actual stalk epimorphism condition is
exactly surjectivity of the localized actual coefficient-section map. -/
theorem epi_stalk_iff_actualSections_localized_surjective {X : Scheme.{u}}
    (U : X.affineOpens) {M N : X.Modules} (g : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (p : PrimeSpectrum Γ(X, U.1)) :
    Epi ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} (U.property.fromSpec p)).map g) ↔
      Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl
        (g.val.app (.op U.1)).hom) := by
  rw [← MinimalScheme.epi_restrict_stalk_iff U.property.fromSpec g p]
  refine Iff.trans ?_ (MinimalScheme.epi_tilde_stalk_iff (R := Γ(X, U.1))
    (M := M.val.obj (.op U.1)) (N := N.val.obj (.op U.1)) (g.val.app (.op U.1)) p)
  have recover : tilde.map (g.val.app (.op U.1)) =
      (affineActualSectionsIso U M hM).hom ≫
        (Scheme.Modules.restrictFunctor U.property.fromSpec).map g ≫
          (affineActualSectionsIso U N hN).inv := by
    rw [← Category.assoc, ← affineActualSectionsIso_naturality U g hM hN,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [recover, Functor.map_comp, Functor.map_comp,
    epi_comp_iff_of_epi, epi_comp_iff_of_isIso]

/-- At each point, a surjective marking onto a prescribed-rank locally
free sheaf contains a basis among its originally named columns. -/
private theorem exists_selected_stalk_epi {X : Scheme.{u}} {M : X.Modules} {m n : ℕ}
    (q : freeModuleSheaf X m ⟶ M) [Epi q]
    (hM : IsFiniteLocallyFreeOfRank M n) (x : X) :
    ∃ j : Fin n ↪o Fin m, Epi ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (SheafOfModules.freeMap (R := X.ringCatSheaf)
          (fun a : ULift.{u} (Fin n) => (⟨j a.down⟩ : ULift.{u} (Fin m))) ≫ q)) := by
  classical
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
  obtain ⟨p, rfl⟩ : ∃ p, U.property.fromSpec p = x := by
    have hx : x ∈ Set.range U.property.fromSpec := by
      rw [U.property.range_fromSpec]
      exact hxU
    exact hx
  let R := Γ(X, U.1)
  let N := M.val.obj (.op U.1)
  let e := freeModuleSheafSectionsEquiv X U.1 m
  let f : (Fin m → R) →ₗ[R] N := (q.val.app (.op U.1)).hom.comp e.symm.toLinearMap
  have surjective : Function.Surjective f :=
    (MinimalScheme.affineSections_surjective_of_epi q
      (freeModuleSheaf_finiteLocallyFreeOfRank X m).1.quasiCoherent
      hM.1.quasiCoherent U).comp e.symm.surjective
  let v : Fin m → N := fun a => f ((Pi.basisFun R (Fin m)) a)
  have spans : Submodule.span R (Set.range v) = ⊤ := by
    change Submodule.span R (Set.range (f ∘ Pi.basisFun R (Fin m))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun R (Fin m)).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr surjective]
  obtain ⟨finite, ranks⟩ := affineSections_finiteLocallyFreeOfRank M hM U
  letI := finite.finitePresentation
  letI := finite.flat
  let S := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let Np := LocalizedModule S N
  let vl : Fin m → Np := fun a => LocalizedModule.mkLinearMap S N (v a)
  have spansLocal : Submodule.span Rp (Set.range vl) = ⊤ := by
    rw [show Set.range vl = (LocalizedModule.mkLinearMap S N) '' Set.range v from
      Set.range_comp _ _]
    exact span_eq_top_of_isLocalizedModule Rp S (LocalizedModule.mkLinearMap S N) spans
  have rankLocal : Module.finrank Rp Np = n := ranks p
  obtain ⟨j₀, b, hb⟩ := MinimalScheme.exists_selected_basis_of_span_eq_top vl spansLocal rankLocal
  let t := Finset.univ.map j₀
  have card : t.card = n := by simp [t]
  let j : Fin n ↪o Fin m := t.orderEmbOfFin card
  have rangeJ : Set.range j = Set.range j₀ := by
    rw [Finset.range_orderEmbOfFin]
    ext a
    simp only [t, Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  have spansSelected : Submodule.span Rp (Set.range (fun i => vl (j i))) = ⊤ := by
    change Submodule.span Rp (Set.range (vl ∘ j)) = ⊤
    rw [Set.range_comp, rangeJ, ← Set.range_comp]
    rw [← show (b : Fin n → Np) = vl ∘ j₀ from funext hb]
    exact b.span_eq
  let jmap : freeModuleSheaf X n ⟶ freeModuleSheaf X m :=
    SheafOfModules.freeMap (R := X.ringCatSheaf)
      (fun a : ULift.{u} (Fin n) => (⟨j a.down⟩ : ULift.{u} (Fin m)))
  let g := jmap ≫ q
  let gp := LocalizedModule.map S (g.val.app (.op U.1)).hom
  have images (i : Fin n) :
      gp (LocalizedModule.mkLinearMap S _
        ((freeModuleSheafSectionsEquiv X U.1 n).symm (Pi.single i 1))) = vl (j i) := by
    simp only [gp, LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk]
    apply congrArg (LocalizedModule.mkLinearMap S N)
    dsimp only [g, v, f]
    rw [Pi.basisFun_apply]
    change (q.val.app (.op U.1))
        ((jmap.val.app (.op U.1)) ((freeModuleSheafSectionsEquiv X U.1 n).symm (Pi.single i 1))) =
      (q.val.app (.op U.1)) (e.symm (Pi.single (j i) 1))
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    exact SchemeDescent.freeModuleSheafSectionsEquiv_freeMap X U.1 j i
  have onto : Function.Surjective gp := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← spansSelected]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨LocalizedModule.mkLinearMap S _
      ((freeModuleSheafSectionsEquiv X U.1 n).symm (Pi.single i 1)), images i⟩
  exact ⟨j, (epi_stalk_iff_actualSections_localized_surjective U g
    (freeModuleSheaf_finiteLocallyFreeOfRank X n).1.quasiCoherent hM.1.quasiCoherent p).mpr onto⟩

/-- The basis-column condition on an arbitrary marked realization is an open locus. -/
def basisColumnsOpen {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) : T.Opens :=
  ⟨{x : T | ∀ s : sig.SortType, Epi ((Scheme.Modules.toPresheaf T ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (selectedGeneratorMap generators rank I s ≫ A.obj.marking s))}, by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun s => MinimalScheme.isOpen_moduleStalk_epi _
      (freeModuleSheaf_finiteLocallyFreeOfRank T (rank s)).1.quasiCoherent
      (A.obj.realization.property.1 s).1⟩

/-- Membership API for the basis locus, measured by the actual stalk maps. -/
theorem mem_basisColumnsOpen {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (x : T) :
    x ∈ basisColumnsOpen P generators rank A I ↔
      ∀ s : sig.SortType, Epi ((Scheme.Modules.toPresheaf T ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} x).map
          (selectedGeneratorMap generators rank I s ≫ A.obj.marking s)) := Iff.rfl

/-- API for the basis locus: factorization through its open immersion is
exactly the pointwise stalk-epimorphism condition on the selected columns. -/
private theorem basisColumnsOpen_factor_iff {T Y : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (f : Y ⟶ T) :
    (∃ g : Y ⟶ (basisColumnsOpen P generators rank A I).toScheme,
      g ≫ (basisColumnsOpen P generators rank A I).ι = f) ↔
      ∀ (y : Y) (s : sig.SortType), Epi ((Scheme.Modules.toPresheaf T ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} (f y)).map
          (selectedGeneratorMap generators rank I s ≫ A.obj.marking s)) := by
  let U := basisColumnsOpen P generators rank A I
  constructor
  · rintro ⟨g, hg⟩ y s
    have hy : (g ≫ U.ι) y ∈ U := (g y).property
    rw [hg] at hy
    exact hy s
  · intro h
    have hrange : Set.range f ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact h y
    exact ⟨IsOpenImmersion.lift U.ι f hrange,
      IsOpenImmersion.lift_fac U.ι f hrange⟩

/-- Stalkwise epimorphy detects epimorphy of actual module-sheaf maps. -/
private theorem epi_of_basisModuleStalk_epi {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (h : ∀ x : X, Epi ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map f)) : Epi f := by
  constructor
  intro Q g k hg
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply TopCat.Presheaf.section_ext ⟨Q.presheaf, Q.isSheaf⟩ U
  intro x hx
  let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x
  letI : Epi (F.map f) := h x
  have equal : F.map g = F.map k := by
    apply (cancel_epi (F.map f)).1
    simpa only [← Functor.map_comp] using congrArg F.map hg
  have values := ConcreteCategory.congr_hom equal (N.presheaf.germ U x hx s)
  change ((TopCat.Presheaf.stalkFunctor Ab x).map g.mapPresheaf) (N.presheaf.germ U x hx s) =
    ((TopCat.Presheaf.stalkFunctor Ab x).map k.mapPresheaf) (N.presheaf.germ U x hx s) at values
  simpa only [TopCat.Presheaf.stalkFunctor_map_germ_apply] using values

/-- API for the basis locus: on every test scheme the factorization
condition is exactly epimorphy of the pulled-back selected-column maps. -/
theorem basisColumnsOpen_factor_iff_epi {T Y : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (f : Y ⟶ T) :
    (∃ g : Y ⟶ (basisColumnsOpen P generators rank A I).toScheme,
      g ≫ (basisColumnsOpen P generators rank A I).ι = f) ↔
      ∀ s, Epi (selectedGeneratorMap generators rank I s ≫
        ((schemeMarkedPullback P generators rank f b).obj A).obj.marking s) := by
  rw [basisColumnsOpen_factor_iff]
  let B := (schemeMarkedPullback P generators rank f b).obj A
  have stalk (y : Y) (s : sig.SortType) :
      Epi ((Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
        (selectedGeneratorMap generators rank I s ≫ B.obj.marking s)) ↔
      Epi ((Scheme.Modules.toPresheaf T ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (f y)).map
        (selectedGeneratorMap generators rank I s ≫ A.obj.marking s)) := by
    rw [schemeMarkedPullback_selectedColumns P generators rank f b A I s,
      Functor.map_comp, epi_comp_iff_of_epi]
    exact MinimalScheme.epi_pullback_stalk_iff f _
      (freeModuleSheaf_finiteLocallyFreeOfRank T (rank s)).1.quasiCoherent
      (A.obj.realization.property.1 s).1 y
  constructor
  · intro h s
    exact epi_of_basisModuleStalk_epi _ (fun y => (stalk y s).mpr (h y s))
  · intro h y s
    letI : Epi (selectedGeneratorMap generators rank I s ≫ B.obj.marking s) := h s
    exact (stalk y s).mp (MinimalScheme.epi_moduleStalk_of_epi _
      (freeModuleSheaf_finiteLocallyFreeOfRank Y (rank s)).1.quasiCoherent
      (B.obj.realization.property.1 s).1.quasiCoherent y)

/-- The open represents exactly the invertibility of the actual selected-column maps. -/
theorem basisColumnsOpen_iff {T Y : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (f : Y ⟶ T) :
    (∃ g : Y ⟶ (basisColumnsOpen P generators rank A I).toScheme,
      g ≫ (basisColumnsOpen P generators rank A I).ι = f) ↔
      hasBasisColumns P generators rank I
        ((schemeMarkedPullback P generators rank f b).obj A) := by
  rw [basisColumnsOpen_factor_iff_epi]
  constructor
  · intro h s
    letI := h s
    exact MinimalScheme.isIso_of_epi_of_finiteLocallyFreeOfRank _
      (freeModuleSheaf_finiteLocallyFreeOfRank Y (rank s))
      (((schemeMarkedPullback P generators rank f b).obj A).obj.realization.property.1 s)
  · intro h s
    letI := h s
    infer_instance

/-- Every point admits selected generating bases in all finitely many sorts. -/
theorem basisColumnsOpen_cover {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b) :
    (⨆ I : ChartIndex (sig := sig) generators rank, basisColumnsOpen P generators rank A I) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  have selected (s : sig.SortType) : ∃ j : Fin (rank s) ↪o Fin (generators s),
      Epi ((Scheme.Modules.toPresheaf T ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (SheafOfModules.freeMap (R := T.ringCatSheaf)
          (fun a : ULift.{u} (Fin (rank s)) =>
            (⟨j a.down⟩ : ULift.{u} (Fin (generators s)))) ≫ A.obj.marking s)) := by
    letI : Epi (A.obj.marking s) := A.property s
    exact exists_selected_stalk_epi (A.obj.marking s) (A.obj.realization.property.1 s) x
  choose j hj using selected
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩



end

end SHIGURE.RealizationFamilies.Marked
