import Formal.SHIGURE.Part2.Marked.MarkedRealizations
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Actual finite local carrier frames

Local finite free coefficient charts give carrier frames simultaneously
for every sort. Endomorphisms of the actual named free sheaf are matrices
of global coefficients; invertible matrices are its actual automorphisms.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)

/-- Frames are actual isomorphisms from the standard free module sheaves
to the pulled-back carrier sheaves; primitive operations impose no condition
on the frames themselves. -/
abbrev Frames {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) :=
  ∀ s, Marked.freeModuleSheaf U (rank s) ≅
    (Scheme.Modules.pullback f).obj (E.obj.carrier s)

/-- Compatible global module sections are their value on the top open. -/
private def moduleSectionsTopEquiv {X : Scheme.{u}} (M : X.Modules) :
    M.sections ≃ M.val.obj (op ⊤) where
  toFun a := a.val (op ⊤)
  invFun a :=
    { val := fun U => M.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op a
      property := fun {U V} f => by
        change M.val.presheaf.map f
          (M.val.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op a) =
          M.val.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op a
        rw [← ConcreteCategory.comp_apply, ← M.val.presheaf.map_comp]
        congr 2 }
  left_inv a := by
    ext U
    exact a.property (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  right_inv a := by
    change M.val.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op a = a
    rw [show (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) from Subsingleton.elim _ _,
      M.val.map_id]
    rfl

/-- Maps from an actual named finite free sheaf are determined by the
actual top-open vectors assigned to its named generators. -/
private def freeSheafHomEquiv {X : Scheme.{u}} (m : ℕ) (M : X.Modules) :
    (Marked.freeModuleSheaf X m ⟶ M) ≃ (Fin m → M.val.obj (op ⊤)) :=
  (SheafOfModules.freeHomEquiv M).trans
    ((Equiv.piCongrRight fun _ => moduleSectionsTopEquiv M).trans
      (Equiv.piCongrLeft (fun _ => M.val.obj (op ⊤)) Equiv.ulift))

/-- Matrix coordinates of a free-sheaf endomorphism preserve multiplication
because they evaluate its actual endomorphism and change its named basis. -/
private def freeSheafMatrixMap (X : Scheme.{u}) (n : ℕ) :
    End (Marked.freeModuleSheaf X n) →*
      Matrix (Fin n) (Fin n) Γ(X, ⊤) := by
  let F := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  let e := SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
  exact LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    (e.conjRingEquiv.toMonoidHom.comp
      ((ModuleCat.endRingEquiv (F.obj (Marked.freeModuleSheaf X n))).toMonoidHom.comp
        (F.mapEnd _)))

/-- Each matrix entry is the corresponding original named generator
component; this computation connects sheaf composition with matrix products. -/
private theorem freeSheafMatrixMap_apply (X : Scheme.{u}) (n : ℕ)
    (f : End (Marked.freeModuleSheaf X n)) (i j : Fin n) :
    freeSheafMatrixMap X n f i j =
      SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
        (freeSheafHomEquiv n (Marked.freeModuleSheaf X n) f j) i := by
  let e := SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
  have hgen : e.symm (Pi.single j 1) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf) (⟨j⟩ : ULift.{u} (Fin n))).val.app (op ⊤) (1 : Γ(X, ⊤)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (SchemeDescent.freeModuleSheafSectionsEquiv_ιFree X ⊤ n j 1).symm
  change e (f.val.app (op ⊤) (e.symm (Pi.single j 1))) i = _
  rw [hgen]
  rfl

/-- Every matrix is uniquely the actual endomorphism of the named free
sheaf obtained by assigning its columns to the named generators. -/
private theorem freeSheafMatrixMap_bijective (X : Scheme.{u}) (n : ℕ) :
    Function.Bijective (freeSheafMatrixMap X n) := by
  constructor
  · intro f g h
    apply (freeSheafHomEquiv n (Marked.freeModuleSheaf X n)).injective
    funext j
    apply (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).injective
    funext i
    exact (freeSheafMatrixMap_apply X n f i j).symm.trans
      ((congrFun (congrFun h i) j).trans (freeSheafMatrixMap_apply X n g i j))
  · intro a
    let f := (freeSheafHomEquiv n (Marked.freeModuleSheaf X n)).symm
      (fun j => (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm (fun i => a i j))
    refine ⟨f, ?_⟩
    ext i j
    rw [freeSheafMatrixMap_apply]
    change SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
      ((freeSheafHomEquiv n _)
        ((freeSheafHomEquiv n _).symm (fun j =>
          (SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm (fun i => a i j))) j) i = a i j
    rw [Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The group of actual finite free sheaf automorphisms is the existing
matrix general linear group of its actual global section ring. -/
def freeSheafAutomorphismMulEquiv (X : Scheme.{u}) (n : ℕ) :
    Aut (Marked.freeModuleSheaf X n) ≃*
      Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) :=
  (Aut.unitsEndEquivAut (Marked.freeModuleSheaf X n)).symm.trans
    (Units.mapEquiv (MulEquiv.ofBijective (freeSheafMatrixMap X n)
      (freeSheafMatrixMap_bijective X n)))

/-- Native free-sheaf automorphisms are exactly invertible matrices of
actual global coefficients, on arbitrary schemes and in rank zero. -/
def freeSheafAutomorphismEquiv (X : Scheme.{u}) (n : ℕ) :
    (Marked.freeModuleSheaf X n ≅ Marked.freeModuleSheaf X n) ≃
      Matrix.GeneralLinearGroup (Fin n) Γ(X, ⊤) :=
  (freeSheafAutomorphismMulEquiv X n).toEquiv

/-- The matrix of an actual free-sheaf automorphism evaluates its actual
map on each named global basis vector. -/
theorem freeSheafAutomorphismEquiv_apply (X : Scheme.{u}) (n : ℕ)
    (a : Aut (Marked.freeModuleSheaf X n)) (i j : Fin n) :
    freeSheafAutomorphismEquiv X n a i j =
      SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
        (a.hom.val.app (op ⊤)
          ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm (Pi.single j 1))) i := rfl

/-- A chosen isomorphism identifies all isomorphisms with source automorphisms. -/
private def isoSourceAutomorphismEquiv {C : Type*} [Category C] {A B : C}
    (b : A ≅ B) : (A ≅ B) ≃ Aut A where
  toFun a := a ≪≫ b.symm
  invFun g := g ≪≫ b
  left_inv a := Iso.ext (by simp)
  right_inv g := Iso.ext (by simp)

/-- One actual carrier frame identifies every other frame with exactly
one invertible coefficient matrix for each sort. -/
def frameCoordinates {T U : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (a : Frames P rank E f) :
    Frames P rank E f ≃ ∀ s, Matrix.GeneralLinearGroup (Fin (rank s)) Γ(U, ⊤) :=
  Equiv.piCongrRight fun s =>
    (isoSourceAutomorphismEquiv (a s)).trans (freeSheafAutomorphismEquiv U (rank s))

/-- Constant coefficient rank selects exactly the named number of vectors
on a finite principal free chart. This supplies the local frame charts. -/
private theorem principal_free_basis {A M : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] (n : ℕ)
    (h : CoefficientDescent.FiniteLocallyFree A M)
    (hr : ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = n) (p : PrimeSpectrum A) :
    ∃ f : A, f ∉ p.asIdeal ∧
      Nonempty (Module.Basis (Fin n) (Localization.Away f)
        (LocalizedModule (Submonoid.powers f) M)) := by
  classical
  haveI : Module.FinitePresentation A M := h.finitePresentation
  haveI : Module.Flat A M := h.flat
  obtain ⟨c, hc, hfree⟩ := h
  have hex : ∃ f ∈ c, f ∉ p.asIdeal := by
    by_contra hn
    have hle : Ideal.span (c : Set A) ≤ p.asIdeal :=
      Ideal.span_le.mpr (fun f hf => by
        by_contra hnmem
        exact hn ⟨f, hf, hnmem⟩)
    rw [hc] at hle
    exact p.isPrime.ne_top (top_unique hle)
  obtain ⟨f, hf, hfp⟩ := hex
  let R := Localization.Away f
  let N := LocalizedModule (Submonoid.powers f) M
  letI : Module.Free R N := (hfree ⟨f, hf⟩).1
  letI : Module.Finite R N := (hfree ⟨f, hf⟩).2
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum R, q.comap (algebraMap A R) = p := by
    have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A R)) := by
      rw [PrimeSpectrum.localization_away_comap_range R f]
      exact hfp
    exact hp
  haveI : Nontrivial R := q.nontrivial
  have hn : Module.finrank R N = n := by
    calc
      Module.finrank R N = Module.rankAtStalk N q :=
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := N)) q).symm
      _ = Module.rankAtStalk (R ⊗[A] M) q :=
        congrFun (Module.rankAtStalk_eq_of_equiv
          (LocalizedModule.equivTensorProduct (Submonoid.powers f) M)) q
      _ = Module.rankAtStalk M p := by rw [Module.rankAtStalk_baseChange, hq]
      _ = n := hr p
  exact ⟨f, hfp, ⟨Module.finBasisOfFinrankEq R N hn⟩⟩

/-- The finite principal coefficient charts give actual local frames of
any finite locally free sheaf of its prescribed rank. -/
private theorem exists_local_frame {X : Scheme.{u}} (M : X.Modules) (n : ℕ)
    (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) (x : X) :
    ∃ (V : Scheme.{u}) (f : V ⟶ X), IsOpenImmersion f ∧ x ∈ Set.range f ∧
      Nonempty (Marked.freeModuleSheaf V n ≅ (Scheme.Modules.pullback f).obj M) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨N, hN, ⟨eN⟩⟩ :=
    SchemeDescent.isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM.1 ⟨U, hU⟩
  have hxrange : x ∈ Set.range hU.fromSpec := by
    change x ∈ hU.fromSpec.opensRange
    rw [hU.opensRange_fromSpec]
    exact hxU
  obtain ⟨p, hp⟩ := hxrange
  obtain ⟨r, hr, ⟨b⟩⟩ := principal_free_basis n hN ((hM.2 ⟨U, hU⟩).rank N eN) p
  let R := Γ(X, U)
  let L := CommRingCat.of (Localization.Away r)
  let a : R ⟶ L := CommRingCat.ofHom (algebraMap R L)
  let f : Spec L ⟶ X := Spec.map a ≫ hU.fromSpec
  have hmem : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R L)) := by
    rw [PrimeSpectrum.localization_away_comap_range L r]
    exact hr
  obtain ⟨q, hq⟩ := hmem
  refine ⟨Spec L, f, inferInstance, ⟨q, ?_⟩, ⟨?_⟩⟩
  · change hU.fromSpec (q.comap (algebraMap R L)) = x
    rw [hq, hp]
  · let e : (tilde.functor R).obj N ≅ (Scheme.Modules.pullback hU.fromSpec).obj M :=
      eN ≪≫ (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M
    let c : ModuleCat.of L (Fin n → L) ≅ (ModuleCat.extendScalars a.hom).obj N :=
      (b.equivFun.symm.trans (LocalizedModule.equivTensorProduct (Submonoid.powers r) N)).toModuleIso ≪≫
        (CoefficientDescent.extendScalarsTensorIso (B := L) N).symm
    exact SchemeDescent.freeModuleSheafAffineIso L n ≪≫
      (tilde.functor L).mapIso c ≪≫
      ((SchemeDescent.tildePullbackIso a).app N).symm ≪≫
      (Scheme.Modules.pullback (Spec.map a)).mapIso e ≪≫
      (Scheme.Modules.pullbackComp (Spec.map a) hU.fromSpec).app M

/-- Every actual prescribed-rank module sheaf has a local free frame.
This carrier-only interface exposes the existing coefficient proof without
requiring a multilinear realization or any primitive-operation data. -/
theorem exists_module_frame {X : Scheme.{u}} (M : X.Modules) (n : ℕ)
    (hM : SchemeDescent.IsFiniteLocallyFreeOfRank M n) (x : X) :
    ∃ (V : Scheme.{u}) (f : V ⟶ X), IsOpenImmersion f ∧ x ∈ Set.range f ∧
      Nonempty (Marked.freeModuleSheaf V n ≅ (Scheme.Modules.pullback f).obj M) :=
  exists_local_frame M n hM x

/-- Finitely many carrier charts admit a common open neighborhood and
actual frames for every sort; this is the cover used for frame gluing. -/
theorem exists_simultaneous_frames [Finite sig.SortType]
    {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (x : T) :
    ∃ U : T.Opens, x ∈ U ∧ Nonempty (Frames P rank E U.ι) := by
  classical
  have h := fun s => exists_local_frame (E.obj.carrier s) (rank s) (E.property.1 s) x
  choose V f hf hx e using h
  letI (s : sig.SortType) : IsOpenImmersion (f s) := hf s
  let U : T.Opens :=
    ⟨⋂ s, Set.range (f s), isOpen_iInter_of_finite (fun s => (f s).isOpenMap.isOpen_range)⟩
  refine ⟨U, Set.mem_iInter.mpr hx, ⟨fun s => ?_⟩⟩
  have hu : Set.range U.ι ⊆ Set.range (f s) := by
    rintro y ⟨z, rfl⟩
    exact Set.mem_iInter.mp z.property s
  let g : U.toScheme ⟶ V s := IsOpenImmersion.lift (f s) U.ι hu
  exact (SchemeDescent.freeModuleSheafPullbackIso g (rank s)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (e s).some ≪≫
    (Scheme.Modules.pullbackComp g (f s)).app (E.obj.carrier s) ≪≫
    (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac (f s) U.ι hu)).app (E.obj.carrier s)

/-- Base change of frames uses pullback of their carrier isomorphisms
and the canonical pullback comparison of finite free sheaves. -/
def pullFrames {T U V : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) (f : U ⟶ T) (g : V ⟶ U) :
    Frames P rank E f → Frames P rank E (g ≫ f) := fun a s =>
  (SchemeDescent.freeModuleSheafPullbackIso g (rank s)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (a s) ≪≫
    (Scheme.Modules.pullbackComp g f).app (E.obj.carrier s)

end

end SHIGURE.RealizationFamilies.Quotient
