import Formal.SHIGURE.Part2.Marked.SchemeCharts
import Mathlib.RingTheory.Grassmannian
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Actual quotient Grassmann schemes

The Grassmann scheme in Theorem 6.12 is Construction 6.4 specialized to
one carrier sort, no primitive operations, and no Laws. Its chart columns
are ordered finite coordinates; the public free sheaf retains the original
coordinate names.

## Implementation notes

The representing scheme is the actual gluing of the normalized affine
marking charts. The module Grassmannian alone does not construct this
scheme, so the geometric construction uses the existing marked charts.
-/

namespace SHIGURE.MinimalScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules SHIGURE.SchemeDescent
noncomputable section
universe u
variable {X Y : Scheme.{u}}
variable {k R : Type u} [CommRing k] [CommRing R]

/-- The actual free sheaf on an arbitrary small set of named coordinates. -/
abbrev coordinateSheaf (X : Scheme.{u}) (J : Type u) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) J

/-- Named free-coordinate sheaves commute with arbitrary scheme pullback. -/
def coordinateSheafPullbackIso (f : Y ⟶ X) (J : Type u) :
    (Scheme.Modules.pullback f).obj (coordinateSheaf X J) ≅ coordinateSheaf Y J := by
  let F := TopologicalSpace.Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : X.Opens)
  letI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : G ⋙ F ≅ Functor.fromPUnit.{0} (⊤ : Y.Opens) :=
    NatIso.ofComponents (fun _ => eqToIso (by rfl))
  letI : (G ⋙ F).Final := (Functor.final_natIso_iff e).mpr inferInstance
  letI : F.Final := Functor.final_of_final_comp G F
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J

/-- The quotient Grassmann functor on a scheme is expressed by actual subobjects and their cokernels. -/
abbrev GrassmannPoint (T : Scheme.{u}) (J : Type u) (n : ℕ) :=
  {K : Subobject (coordinateSheaf T J) // IsFiniteLocallyFreeOfRank (cokernel K.arrow) n}

/-- The single carrier sort and absent operations specialize Construction 6.4
 to ordinary finite free quotients, without adding any mathematical premise. -/
private def grassmannSignature : Signature.{u} where
  SortType := PUnit.{u + 1}
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity := PEmpty.elim
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- The no-operation construction has one finite sort in every universe. -/
private instance : Finite grassmannSignature.{u}.SortType := by
  change Finite PUnit.{u + 1}
  infer_instance

/-- Empty equation families impose precisely the ordinary quotient condition. -/
private def grassmannLaws (k : Type u) [CommRing k] :
    RealizationFamilies.AffineLawPresentation k grassmannSignature.{u} where
  tensorIndex := PEmpty
  tensorLaw := PEmpty.elim
  polynomialIndex := PEmpty
  inputs := PEmpty.elim
  output := PEmpty.elim
  polynomialLaw i := nomatch i

/-- The actual quotient Grassmann scheme is obtained from the no-operation marking charts. -/
def grassmannian (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ) :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (RealizationFamilies.Marked.markedSchemeBase (grassmannLaws k)
    (fun _ => Nat.card J) (fun _ => n))

/-- Renaming finite generators connects the original labels to the normalized
marking charts, without changing the free module sheaf. -/
private def coordinateMarkingIso (X : Scheme.{u}) (J : Type u) [Finite J] :
    coordinateSheaf X J ≅ RealizationFamilies.Marked.freeModuleSheaf X (Nat.card J) :=
  (SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso
    (((Finite.equivFin J).trans Equiv.ulift.symm).toIso)

/-- An actual epimorphism is recovered as the cokernel of its actual
kernel subobject; this is the abelian quotient comparison used below. -/
private def quotientKernelIso {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Epi f] :
    cokernel (Subobject.mk (kernel.ι f)).arrow ≅ N :=
  cokernel.mapIso (f := (Subobject.mk (kernel.ι f)).arrow) (kernel.ι f) (Subobject.underlyingIso (kernel.ι f)) (Iso.refl M)
      (by simpa only [Category.comp_id] using
        (Subobject.underlyingIso_hom_comp_eq_mk (kernel.ι f)).symm) ≪≫
    (cokernelIsCokernel (kernel.ι f)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))

/-- The abelian quotient comparison retains its actual epimorphism. -/
@[reassoc] private theorem quotientKernelIso_π {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Epi f] :
    cokernel.π (Subobject.mk (kernel.ι f)).arrow ≫ (quotientKernelIso f).hom = f := by
  simp only [quotientKernelIso, Iso.trans_hom, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc_assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (kernel.ι f))
    (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair f 0)))
    WalkingParallelPair.one

/-- An epimorphic quotient is recovered from an identified actual kernel
subobject. Public classifiers below generate this equality themselves. -/
private def quotientIsoOfKernelEq {X : Scheme.{u}} {M N : X.Modules}
    (q : M ⟶ N) [Epi q] (K : Subobject M)
    (h : Subobject.mk (kernel.ι q) = K) : N ≅ cokernel K.arrow :=
  (quotientKernelIso q).symm ≪≫
    eqToIso (congrArg (fun L : Subobject M => cokernel L.arrow) h)

/-- The abelian quotient recovery retains the actual quotient projection. -/
private theorem quotientIsoOfKernelEq_projection {X : Scheme.{u}} {M N : X.Modules}
    (q : M ⟶ N) [Epi q] (K : Subobject M)
    (h : Subobject.mk (kernel.ι q) = K) :
    q ≫ (quotientIsoOfKernelEq q K h).hom = cokernel.π K.arrow := by
  subst K
  simp only [quotientIsoOfKernelEq, Iso.trans_hom, Iso.symm_hom,
    eqToIso_refl, Iso.refl_hom, Category.comp_id]
  apply (cancel_mono (quotientKernelIso q).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, quotientKernelIso_π]

/-- Ordinary quotient points give genuine marked sheaf realizations of
Construction 6.4 with empty operation and Law families. -/
private def markedOfGrassmann {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (J : Type u) [Finite J] (n : ℕ) (K : GrassmannPoint T J n) :
    RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b :=
  ⟨{ realization := ⟨
       { carrier := fun _ => cokernel K.val.arrow
         total := fun e => nomatch e
         quantity := fun e => nomatch e },
       ⟨fun _ => K.property,
        fun _ => ⟨(fun e => nomatch e), (fun e => nomatch e)⟩⟩⟩
     marking := fun _ => (coordinateMarkingIso T J).inv ≫ cokernel.π K.val.arrow },
   fun _ => by change Epi ((coordinateMarkingIso T J).inv ≫ cokernel.π K.val.arrow); infer_instance⟩

/-- Recover the actual named-coordinate quotient map from an ordinary marked object. -/
private def namedMarking {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) :
    coordinateSheaf T J ⟶ A.obj.realization.obj.carrier PUnit.unit :=
  (coordinateMarkingIso T J).hom ≫ A.obj.marking PUnit.unit

/-- Renaming the source of an epimorphic marking preserves epimorphy. -/
private instance namedMarking_epi {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) : Epi (namedMarking J n A) := by
  letI := A.property PUnit.unit
  change Epi ((coordinateMarkingIso T J).hom ≫ _)
  infer_instance

/-- The cokernel of the actual marking kernel retains the prescribed rank. -/
private def grassmannOfMarked {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) : GrassmannPoint T J n :=
  ⟨Subobject.mk (kernel.ι (namedMarking J n A)),
   (A.obj.realization.property.1 PUnit.unit).ofIso
     (quotientKernelIso (namedMarking J n A)).symm⟩

/-- Marking-preserving isomorphisms preserve the actual quotient relation subobject. -/
private theorem grassmannOfMarked_iso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (J : Type u) [Finite J] (n : ℕ)
    {A B : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b} (e : A ≅ B) :
    grassmannOfMarked J n A = grassmannOfMarked J n B := by
  have preserves : namedMarking J n A ≫ e.hom.hom.realization.hom.onSort PUnit.unit =
      namedMarking J n B := by
    rw [namedMarking, Category.assoc, e.hom.hom.preserves]
    rfl
  haveI : IsIso (e.hom.hom.realization.hom.onSort PUnit.unit) := by
    refine ⟨⟨e.inv.hom.realization.hom.onSort PUnit.unit, ?_, ?_⟩⟩
    · exact congrArg (fun f => f.hom.realization.hom.onSort PUnit.unit) e.hom_inv_id
    · exact congrArg (fun f => f.hom.realization.hom.onSort PUnit.unit) e.inv_hom_id
  apply Subtype.ext
  change kernelSubobject (namedMarking J n A) = kernelSubobject (namedMarking J n B)
  rw [← preserves, kernelSubobject_comp_mono]

/-- A mono is the actual kernel subobject of its cokernel projection. -/
private theorem kernelSubobject_cokernel {T : Scheme.{u}} {M : T.Modules}
    (K : Subobject M) : kernelSubobject (cokernel.π K.arrow) = K := by
  let h := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel K.arrow)
  let e := (kernelIsKernel (cokernel.π K.arrow)).conePointUniqueUpToIso h
  have equal : kernelSubobject (cokernel.π K.arrow) = Subobject.mk K.arrow :=
    Subobject.mk_eq_mk_of_comm _ _ e
      (IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero)
  simpa only [Subobject.mk_arrow] using equal

/-- Recovering a quotient point from its canonical marked realization
preserves precisely the original relation subobject. -/
private theorem grassmannOfMarked_markedOfGrassmann {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (J : Type u) [Finite J] (n : ℕ)
    (K : GrassmannPoint T J n) :
    grassmannOfMarked J n (markedOfGrassmann b J n K) = K := by
  apply Subtype.ext
  change kernelSubobject ((coordinateMarkingIso T J).hom ≫
    ((coordinateMarkingIso T J).inv ≫ cokernel.π K.val.arrow)) = K.val
  simpa only [Iso.hom_inv_id_assoc] using kernelSubobject_cokernel K.val

/-- With no primitive operations, carrier isomorphisms retaining the
surjective named markings determine isomorphisms of the original marked objects. -/
private def emptyMarkedIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (J : Type u) [Finite J] (n : ℕ)
    (A B : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b)
    (e : ∀ s, A.obj.realization.obj.carrier s ≅ B.obj.realization.obj.carrier s)
    (preserves : ∀ s, A.obj.marking s ≫ (e s).hom = B.obj.marking s) : A ≅ B where
  hom := ObjectProperty.homMk {
    realization := ObjectProperty.homMk {
      onSort := fun s => (e s).hom
      preservesTotal := fun op => nomatch op
      preservesQuantity := fun op => nomatch op }
    preserves := preserves }
  inv := ObjectProperty.homMk {
    realization := ObjectProperty.homMk {
      onSort := fun s => (e s).inv
      preservesTotal := fun op => nomatch op
      preservesQuantity := fun op => nomatch op }
    preserves := fun s => by
      change B.obj.marking s ≫ (e s).inv = A.obj.marking s
      rw [← preserves s, Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  hom_inv_id := (RealizationFamilies.Marked.schemeMarked_hom_subsingleton
    (grassmannLaws k) (fun _ => Nat.card J) (fun _ => n) A A).elim _ _
  inv_hom_id := (RealizationFamilies.Marked.schemeMarked_hom_subsingleton
    (grassmannLaws k) (fun _ => Nat.card J) (fun _ => n) B B).elim _ _

/-- Abelian kernel/cokernel recovery produces an actual isomorphism of
marked realizations, keeping every original generating vector. -/
private def markedOfGrassmann_grassmannOfMarked {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) :
    markedOfGrassmann b J n (grassmannOfMarked J n A) ≅ A := by
  refine emptyMarkedIso J n _ A (fun s => ?_) ?_
  · cases s
    exact quotientKernelIso (namedMarking J n A)
  · intro s
    cases s
    change ((coordinateMarkingIso T J).inv ≫ cokernel.π _) ≫
      (quotientKernelIso (namedMarking J n A)).hom = _
    rw [Category.assoc, quotientKernelIso_π]
    exact Iso.inv_hom_id_assoc (coordinateMarkingIso T J) _

/-- Isomorphism classes of the actual no-operation marked realizations
are exactly the original locally free quotient subobjects. -/
private def grassmannMarkEquiv {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (J : Type u) [Finite J] (n : ℕ) :
    RealizationFamilies.Marked.Mark (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b ≃ GrassmannPoint T J n :=
  (equivShrink _).symm.trans {
    toFun := Quotient.lift (grassmannOfMarked J n) (fun _ _ e =>
      grassmannOfMarked_iso J n e.some)
    invFun := fun K => Quotient.mk _ (markedOfGrassmann b J n K)
    left_inv := by
      intro Q
      induction Q using Quotient.inductionOn with
      | h A => exact Quotient.sound ⟨markedOfGrassmann_grassmannOfMarked J n A⟩
    right_inv := grassmannOfMarked_markedOfGrassmann b J n }

/-- The quotient-class equivalence reads the actual marked object's kernel. -/
private theorem grassmannMarkEquiv_markClass {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) :
    grassmannMarkEquiv b J n (RealizationFamilies.Marked.markClass (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) A) = grassmannOfMarked J n A := by
  let Q := Quotient (isIsomorphicSetoid
    (RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b))
  let lift : Q → GrassmannPoint T J n := Quotient.lift (grassmannOfMarked J n)
    (fun _ _ e => grassmannOfMarked_iso J n e.some)
  change lift ((equivShrink Q).invFun ((equivShrink Q).toFun (Quotient.mk _ A))) = _
  exact congrArg lift ((equivShrink Q).left_inv (Quotient.mk _ A))

/-- Renaming generators is natural for the canonical actual sheaf pullback. -/
private theorem coordinateMarkingIso_pullback (f : Y ⟶ X) (J : Type u) [Finite J] :
    (Scheme.Modules.pullback f).map (coordinateMarkingIso X J).hom ≫
      (coordinateSheafPullbackIso f (ULift.{u} (Fin (Nat.card J)))).hom =
    (coordinateSheafPullbackIso f J).hom ≫ (coordinateMarkingIso Y J).hom := by
  let F := TopologicalSpace.Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : X.Opens)
  letI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : G ⋙ F ≅ Functor.fromPUnit.{0} (⊤ : Y.Opens) :=
    NatIso.ofComponents (fun _ => eqToIso (by rfl))
  letI : (G ⋙ F).Final := (Functor.final_natIso_iff e).mpr inferInstance
  letI : F.Final := Functor.final_of_final_comp G F
  exact SheafOfModules.pullbackObjFreeIso_hom_naturality f.toRingCatSheafHom
    ((Finite.equivFin J).trans Equiv.ulift.symm)

/-- Pull back the actual locally free quotient and take its actual kernel
in the canonically identified named free-coordinate sheaf. -/
def grassmannPointPullback (f : Y ⟶ X) (J : Type u) (n : ℕ)
    (K : GrassmannPoint X J n) : GrassmannPoint Y J n := by
  let q := (coordinateSheafPullbackIso f J).inv ≫
    (Scheme.Modules.pullback f).map (cokernel.π K.val.arrow)
  haveI : Epi q := by dsimp only [q]; infer_instance
  exact ⟨Subobject.mk (kernel.ι q),
    (K.property.pullback (f := f)).ofIso (quotientKernelIso q).symm⟩

/-- The actual quotient pullback agrees with the actual marked sheaf
pullback; the comparison uses the original named markings. -/
private theorem grassmannPointPullback_ofMarked (f : Y ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k)) (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) :
    grassmannPointPullback f J n (grassmannOfMarked J n A) =
      grassmannOfMarked J n
        ((RealizationFamilies.Marked.schemeMarkedPullback (grassmannLaws k)
          (fun _ => Nat.card J) (fun _ => n) f b).obj A) := by
  let F := Scheme.Modules.pullback f
  let K := grassmannOfMarked J n A
  let q := (coordinateSheafPullbackIso f J).inv ≫ F.map (cokernel.π K.val.arrow)
  let e := F.mapIso (quotientKernelIso (namedMarking J n A))
  have comparison : q ≫ e.hom = namedMarking J n
      ((RealizationFamilies.Marked.schemeMarkedPullback (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) f b).obj A) := by
    change ((coordinateSheafPullbackIso f J).inv ≫ F.map _) ≫ F.map _ = _
    rw [Category.assoc, ← F.map_comp]
    have projection : cokernel.π K.val.arrow ≫
        (quotientKernelIso (namedMarking J n A)).hom = namedMarking J n A :=
      quotientKernelIso_π _
    rw [projection]
    change (coordinateSheafPullbackIso f J).inv ≫
        F.map ((coordinateMarkingIso X J).hom ≫ A.obj.marking PUnit.unit) =
      (coordinateMarkingIso Y J).hom ≫
        ((coordinateSheafPullbackIso f (ULift.{u} (Fin (Nat.card J)))).inv ≫
          F.map (A.obj.marking PUnit.unit))
    rw [F.map_comp]
    have natural := coordinateMarkingIso_pullback f J
    have equal : (coordinateSheafPullbackIso f J).inv ≫ F.map (coordinateMarkingIso X J).hom =
        (coordinateMarkingIso Y J).hom ≫
          (coordinateSheafPullbackIso f (ULift.{u} (Fin (Nat.card J)))).inv := by
      apply (cancel_mono (coordinateSheafPullbackIso f (ULift.{u} (Fin (Nat.card J)))).hom).mp
      rw [Category.assoc, natural, Iso.inv_hom_id_assoc]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, equal, Category.assoc]
  apply Subtype.ext
  change kernelSubobject q = kernelSubobject (namedMarking J n
    ((RealizationFamilies.Marked.schemeMarkedPullback (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) f b).obj A))
  simp only [← comparison, kernelSubobject_comp_mono]

/-- Actual quotient representatives commute with the existing marked pullback map. -/
private theorem grassmannMarkClass_pullback (f : Y ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k)) (J : Type u) [Finite J] (n : ℕ)
    (A : RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) :
    RealizationFamilies.Marked.markPullback (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) f b
      (RealizationFamilies.Marked.markClass (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) A) =
    RealizationFamilies.Marked.markClass (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n)
      ((RealizationFamilies.Marked.schemeMarkedPullback (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) f b).obj A) := by
  let F := RealizationFamilies.Marked.schemeMarkedPullback (grassmannLaws k)
    (fun _ => Nat.card J) (fun _ => n) f b
  let qmap : Quotient (isIsomorphicSetoid
      (RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) b)) →
      Quotient (isIsomorphicSetoid
        (RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
          (fun _ => Nat.card J) (fun _ => n) (f ≫ b))) :=
    Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
  exact congrArg (fun q => (equivShrink _).toFun (qmap q))
    ((equivShrink _).left_inv (Quotient.mk _ A))

/-- The ordinary quotient-class comparison is natural for every test-scheme map. -/
private theorem grassmannMarkEquiv_natural (f : Y ⟶ X)
    (b : X ⟶ Spec (CommRingCat.of k)) (J : Type u) [Finite J] (n : ℕ)
    (x : RealizationFamilies.Marked.Mark (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b) :
    grassmannMarkEquiv (f ≫ b) J n
      (RealizationFamilies.Marked.markPullback (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) f b x) =
      grassmannPointPullback f J n (grassmannMarkEquiv b J n x) := by
  let Q := Quotient (isIsomorphicSetoid
    (RealizationFamilies.Marked.SchemeMarkedRealization (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) b))
  let z := (equivShrink Q).symm x
  have representative : RealizationFamilies.Marked.markClass (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) z.out = x := by
    change (equivShrink Q).toFun (Quotient.mk _ z.out) = x
    rw [Quotient.out_eq]
    exact (equivShrink Q).apply_symm_apply x
  rw [← representative, grassmannMarkClass_pullback,
    grassmannMarkEquiv_markClass, grassmannMarkEquiv_markClass]
  exact (grassmannPointPullback_ofMarked f b J n z.out).symm

/-- The universal marking is the actual pulled gluing construction, with
its finite normalized columns renamed by the original coordinate labels. -/
private def universalGrassmannMarking (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ) :
    coordinateSheaf (grassmannian k J n).left J ⟶
      (RealizationFamilies.Marked.universalMarked (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n)).obj.realization.obj.carrier PUnit.unit :=
  (coordinateMarkingIso _ J).hom ≫
    (RealizationFamilies.Marked.universalMarked (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n)).obj.marking PUnit.unit

/-- The universal named-coordinate marking is an actual epimorphism. -/
private instance universalGrassmannMarking_epi (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ) : Epi (universalGrassmannMarking k J n) := by
  letI := (RealizationFamilies.Marked.universalMarked (grassmannLaws k)
    (fun _ => Nat.card J) (fun _ => n)).property PUnit.unit
  change Epi ((coordinateMarkingIso _ J).hom ≫ _)
  infer_instance

/-- The universal kernel is an actual subobject of the named free-coordinate sheaf. -/
def grassmannUniversalKernel (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ) :
    Subobject (coordinateSheaf (grassmannian k J n).left J) :=
  Subobject.mk (kernel.ι (universalGrassmannMarking k J n))

/-- The universal locally free quotient is the actual cokernel of the universal kernel. -/
abbrev grassmannUniversalQuotient (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ) :=
  cokernel (grassmannUniversalKernel k J n).arrow

/-- The universal quotient map is the actual cokernel projection. -/
def grassmannUniversalProjection (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ) :
    coordinateSheaf (grassmannian k J n).left J ⟶ grassmannUniversalQuotient k J n :=
  cokernel.π (grassmannUniversalKernel k J n).arrow

/-- The universal Grassmann quotient has its prescribed rank at every point. -/
theorem grassmannUniversalQuotient_rank (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ) :
    IsFiniteLocallyFreeOfRank (grassmannUniversalQuotient k J n) n :=
  ((RealizationFamilies.Marked.universalMarked (grassmannLaws k)
    (fun _ => Nat.card J) (fun _ => n)).obj.realization.property.1 PUnit.unit).ofIso
      (quotientKernelIso (universalGrassmannMarking k J n)).symm

/-- Pull back the actual universal quotient projection, using the canonical free-sheaf comparison. -/
def grassmannProjectionPullback (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ grassmannian k J n) :
    coordinateSheaf T.left J ⟶
      (Scheme.Modules.pullback f.left).obj (grassmannUniversalQuotient k J n) :=
  (coordinateSheafPullbackIso f.left J).inv ≫
    (Scheme.Modules.pullback f.left).map (grassmannUniversalProjection k J n)

/-- The universal quotient projection is epimorphic by its cokernel construction. -/
private instance grassmannUniversalProjection_epi (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ) : Epi (grassmannUniversalProjection k J n) :=
  show Epi (cokernel.π (grassmannUniversalKernel k J n).arrow) from inferInstance

/-- Arbitrary pullback preserves the actual universal quotient epimorphism. -/
private instance grassmannProjectionPullback_epi (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ grassmannian k J n) :
    Epi (grassmannProjectionPullback k J n T f) := by
  change Epi ((coordinateSheafPullbackIso f.left J).inv ≫
    (Scheme.Modules.pullback f.left).map (grassmannUniversalProjection k J n))
  infer_instance

/-- Actual pullback of the universal quotient supplies a kernel on every test scheme. -/
def grassmannKernelPullback (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ grassmannian k J n) : GrassmannPoint T.left J n :=
  ⟨Subobject.mk (kernel.ι (grassmannProjectionPullback k J n T f)), by
    letI : Epi (grassmannUniversalProjection k J n) :=
      show Epi (cokernel.π (grassmannUniversalKernel k J n).arrow) from inferInstance
    letI : Epi (grassmannProjectionPullback k J n T f) := by
      change Epi ((coordinateSheafPullbackIso f.left J).inv ≫
        (Scheme.Modules.pullback f.left).map (grassmannUniversalProjection k J n))
      infer_instance
    exact ((grassmannUniversalQuotient_rank k J n).pullback (f := f.left)).ofIso
      (quotientKernelIso (grassmannProjectionPullback k J n T f)).symm⟩

/-- Pulling the actual universal cokernel quotient or the original marked
quotient produces the same relation subobject on every test scheme. -/
private theorem grassmannKernelPullback_eq_marked (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ grassmannian k J n) :
    grassmannKernelPullback k J n T f = grassmannOfMarked J n
      ((RealizationFamilies.Marked.schemeMarkedPullback (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) f.left (grassmannian k J n).hom).obj
          (RealizationFamilies.Marked.universalMarked (grassmannLaws k)
            (fun _ => Nat.card J) (fun _ => n))) := by
  exact grassmannPointPullback_ofMarked f.left (grassmannian k J n).hom J n
    (RealizationFamilies.Marked.universalMarked (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n))

/-- The actual universal quotient bijection agrees with the existing
marked-scheme bijection after taking its actual quotient kernel. -/
private theorem grassmannKernelPullback_eq_class (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ grassmannian k J n) :
    grassmannKernelPullback k J n T f = grassmannMarkEquiv T.hom J n
      (RealizationFamilies.Marked.markedSchemePointEquiv (grassmannLaws k)
        (fun _ => Nat.card J) (fun _ => n) T.left T.hom f) := by
  rw [grassmannKernelPullback_eq_marked]
  change _ = grassmannMarkEquiv T.hom J n
    (RealizationFamilies.Marked.markedSchemePointEquiv (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) T.left T.hom f)
  rcases T with ⟨T, ⟨⟨⟩⟩, b⟩
  rcases f with ⟨a, right, comm⟩
  dsimp only at a right comm ⊢
  have hw : a ≫ (grassmannian k J n).hom = b := by
    simpa using comm
  subst b
  have universal := RealizationFamilies.Marked.markedSchemePointEquiv_universal
    (grassmannLaws k) (fun _ => Nat.card J) (fun _ => n) T
    (a ≫ (grassmannian k J n).hom) (Over.homMk a rfl)
  have read := eq_of_heq universal
  change _ = grassmannMarkEquiv (a ≫ (grassmannian k J n).hom) J n
    (RealizationFamilies.Marked.markedSchemePointEquiv (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) T _ _)
  have morphism :
      ({ left := a, right := right, w := comm } :
        Over.mk (a ≫ (grassmannian k J n).hom) ⟶ grassmannian k J n) =
      Over.homMk a rfl := Over.OverMorphism.ext rfl
  rw [morphism, read, grassmannMarkEquiv_markClass]
  rfl

/-- The quotient Grassmann scheme represents the actual kernel/quotient functor on every test scheme. -/
def grassmannHomEquiv (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) : (T ⟶ grassmannian k J n) ≃ GrassmannPoint T.left J n :=
  Equiv.ofBijective (grassmannKernelPullback k J n T) (by
    let E := (RealizationFamilies.Marked.markedSchemePointEquiv (grassmannLaws k)
      (fun _ => Nat.card J) (fun _ => n) T.left T.hom).trans
        (grassmannMarkEquiv T.hom J n)
    have equal : grassmannKernelPullback k J n T = E.toFun :=
      funext (grassmannKernelPullback_eq_class k J n T)
    rw [equal]
    exact E.bijective)

/-- The inverse Grassmann classifier recovers the original actual quotient
sheaf. Its kernel equality is generated by the representing equivalence,
so no comparison certificate is supplied by the caller. -/
def grassmannHomEquivSymmQuotientIso (k : Type u) [CommRing k]
    (J : Type u) [Finite J] (n : ℕ) (T : Over (Spec (CommRingCat.of k)))
    (K : GrassmannPoint T.left J n) :
    (Scheme.Modules.pullback ((grassmannHomEquiv k J n T).symm K).left).obj
      (grassmannUniversalQuotient k J n) ≅ cokernel K.val.arrow := by
  let f := (grassmannHomEquiv k J n T).symm K
  letI := grassmannProjectionPullback_epi k J n T f
  exact quotientIsoOfKernelEq (grassmannProjectionPullback k J n T f) K.val
    (congrArg Subtype.val ((grassmannHomEquiv k J n T).apply_symm_apply K))

/-- The inverse Grassmann classifier's quotient comparison preserves the
actual pulled universal projection and the original cokernel projection. -/
theorem grassmannHomEquivSymmQuotientIso_projection
    (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ)
    (T : Over (Spec (CommRingCat.of k))) (K : GrassmannPoint T.left J n) :
    grassmannProjectionPullback k J n T ((grassmannHomEquiv k J n T).symm K) ≫
      (grassmannHomEquivSymmQuotientIso k J n T K).hom = cokernel.π K.val.arrow := by
  let f := (grassmannHomEquiv k J n T).symm K
  letI := grassmannProjectionPullback_epi k J n T f
  exact quotientIsoOfKernelEq_projection (grassmannProjectionPullback k J n T f) K.val
    (congrArg Subtype.val ((grassmannHomEquiv k J n T).apply_symm_apply K))

/-- Theorem 6.12's Grassmann specialization is natural on every test
scheme: precomposition pulls back the actual universal locally free quotient. -/
theorem grassmannHomEquiv_natural (J : Type u) [Finite J] (n : ℕ)
    (b : X ⟶ Spec (CommRingCat.of k)) (a : Y ⟶ X)
    (f : Over.mk b ⟶ grassmannian k J n) :
    grassmannHomEquiv k J n (Over.mk (a ≫ b)) ((Over.homMk a rfl) ≫ f) =
      grassmannPointPullback a J n (grassmannHomEquiv k J n (Over.mk b) f) := by
  let P := grassmannLaws k
  let m : grassmannSignature.{u}.SortType → ℕ := fun _ => Nat.card J
  let r : grassmannSignature.{u}.SortType → ℕ := fun _ => n
  let x := RealizationFamilies.Marked.markedSchemePointEquiv P m r X b f
  calc
    grassmannHomEquiv k J n (Over.mk (a ≫ b)) ((Over.homMk a rfl) ≫ f) =
        grassmannMarkEquiv (a ≫ b) J n
          (RealizationFamilies.Marked.markedSchemePointEquiv P m r Y (a ≫ b)
            ((Over.homMk a rfl) ≫ f)) :=
      grassmannKernelPullback_eq_class k J n _ _
    _ = grassmannMarkEquiv (a ≫ b) J n
        (RealizationFamilies.Marked.markPullback P m r a b x) :=
      congrArg (grassmannMarkEquiv (a ≫ b) J n)
        (RealizationFamilies.Marked.markedSchemePointEquiv_natural P m r a b f)
    _ = grassmannPointPullback a J n (grassmannMarkEquiv b J n x) :=
      grassmannMarkEquiv_natural a b J n x
    _ = grassmannPointPullback a J n (grassmannHomEquiv k J n (Over.mk b) f) :=
      congrArg (grassmannPointPullback a J n) (grassmannKernelPullback_eq_class k J n _ f).symm

/-- Actual global sections of the pulled universal quotient, with scalars transported by `ΓSpecIso`. -/
def grassmannAffineQuotient (J : Type u) [Finite J] (n : ℕ) (c : k →+* R)
    (f : Over.mk (Spec.map (CommRingCat.ofHom c)) ⟶ grassmannian k J n) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).obj
    (((Scheme.Modules.pullback f.left).obj (grassmannUniversalQuotient k J n)).val.obj (op ⊤))

/-- The canonical affine counit recovers a finite locally free quotient
from its actual global sections over the original coefficient ring. -/
private def affineQuotientCounitIso {A : CommRingCat.{u}}
    {M : (Spec A).Modules} {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) :
    tilde ((moduleSpecΓFunctor (R := A)).obj M) ≅ M := by
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := A) M) := (isIso_fromTildeΓ_iff (R := A)).mpr
    (RealizationFamilies.affineModule_tilde_essImage (R := A) M
      (hM.1.quasiCoherent ⟨⊤, isAffineOpen_top _⟩))
  exact asIso (Scheme.Modules.fromTildeΓ (R := A) M)

/-- Full faithfulness reads an actual quotient map in the fixed original
free affine coordinates, with no choice of carrier basis. -/
private def affineProjectionCoefficient {A : CommRingCat.{u}}
    (J : Type u) {M : (Spec A).Modules} {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) (q : coordinateSheaf _ J ⟶ M) :
    ModuleCat.of A (J →₀ A) ⟶ (moduleSpecΓFunctor (R := A)).obj M :=
  (tilde.fullyFaithfulFunctor (R := A)).preimage
    ((tildeFinsupp (R := A) J).hom ≫ q ≫ (affineQuotientCounitIso hM).inv)

/-- The coefficient map recovers the original quotient sheaf map under
the canonical affine source and counit comparisons. -/
private theorem affineProjectionCoefficient_map {A : CommRingCat.{u}}
    (J : Type u) {M : (Spec A).Modules} {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) (q : coordinateSheaf _ J ⟶ M) :
    (tilde.functor A).map (affineProjectionCoefficient J hM q) =
      (tildeFinsupp (R := A) J).hom ≫ q ≫ (affineQuotientCounitIso hM).inv :=
  (tilde.fullyFaithfulFunctor (R := A)).map_preimage _

/-- Full faithfulness and the affine counit reflect quotient epimorphy to coefficients. -/
private instance affineProjectionCoefficient_epi {A : CommRingCat.{u}}
    (J : Type u) {M : (Spec A).Modules} {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) (q : coordinateSheaf _ J ⟶ M) [Epi q] :
    Epi (affineProjectionCoefficient J hM q) := by
  let T := tilde.functor A
  haveI : Epi (T.map (affineProjectionCoefficient J hM q)) := by
    rw [affineProjectionCoefficient_map]
    infer_instance
  letI : T.Faithful := (tilde.fullyFaithfulFunctor (R := A)).faithful
  exact T.epi_of_epi_map inferInstance

/-- The affine quotient point retains the actual coefficient kernel and
transports finite projectivity and rank through the quotient recovery isomorphism. -/
private def affineQuotientPoint {A : CommRingCat.{u}}
    (J : Type u) {M : (Spec A).Modules} {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) (q : coordinateSheaf _ J ⟶ M) [Epi q] :
    Module.Grassmannian A (J →₀ A) n := by
  let Q := (moduleSpecΓFunctor (R := A)).obj M
  let l := (affineProjectionCoefficient J hM q).hom
  have onto : Function.Surjective l := (ModuleCat.epi_iff_surjective _).mp inferInstance
  let e := l.quotKerEquivOfSurjective onto
  have properties := (affineTilde_finiteLocallyFreeOfRank_iff Q n).mp
    (hM.ofIso (affineQuotientCounitIso hM).symm)
  letI : Module.Finite A Q :=
    (CoefficientDescent.finiteLocallyFree_iff_finite_projective.mp properties.1).1
  letI : Module.Projective A Q :=
    (CoefficientDescent.finiteLocallyFree_iff_finite_projective.mp properties.1).2
  exact {
    toSubmodule := LinearMap.ker l
    finite_quotient := Module.Finite.equiv e.symm
    projective_quotient := Module.Projective.of_equiv e.symm
    rankAtStalk_eq := fun p =>
      (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans (properties.2 p) }

/-- On an affine spectrum, the actual cokernel projection gives the
ordinary module Grassmannian point. -/
private def affineGrassmannPoint {A : CommRingCat.{u}}
    (J : Type u) (n : ℕ) (K : GrassmannPoint (Spec A) J n) :
    Module.Grassmannian A (J →₀ A) n :=
  affineQuotientPoint J K.property (cokernel.π K.val.arrow)

/-- A module quotient yields the actual associated quotient sheaf and
its actual relation subobject in the original free sheaf. -/
private def sheafGrassmannPoint {A : CommRingCat.{u}}
    (J : Type u) (n : ℕ) (N : Module.Grassmannian A (J →₀ A) n) :
    GrassmannPoint (Spec A) J n := by
  let p : ModuleCat.of A (J →₀ A) ⟶ ModuleCat.of A ((J →₀ A) ⧸ N.toSubmodule) :=
    ModuleCat.ofHom N.toSubmodule.mkQ
  let q := (tildeFinsupp (R := A) J).inv ≫ (tilde.functor A).map p
  haveI : Epi p := (ModuleCat.epi_iff_surjective _).mpr N.toSubmodule.mkQ_surjective
  haveI : Epi ((tilde.functor A).map p) := inferInstance
  haveI : Epi q := by
    dsimp only [q]
    exact epi_comp _ _
  have h : IsFiniteLocallyFreeOfRank (tilde (ModuleCat.of A ((J →₀ A) ⧸ N.toSubmodule))) n :=
    (affineTilde_finiteLocallyFreeOfRank_iff _ n).mpr
      ⟨CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
        ⟨inferInstance, inferInstance⟩, N.rankAtStalk_eq⟩
  exact ⟨Subobject.mk (kernel.ι q), h.ofIso (quotientKernelIso q).symm⟩

/-- Reading an actual affine quotient commutes with postcomposition,
by naturality of the canonical tilde/global-sections counit. -/
private theorem affineProjectionCoefficient_comp {A : CommRingCat.{u}}
    (J : Type u) {M N : (Spec A).Modules} {m n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M m) (hN : IsFiniteLocallyFreeOfRank N n)
    (q : coordinateSheaf _ J ⟶ M) (g : M ⟶ N) :
    affineProjectionCoefficient J hM q ≫ (moduleSpecΓFunctor (R := A)).map g =
      affineProjectionCoefficient J hN (q ≫ g) := by
  let T := tilde.functor A
  let G := moduleSpecΓFunctor (R := A)
  have natural : T.map (G.map g) ≫ (affineQuotientCounitIso hN).hom =
      (affineQuotientCounitIso hM).hom ≫ g :=
    Scheme.Modules.fromTildeΓNatTrans.naturality g
  have inverse : (affineQuotientCounitIso hM).inv ≫ T.map (G.map g) =
      g ≫ (affineQuotientCounitIso hN).inv := by
    apply (cancel_mono (affineQuotientCounitIso hN).hom).mp
    rw [Category.assoc, natural, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (tilde.fullyFaithfulFunctor (R := A)).map_injective
  rw [Functor.map_comp, affineProjectionCoefficient_map, affineProjectionCoefficient_map]
  simpa only [Category.assoc] using congrArg (fun f => (tildeFinsupp (R := A) J).hom ≫ q ≫ f) inverse

/-- Isomorphic actual quotient targets have exactly the same coefficient
relation submodule. This includes the abelian kernel/cokernel normalization. -/
private theorem affineQuotientPoint_comp_iso {A : CommRingCat.{u}}
    (J : Type u) {M N : (Spec A).Modules} {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) (hN : IsFiniteLocallyFreeOfRank N n)
    (q : coordinateSheaf _ J ⟶ M) [Epi q] (e : M ≅ N) :
    affineQuotientPoint J hN (q ≫ e.hom) = affineQuotientPoint J hM q := by
  apply Module.Grassmannian.ext
  ext x
  change (affineProjectionCoefficient J hN (q ≫ e.hom)).hom x = 0 ↔
    (affineProjectionCoefficient J hM q).hom x = 0
  rw [← affineProjectionCoefficient_comp J hM hN q e.hom]
  exact ((moduleSpecΓFunctor (R := A)).mapIso e).toLinearEquiv.map_eq_zero_iff

/-- Equal coefficient relation submodules give equal original relation
subobjects, through the fully faithful associated-sheaf functor. -/
private theorem affineGrassmannPoint_injective {A : CommRingCat.{u}}
    (J : Type u) (n : ℕ) : Function.Injective (affineGrassmannPoint (A := A) J n) := by
  intro K L equal
  let qK := cokernel.π K.val.arrow
  let qL := cokernel.π L.val.arrow
  let a := (affineProjectionCoefficient J K.property qK).hom
  let b := (affineProjectionCoefficient J L.property qL).hom
  have ha : Function.Surjective a := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hb : Function.Surjective b := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have kernels : LinearMap.ker a = LinearMap.ker b := congrArg Module.Grassmannian.toSubmodule equal
  let e := (a.quotKerEquivOfSurjective ha).symm.trans
    ((Submodule.quotEquivOfEq _ _ kernels).trans (b.quotKerEquivOfSurjective hb))
  have preserves (x : J →₀ A) : e (a x) = b x := by
    simp only [e, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  let ce := e.toModuleIso
  let T := tilde.functor A
  let E := (affineQuotientCounitIso K.property).symm ≪≫
    T.mapIso ce ≪≫ affineQuotientCounitIso L.property
  have coefficients : affineProjectionCoefficient J K.property qK ≫ ce.hom =
      affineProjectionCoefficient J L.property qL := ModuleCat.hom_ext (LinearMap.ext preserves)
  have mapped := congrArg T.map coefficients
  rw [Functor.map_comp, affineProjectionCoefficient_map, affineProjectionCoefficient_map] at mapped
  have quotients : qK ≫ E.hom = qL := by
    apply (cancel_epi (tildeFinsupp (R := A) J).hom).mp
    apply (cancel_mono (affineQuotientCounitIso L.property).inv).mp
    simpa only [E, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapIso_hom] using mapped
  apply Subtype.ext
  have h := kernelSubobject_comp_mono qK E.hom
  have h' : kernelSubobject qL = kernelSubobject qK := by
    simpa only [quotients] using h
  exact (kernelSubobject_cokernel K.val).symm.trans
    (h'.symm.trans (kernelSubobject_cokernel L.val))

/-- Every finite projective module quotient of the prescribed rank is
recovered by its associated quotient sheaf, including zero coefficient rings. -/
private theorem affineGrassmannPoint_surjective {A : CommRingCat.{u}}
    (J : Type u) (n : ℕ) : Function.Surjective (affineGrassmannPoint (A := A) J n) := by
  intro N
  let p : ModuleCat.of A (J →₀ A) ⟶ ModuleCat.of A ((J →₀ A) ⧸ N.toSubmodule) :=
    ModuleCat.ofHom N.toSubmodule.mkQ
  haveI : Epi p := (ModuleCat.epi_iff_surjective _).mpr N.toSubmodule.mkQ_surjective
  let T := tilde.functor A
  let q := (tildeFinsupp (R := A) J).inv ≫ T.map p
  haveI : Epi ((tilde.functor A).map p) := inferInstance
  haveI : Epi q := by
    dsimp only [q]
    exact epi_comp _ _
  let K := sheafGrassmannPoint J n N
  let e := quotientKernelIso q
  let c := affineQuotientCounitIso K.property
  let ce := (tilde.fullyFaithfulFunctor (R := A)).preimageIso (c ≪≫ e)
  have coefficients : affineProjectionCoefficient J K.property (cokernel.π K.val.arrow) ≫ ce.hom = p := by
    apply (tilde.fullyFaithfulFunctor (R := A)).map_injective
    rw [Functor.map_comp, affineProjectionCoefficient_map,
      Functor.FullyFaithful.preimageIso_hom,
      (tilde.fullyFaithfulFunctor (R := A)).map_preimage]
    change ((tildeFinsupp (R := A) J).hom ≫ cokernel.π (Subobject.mk (kernel.ι q)).arrow ≫ c.inv) ≫
      (c.hom ≫ e.hom) = T.map p
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (tildeFinsupp (R := A) J).hom ≫
      (cokernel.π (Subobject.mk (kernel.ι q)).arrow ≫ (quotientKernelIso q).hom) = T.map p
    rw [quotientKernelIso_π]
    exact Iso.hom_inv_id_assoc (tildeFinsupp (R := A) J) _
  refine ⟨K, Module.Grassmannian.ext ?_⟩
  ext x
  change (affineProjectionCoefficient J K.property (cokernel.π K.val.arrow)).hom x = 0 ↔ x ∈ N.toSubmodule
  have comparison := congrArg (fun f : ModuleCat.of A (J →₀ A) ⟶ _ => f x) coefficients
  change ce.hom ((affineProjectionCoefficient J K.property (cokernel.π K.val.arrow)).hom x) =
    (Submodule.Quotient.mk x : (J →₀ A) ⧸ N.toSubmodule) at comparison
  rw [← Submodule.Quotient.mk_eq_zero, ← comparison]
  exact ce.toLinearEquiv.map_eq_zero_iff.symm

/-- The affine associated-sheaf comparison identifies the actual locally
free quotient functor with mathlib's module Grassmannian. -/
private def affineGrassmannEquiv {A : CommRingCat.{u}} (J : Type u) (n : ℕ) :
    GrassmannPoint (Spec A) J n ≃ Module.Grassmannian A (J →₀ A) n :=
  Equiv.ofBijective (affineGrassmannPoint J n)
    ⟨affineGrassmannPoint_injective J n, affineGrassmannPoint_surjective J n⟩

/-- The actual pulled universal quotient map in its fixed free affine coordinates. -/
def grassmannAffineQuotientMap (J : Type u) [Finite J] (n : ℕ) (c : k →+* R)
    (f : Over.mk (Spec.map (CommRingCat.ofHom c)) ⟶ grassmannian k J n) :
    (J →₀ R) →ₗ[R] grassmannAffineQuotient J n c f :=
  (affineProjectionCoefficient J
    ((grassmannUniversalQuotient_rank k J n).pullback (f := f.left))
    (grassmannProjectionPullback k J n _ f)).hom

/-- On every coefficient algebra, the scheme's actual quotient functor is mathlib's Grassmannian. -/
def grassmannAffinePointsEquiv (J : Type u) [Finite J] (n : ℕ) (c : k →+* R) :
    (Over.mk (Spec.map (CommRingCat.ofHom c)) ⟶ grassmannian k J n) ≃
      Module.Grassmannian R (J →₀ R) n :=
  Equiv.ofBijective (fun f => by
    letI := grassmannProjectionPullback_epi k J n _ f
    exact affineQuotientPoint J
      ((grassmannUniversalQuotient_rank k J n).pullback (f := f.left))
      (grassmannProjectionPullback k J n _ f)) (by
      let T := Over.mk (Spec.map (CommRingCat.ofHom c))
      let E := (grassmannHomEquiv k J n T).trans (affineGrassmannEquiv J n)
      have equal : (fun f : T ⟶ grassmannian k J n => by
          letI := grassmannProjectionPullback_epi k J n T f
          exact affineQuotientPoint J
            ((grassmannUniversalQuotient_rank k J n).pullback (f := f.left))
            (grassmannProjectionPullback k J n T f)) = E.toFun := by
        funext f
        let h := (grassmannUniversalQuotient_rank k J n).pullback (f := f.left)
        let K := grassmannKernelPullback k J n T f
        let q := grassmannProjectionPullback k J n T f
        letI : Epi q := grassmannProjectionPullback_epi k J n T f
        have result := affineQuotientPoint_comp_iso J K.property h
          (cokernel.π K.val.arrow) (quotientKernelIso q)
        change affineQuotientPoint J h q = affineQuotientPoint J K.property (cokernel.π K.val.arrow)
        have projection : cokernel.π K.val.arrow ≫ (quotientKernelIso q).hom = q :=
          quotientKernelIso_π q
        simpa only [projection] using result
      rw [equal]
      exact E.bijective)

/-- The mathlib Grassmannian point is precisely the kernel of the actual universal affine quotient. -/
theorem grassmannAffinePointsEquiv_kernel (J : Type u) [Finite J] (n : ℕ) (c : k →+* R)
    (f : Over.mk (Spec.map (CommRingCat.ofHom c)) ⟶ grassmannian k J n) :
    (grassmannAffinePointsEquiv J n c f).toSubmodule = LinearMap.ker (grassmannAffineQuotientMap J n c f) :=
  rfl

/-- Rank greater than the number of named generators gives the actual empty scheme, including zero bases. -/
def grassmannianEmptyIso (k : Type u) [CommRing k] (J : Type u) [Finite J] (n : ℕ)
    (h : Nat.card J < n) : grassmannian k J n ≅ Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))) := by
  classical
  have noChart : IsEmpty (RealizationFamilies.Marked.ChartIndex
      (sig := grassmannSignature.{u}) (fun _ => Nat.card J) (fun _ => n)) := by
    refine ⟨fun I => ?_⟩
    have card := Fintype.card_le_of_injective (I PUnit.unit) (I PUnit.unit).injective
    have le : n ≤ Nat.card J := by simpa only [Fintype.card_fin] using card
    exact (Nat.not_lt_of_ge le) h
  letI := noChart
  let D := RealizationFamilies.Marked.markedGlueData (grassmannLaws k)
    (fun _ => Nat.card J) (fun _ => n)
  letI : IsEmpty (grassmannian k J n).left := ⟨fun x => by
    obtain ⟨i, _, _⟩ := D.ι_jointly_surjective x
    exact noChart.false i⟩
  let initial := isInitialOfIsEmpty (X := (grassmannian k J n).left)
  exact Over.isoMk (initial.uniqueUpToIso emptyIsInitial)
    (initial.hom_ext _ _)

/-- Rank zero gives the unique zero quotient, represented by the base scheme. -/
def grassmannianZeroIso (k : Type u) [CommRing k] (J : Type u) [Finite J] :
    grassmannian k J 0 ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) := by
  classical
  let P := grassmannLaws k
  let m : grassmannSignature.{u}.SortType → ℕ := fun _ => Nat.card J
  let r : grassmannSignature.{u}.SortType → ℕ := fun _ => 0
  let I : RealizationFamilies.Marked.ChartIndex (sig := grassmannSignature.{u}) m r :=
    fun _ => OrderEmbedding.ofIsEmpty
  have unique (i : RealizationFamilies.Marked.ChartIndex (sig := grassmannSignature.{u}) m r) : i = I := by
    funext s
    ext a
    exact Fin.elim0 a
  let D := RealizationFamilies.Marked.markedGlueData P m r
  let f := RealizationFamilies.Marked.chartInclusion P m r I
  haveI : Epi f.base := (TopCat.epi_iff_surjective _).mpr (by
    intro x
    obtain ⟨i, y, equal⟩ := D.ι_jointly_surjective x
    have hi := unique i
    subst i
    exact ⟨y, equal⟩)
  haveI : IsOpenImmersion f :=
    show IsOpenImmersion (D.ι I) from inferInstance
  haveI : IsIso f := IsOpenImmersion.isIso f
  have lawIdeal : RealizationFamilies.Marked.chartLawIdeal r I P = ⊥ := by
    apply le_antisymm _ bot_le
    rw [RealizationFamilies.Marked.chartLawIdeal_le_iff]
    rintro (⟨l, i, j⟩ | ⟨l, j, v⟩) <;> exact nomatch l
  letI : IsEmpty (RealizationFamilies.Marked.ChartVariable I) := ⟨fun z => by
    rcases z with (⟨s, a, j⟩ | ⟨op, _⟩)
    · exact Fin.elim0 a
    · rcases op with (e | e) <;> exact nomatch e⟩
  let e : RealizationFamilies.Marked.ChartRing r I P ≃ₐ[k] k :=
    ((Ideal.quotientEquivAlgOfEq k lawIdeal).trans
      (AlgEquiv.quotientBot k (RealizationFamilies.Marked.ChartAmbient k I))).trans
        (MvPolynomial.isEmptyAlgEquiv k _)
  let baseIso := Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  have baseIso_hom : baseIso.hom = RealizationFamilies.Marked.chartBase P m r I := by
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun a => (e.symm.commutes a).symm)
  let h := (asIso f).symm ≪≫ baseIso
  refine Over.isoMk h ?_
  change inv f ≫ baseIso.hom ≫ 𝟙 _ = _
  rw [Category.comp_id, baseIso_hom]
  rw [← RealizationFamilies.Marked.chartInclusion_base P m r I]
  exact IsIso.inv_hom_id_assoc f _


end
end SHIGURE.MinimalScheme
