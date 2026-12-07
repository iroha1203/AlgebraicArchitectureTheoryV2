import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPointModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport

/-! # Original Pi GL comparisons on arbitrary scheme overlaps

An original coordinate point is realized on its own spectrum. On an
arbitrary overlap, the Gamma-Spec adjunction supplies the original
coefficient maps. The supplied original GL matrices compare the coefficient
changes of those two points. Existing spectrum classification constructs
the lawful endpoint, which is pulled back and transported to the two
original scheme pullbacks. No descended object, overlap endpoint or new
primitive preservation proof is an input.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePairwiseFrames
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open RealizationFamilies

variable {X Y : Scheme.{u}} {sig : Signature.{u}}
  (rank : sig.SortType → ℕ)
  (E F : sig.SortType → X.Modules)
  (source : ∀ s, Marked.freeModuleSheaf X (rank s) ≅ E s)
  (target : ∀ s, Marked.freeModuleSheaf X (rank s) ≅ F s)

/-- Reconstructing the original GL after coefficient pullback is the actual
pullback of the same carrier isomorphism in the canonical pulled frames. -/
theorem framedGL_pullback (f : Y ⟶ X)
    (G : PolynomialBasisFamily Γ(X, ⊤) rank) (s : sig.SortType) :
    ((freeChartCarrierIsoBasisEquiv (X := Y) rank
      (fun s => (Scheme.Modules.pullback f).obj (E s))
      (fun s => (Scheme.Modules.pullback f).obj (F s))
      (canonicalPulledFrame rank E source f)
      (canonicalPulledFrame rank F target f)).symm
        (PolynomialBasisFamily.mapRing f.appTop.hom G) s).hom =
      (Scheme.Modules.pullback f).map
        (((freeChartCarrierIsoBasisEquiv rank E F source target).symm G s).hom) := by
  have automorphism := congrFun (polynomialBasisSheafAutomorphism_pullback f rank G) s
  change ((canonicalPulledFrame rank E source f s).symm ≪≫
    polynomialBasisSheafAutomorphismMulEquiv Y rank
      (PolynomialBasisFamily.mapRing f.appTop.hom G) s ≪≫
        canonicalPulledFrame rank F target f s).hom =
      (Scheme.Modules.pullback f).map
        (((source s).symm ≪≫ polynomialBasisSheafAutomorphismMulEquiv X rank G s ≪≫ target s).hom)
  rw [automorphism]
  simp only [canonicalPulledFrame, RealizationFamilies.Quotient.freeSheafAutomorphismPullback,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Successive canonical frames agree with the original composite frame
through the actual module pullback composition isomorphism. -/
theorem pulledFrame_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (s : sig.SortType) :
    canonicalPulledFrame rank
        (fun t => (Scheme.Modules.pullback f).obj (E t))
        (canonicalPulledFrame rank E source f) g s ≪≫
      (Scheme.Modules.pullbackComp g f).app (E s) =
        canonicalPulledFrame rank E source (g ≫ f) s := by
  apply Iso.ext
  have natural := (Scheme.Modules.pullbackComp g f).hom.naturality (source s).hom
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (source s).hom) ≫
      (Scheme.Modules.pullbackComp g f).hom.app (E s) =
    (Scheme.Modules.pullbackComp g f).hom.app (Marked.freeModuleSheaf X (rank s)) ≫
      (Scheme.Modules.pullback (g ≫ f)).map (source s).hom at natural
  simp only [canonicalPulledFrame, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Iso.app_hom, Category.assoc]
  rw [natural]
  have free := freeModuleSheafPullbackIso_inv_comp f g (rank s)
  simpa only [Category.assoc] using
    congrArg (fun h => h ≫ (Scheme.Modules.pullback (g ≫ f)).map (source s).hom) free

end SHIGURE.ConstrainedChanges.PolynomialCandidatePairwiseFrames

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

/-- Equality of the two whole native models transports their lawful GL
isomorphism while retaining its original forward and inverse state families. -/
private def transportNativeIso
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A A' B B' : NaturalModel R T rank}
    (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A' B') :
    NaturalLinearModelIso A B := by
  cases ha
  cases hb
  exact c

/-- Transporting the original model equalities preserves both whole
native state families before any concrete vertex is substituted. -/
private theorem transportNativeIso_state
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A A' B B' : NaturalModel R T rank}
    (ha : A = A') (hb : B = B') (c : NaturalLinearModelIso A' B') :
    (transportNativeIso ha hb c).toNaturalLinearStateIso = c.toNaturalLinearStateIso := by
  cases ha
  cases hb
  rfl

/-- The existing full endpoint classifier reconstructs exactly the native
GL carrier family, with arbitrary independent models and frames. -/
private theorem nativeEndpoint_carrier
    {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (d e : PrimitiveDegreeBounds T.signature)
    (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) T rank e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ B.str.carrier s)
    (c : NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel d A a)
      (SheafPolynomialModel.toSpecNaturalModel e B b)) :
    ((specFreeChartEndpointIsoEquiv d e A B a b).symm c).onSort =
      (specFreeChartCarrierIsoBasisEquiv rank A.str.carrier B.str.carrier a b).symm
        c.toNaturalLinearStateIso.toBasisFamily := rfl

/-- Whole model equality transports the same actual pullback object;
its source morphism equality is the original scheme equation. -/
private def modelPullbackCongr
    {X Y : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) {f g : Y ⟶ X} (same : f = g) :
    A.pullback f ≅ A.pullback g :=
  eqToIso (congrArg (fun h : Y ⟶ X => A.pullback h) same)

/-- Equal original scheme maps induce the ordinary module pullback
congruence on every carrier of the same whole model. -/
private theorem modelPullbackCongr_carrier
    {X Y : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) {f g : Y ⟶ X} (same : f = g)
    (s : T.signature.SortType) :
    (sheafPolynomialCarrier s).mapIso (modelPullbackCongr A same) =
      (Scheme.Modules.pullbackCongr same).app (A.str.carrier s) := by
  cases same
  apply Iso.ext
  rfl

/-- The model composition isomorphism retains the actual ordinary
module pullback comparison on the same independent carrier. -/
private theorem modelPullbackComp_carrier
    {X Y Z : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (f : Y ⟶ X) (g : Z ⟶ Y)
    (s : T.signature.SortType) :
    (sheafPolynomialCarrier s).mapIso (A.pullbackCompIso f g) =
      (Scheme.Modules.pullbackComp g f).app (A.str.carrier s) := by
  apply Iso.ext
  exact A.pullbackCompIso_hom_onSort f g s

/-- The Gamma-Spec unit factors every original map to an affine spectrum
through its original global-section ring map. -/
theorem originalAffineFactor {Y : Scheme.{u}} {R : CommRingCat.{u}}
    (p : Y ⟶ Spec R) :
    Y.toSpecΓ ≫ Spec.map (SHIGURE.specGlobalHom p) = p := by
  change (ΓSpec.adjunction.homEquiv Y (op R)) (SHIGURE.specGlobalHom p).op = p
  exact SHIGURE.specGlobalHom.symm_apply_apply p

/-- Equal original scheme maps transport the canonical free frame
through the same ordinary module pullback congruence. -/
private theorem pulledFrame_congr
    {X Y : Scheme.{u}} {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E : sig.SortType → X.Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (rank s) ≅ E s)
    {f g : Y ⟶ X} (same : f = g) (s : sig.SortType) :
    canonicalPulledFrame rank E a f s ≪≫
        (Scheme.Modules.pullbackCongr same).app (E s) =
      canonicalPulledFrame rank E a g s := by
  cases same
  apply Iso.ext
  change (canonicalPulledFrame rank E a f s).hom ≫ 𝟙 _ =
    (canonicalPulledFrame rank E a f s).hom
  exact Category.comp_id _

/-- A specified Gamma-Spec factorization transports the two-step free
frame using its actual coefficient map. The original scheme equality is
consumed before specializing to any whole polynomial model. -/
private theorem factorFrame
    {R : Type u} [CommRing R] {Y : Scheme.{u}} {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E : sig.SortType → (Spec (.of R)).Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (f : R →+* Γ(Y, ⊤)) (p : Y ⟶ Spec (.of R))
    (same : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = p) (s : sig.SortType) :
    canonicalPulledFrame rank E a p s =
      canonicalPulledFrame rank
          (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
          (canonicalPulledFrame rank E a (Spec.map (CommRingCat.ofHom f))) Y.toSpecΓ s ≪≫
        (Scheme.Modules.pullbackComp Y.toSpecΓ (Spec.map (CommRingCat.ofHom f))).app (E s) ≪≫
          (Scheme.Modules.pullbackCongr same).app (E s) := by
  have combined := PolynomialCandidatePairwiseFrames.pulledFrame_comp rank E a
    (Spec.map (CommRingCat.ofHom f)) Y.toSpecΓ s
  have identified := pulledFrame_congr rank E a same s
  exact identified.symm.trans (by
    simpa only [Iso.trans_assoc] using congrArg
      (fun e => e ≪≫ (Scheme.Modules.pullbackCongr same).app (E s)) combined.symm)

/-- Pulling the scalar-normalized original GL along the Gamma-Spec unit
returns the original global-section matrix, including rank zero. -/
private theorem gammaBasis_cancel {Y : Scheme.{u}} {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (G : PolynomialBasisFamily Γ(Y, ⊤) rank) :
    PolynomialBasisFamily.mapRing Y.toSpecΓ.appTop.hom
      (PolynomialBasisFamily.mapRing
        (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G) = G := by
  funext s
  apply Units.ext
  funext i j
  change Y.toSpecΓ.appTop.hom
    ((Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm (G s i j)) = G s i j
  rw [Scheme.toSpecΓ_appTop]
  exact (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- Scalar-normalized GL reconstruction commutes with the two original
Gamma-Spec factorizations, for independent module carriers and frames.
All frame algebra is checked before a polynomial model is substituted. -/
private theorem factorizedCarrierGL
    {R S : Type u} [CommRing R] [CommRing S]
    {Y : Scheme.{u}} {sig : Signature.{u}} (rank : sig.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (F : sig.SortType → (Spec (.of S)).Modules)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of S)) (rank s) ≅ F s)
    (f : R →+* Γ(Y, ⊤)) (g : S →+* Γ(Y, ⊤))
    (p : Y ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S))
    (hp : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = p)
    (hq : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g) = q)
    (G : PolynomialBasisFamily Γ(Y, ⊤) rank) (s : sig.SortType) :
    ((Scheme.Modules.pullbackCongr hp).app (E s)).inv ≫
      ((Scheme.Modules.pullbackComp Y.toSpecΓ (Spec.map (CommRingCat.ofHom f))).app (E s)).inv ≫
      (Scheme.Modules.pullback Y.toSpecΓ).map
        (((specFreeChartCarrierIsoBasisEquiv (R := Γ(Y, ⊤)) rank
          (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
          (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom g))).obj (F t))
          (canonicalPulledFrame rank E a (Spec.map (CommRingCat.ofHom f)))
          (canonicalPulledFrame rank F b (Spec.map (CommRingCat.ofHom g)))).symm G s).hom) ≫
      ((Scheme.Modules.pullbackComp Y.toSpecΓ (Spec.map (CommRingCat.ofHom g))).app (F s)).hom ≫
      ((Scheme.Modules.pullbackCongr hq).app (F s)).hom =
        (canonicalPulledFrame rank E a p s).inv ≫
          (polynomialBasisSheafAutomorphismMulEquiv Y rank G s).hom ≫
          (canonicalPulledFrame rank F b q s).hom := by
  let af := canonicalPulledFrame rank E a (Spec.map (CommRingCat.ofHom f))
  let bg := canonicalPulledFrame rank F b (Spec.map (CommRingCat.ofHom g))
  let H := PolynomialBasisFamily.mapRing
    (Scheme.ΓSpecIso (.of Γ(Y, ⊤))).commRingCatIsoToRingEquiv.symm.toRingHom G
  have pulled := PolynomialCandidatePairwiseFrames.framedGL_pullback rank
    (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
    (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom g))).obj (F t))
    af bg Y.toSpecΓ H s
  change _ = (Scheme.Modules.pullback Y.toSpecΓ).map
    (((specFreeChartCarrierIsoBasisEquiv (R := Γ(Y, ⊤)) rank
      (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom f))).obj (E t))
      (fun t => (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom g))).obj (F t))
      af bg).symm G s).hom) at pulled
  have normalized := gammaBasis_cancel (Y := Y) rank G
  have source := factorFrame rank E a f p hp s
  have target := factorFrame rank F b g q hq s
  rw [← pulled, normalized]
  rw [source, target]
  simp only [freeChartCarrierIsoBasisEquiv, Equiv.coe_fn_symm_mk,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc, af, bg]

/-- Read the actual model conjugation and endpoint classifier before
substituting any diagram, coordinate point or concrete realized model. -/
private theorem factorizedModelGL
    {R S : Type u} [CommRing R] [CommRing S] {Y : Scheme.{u}} {V : Theory.{u}}
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} (d e : PrimitiveDegreeBounds V.signature)
    (A : SheafPolynomialModel (Spec (.of R)) V rank d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of S)) V rank e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of S)) (rank s) ≅ B.str.carrier s)
    (f : R →+* Γ(Y, ⊤)) (g : S →+* Γ(Y, ⊤))
    (p : Y ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S))
    (hp : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) = p)
    (hq : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g) = q)
    (c : NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel d
        (A.pullback (Spec.map (CommRingCat.ofHom f)))
        (canonicalPulledFrame rank A.str.carrier a (Spec.map (CommRingCat.ofHom f))))
      (SheafPolynomialModel.toSpecNaturalModel e
        (B.pullback (Spec.map (CommRingCat.ofHom g)))
        (canonicalPulledFrame rank B.str.carrier b (Spec.map (CommRingCat.ofHom g)))))
    (s : V.signature.SortType) :
    ((SheafPolynomialEndpointIso.conjugateByModelIso
      (A.pullbackCompIso (Spec.map (CommRingCat.ofHom f)) Y.toSpecΓ ≪≫
        modelPullbackCongr A hp).symm
      (B.pullbackCompIso (Spec.map (CommRingCat.ofHom g)) Y.toSpecΓ ≪≫
        modelPullbackCongr B hq).symm
      (((specFreeChartEndpointIsoEquiv d e
        (A.pullback (Spec.map (CommRingCat.ofHom f)))
        (B.pullback (Spec.map (CommRingCat.ofHom g)))
        (canonicalPulledFrame rank A.str.carrier a (Spec.map (CommRingCat.ofHom f)))
        (canonicalPulledFrame rank B.str.carrier b (Spec.map (CommRingCat.ofHom g)))).symm c).pullback
          Y.toSpecΓ)).onSort s).hom =
      (canonicalPulledFrame rank A.str.carrier a p s).inv ≫
        (polynomialBasisSheafAutomorphismMulEquiv Y rank
          c.toNaturalLinearStateIso.toBasisFamily s).hom ≫
        (canonicalPulledFrame rank B.str.carrier b q s).hom := by
  cases hp
  cases hq
  simp only [SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
    SheafPolynomialEndpointIso.pullback_onSort, nativeEndpoint_carrier,
    Functor.mapIso_trans, Functor.mapIso_symm, Iso.symm_symm_eq, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Interpretation.identity_onSort, Functor.mapIso_hom, Category.assoc,
    SheafPolynomialModel.pullback_str, SheafPolynomialStructure.pullback, sheafPolynomialCarrier]
  exact factorizedCarrierGL rank A.str.carrier B.str.carrier a b f g
    (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f))
    (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g)) rfl rfl
    c.toNaturalLinearStateIso.toBasisFamily s

/-- The canonical Gamma-Spec factorization identifies the actual two-step
pullback of one original model with its original scheme pullback. -/
def factorModelIso
    {R : Type u} [CommRing R] {Y : Scheme.{u}} {V : Theory.{u}}
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds V.signature}
    (A : SheafPolynomialModel (Spec (.of R)) V rank d) (p : Y ⟶ Spec (.of R)) :
    (A.pullback (Spec.map (SHIGURE.specGlobalHom p))).pullback Y.toSpecΓ ≅ A.pullback p :=
  A.pullbackCompIso (Spec.map (SHIGURE.specGlobalHom p)) Y.toSpecΓ ≪≫
    modelPullbackCongr A (originalAffineFactor p)

/-- The existing factorization iso identifies the same pulled free frame
on the two presentations of the original scheme pullback. -/
theorem factorModelIso_frame
    {R : Type u} [CommRing R] {Y : Scheme.{u}} {V : Theory.{u}}
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds V.signature}
    (A : SheafPolynomialModel (Spec (.of R)) V rank d)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (p : Y ⟶ Spec (.of R)) (s : V.signature.SortType) :
    canonicalPulledFrame rank (A.pullback (Spec.map (SHIGURE.specGlobalHom p))).str.carrier
        (canonicalPulledFrame rank A.str.carrier a (Spec.map (SHIGURE.specGlobalHom p)))
        Y.toSpecΓ s ≪≫ (sheafPolynomialCarrier s).mapIso (factorModelIso A p) =
      canonicalPulledFrame rank A.str.carrier a p s := by
  rw [factorModelIso, Functor.mapIso_trans, modelPullbackComp_carrier, modelPullbackCongr_carrier]
  simpa only [Iso.trans_assoc] using
    (factorFrame rank A.str.carrier a (SHIGURE.specGlobalHom p).hom p (originalAffineFactor p) s).symm

section SpectrumEndpoint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R)) (y : P.chart.Point (R := S))
  (f : R →ₐ[k] U) (g : S →ₐ[k] U)
  (c : WholeDiagramMatrixComparison
    ((P.chartPointCandidateEquiv x).mapCoefficients f).toSemantic
    ((P.chartPointCandidateEquiv y).mapCoefficients g).toSemantic)

/-- The original coefficient-changed GL comparison generates the lawful
endpoint between the actual pullbacks of the two original vertex models. -/
def affineEndpoint (v : P.shape.Vertex) :
    SheafPolynomialEndpointIso (Interpretation.identity (P.theory v))
      ((Realization.model (native P x) v).pullback (Spec.map (CommRingCat.ofHom f.toRingHom)))
      ((Realization.model (native P y) v).pullback (Spec.map (CommRingCat.ofHom g.toRingHom))) := by
  let A := Realization.model (native P x) v
  let B := Realization.model (native P y) v
  let a := canonicalPulledFrame (P.rank v) A.str.carrier (Realization.frame (native P x) v)
    (Spec.map (CommRingCat.ofHom f.toRingHom))
  let b := canonicalPulledFrame (P.rank v) B.str.carrier (Realization.frame (native P y) v)
    (Spec.map (CommRingCat.ofHom g.toRingHom))
  have first := SheafPolynomialModel.toSpecNaturalModel_pullback (R := R) (R' := U)
    (T := P.theory v) (rank := P.rank v) (P.degree v) A (Realization.frame (native P x) v) f.toRingHom
  have second := SheafPolynomialModel.toSpecNaturalModel_pullback (R := S) (R' := U)
    (T := P.theory v) (rank := P.rank v) (P.degree v) B (Realization.frame (native P y) v) g.toRingHom
  have source := first.trans ((congrArg
    (fun M : NaturalModel R (P.theory v) (P.rank v) => M.baseChange f.toRingHom)
    (Realization.model_recovers (native P x) v)).trans
      (CandidateDiagram.mapCoefficients_model (P.chartPointCandidateEquiv x) f v).symm)
  have target := second.trans ((congrArg
    (fun M : NaturalModel S (P.theory v) (P.rank v) => M.baseChange g.toRingHom)
    (Realization.model_recovers (native P y) v)).trans
      (CandidateDiagram.mapCoefficients_model (P.chartPointCandidateEquiv y) g v).symm)
  exact (specFreeChartEndpointIsoEquiv (R := U) (T := P.theory v) (rank := P.rank v)
    (P.degree v) (P.degree v)
    (A.pullback (Spec.map (CommRingCat.ofHom f.toRingHom)))
    (B.pullback (Spec.map (CommRingCat.ofHom g.toRingHom))) a b).symm
      (transportNativeIso source target (c.toNative.vertexIso v))

/-- The coefficient-changed original GL is read in the same canonical
pulled frames of the actual original vertex models. -/
theorem affineEndpoint_onSort (v : P.shape.Vertex) :
    (affineEndpoint P x y f g c v).onSort =
      (specFreeChartCarrierIsoBasisEquiv (R := U) (sig := P.signature v) (P.rank v)
        ((Realization.model (native P x) v).pullback
          (Spec.map (CommRingCat.ofHom f.toRingHom))).str.carrier
        ((Realization.model (native P y) v).pullback
          (Spec.map (CommRingCat.ofHom g.toRingHom))).str.carrier
        (canonicalPulledFrame (P.rank v) (Realization.model (native P x) v).str.carrier
          (Realization.frame (native P x) v) (Spec.map (CommRingCat.ofHom f.toRingHom)))
        (canonicalPulledFrame (P.rank v) (Realization.model (native P y) v).str.carrier
          (Realization.frame (native P y) v) (Spec.map (CommRingCat.ofHom g.toRingHom)))).symm
        (c.matrices v) := by
  unfold affineEndpoint
  simp only [nativeEndpoint_carrier, transportNativeIso_state,
    WholeDiagramMatrixComparison.toNative, PolynomialBasisFamily.toNaturalIso_toBasisFamily]

end SpectrumEndpoint

section ArbitraryOverlap
variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R)) (y : P.chart.Point (R := S))
  (T : Over (Spec (.of k)))
  (p : T ⟶ SHIGURE.specOver (k := k) R) (q : T ⟶ SHIGURE.specOver (k := k) S)

/-- The actual arbitrary-scheme overlap endpoint is constructed from the
original coefficient-changed GL comparison. Its two models are the same
original local models pulled by the originally supplied scheme maps. -/
def endpoint
    (c : letI := SHIGURE.globalSectionsAlgebra T
      WholeDiagramMatrixComparison
        ((P.chartPointCandidateEquiv x).mapCoefficients (SHIGURE.specOverPointEquiv T R p)).toSemantic
        ((P.chartPointCandidateEquiv y).mapCoefficients (SHIGURE.specOverPointEquiv T S q)).toSemantic)
    (v : P.shape.Vertex) :
    SheafPolynomialEndpointIso (Interpretation.identity (P.theory v))
      ((Realization.model (native P x) v).pullback p.left)
      ((Realization.model (native P y) v).pullback q.left) := by
  letI := SHIGURE.globalSectionsAlgebra T
  let f := SHIGURE.specOverPointEquiv T R p
  let g := SHIGURE.specOverPointEquiv T S q
  let A := Realization.model (native P x) v
  let B := Realization.model (native P y) v
  have sourceFactor : T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.toRingHom) = p.left :=
    originalAffineFactor p.left
  have targetFactor : T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g.toRingHom) = q.left :=
    originalAffineFactor q.left
  let source := (A.pullbackCompIso (Spec.map (CommRingCat.ofHom f.toRingHom)) T.left.toSpecΓ ≪≫
    modelPullbackCongr A sourceFactor).symm
  let target := (B.pullbackCompIso (Spec.map (CommRingCat.ofHom g.toRingHom)) T.left.toSpecΓ ≪≫
    modelPullbackCongr B targetFactor).symm
  exact SheafPolynomialEndpointIso.conjugateByModelIso source target
    ((affineEndpoint P x y f g c v).pullback T.left.toSpecΓ)

/-- The generated endpoint on an arbitrary overlap reads exactly its
original Gamma-valued GL in the two original canonical pullback frames. -/
theorem endpoint_onSort
    (c : letI := SHIGURE.globalSectionsAlgebra T
      WholeDiagramMatrixComparison
        ((P.chartPointCandidateEquiv x).mapCoefficients (SHIGURE.specOverPointEquiv T R p)).toSemantic
        ((P.chartPointCandidateEquiv y).mapCoefficients (SHIGURE.specOverPointEquiv T S q)).toSemantic)
    (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    letI := SHIGURE.globalSectionsAlgebra T
    ((endpoint P x y T p q c v).onSort s).hom =
      (canonicalPulledFrame (P.rank v) (Realization.model (native P x) v).str.carrier
        (Realization.frame (native P x) v) p.left s).inv ≫
      (polynomialBasisSheafAutomorphismMulEquiv T.left (P.rank v) (c.matrices v) s).hom ≫
      (canonicalPulledFrame (P.rank v) (Realization.model (native P y) v).str.carrier
        (Realization.frame (native P y) v) q.left s).hom := by
  letI := SHIGURE.globalSectionsAlgebra T
  unfold endpoint affineEndpoint
  simp only [factorizedModelGL, transportNativeIso_state,
    WholeDiagramMatrixComparison.toNative, PolynomialBasisFamily.toNaturalIso_toBasisFamily]

end ArbitraryOverlap
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
