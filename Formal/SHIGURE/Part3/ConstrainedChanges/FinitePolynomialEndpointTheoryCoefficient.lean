import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAbsolutePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointRelativeCoefficientIso
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficient

/-! # Coefficient normalization of a specified original theory identification

The fixed realization, its pulled-back model and the original theory
comparison all use the same coefficient compositor. The coefficient
composition coherence for χ identifies the two routes in the actual model
fiber before the source and target are assembled into total objects.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals FinitePolynomialCandidateBaseChange

/-- Use the polynomial coefficient family of Setting 7.1 for both the compositor and its interchange
with theory pullback. -/
private abbrev poly := polynomialCoefficientFamily

section Normalization

variable {A B C : CommRingCat.{u}} {T W : PolynomialTheory.{u}}

/-- Normalize a two-step coefficient extension by the owning native
composition comparison and the equality of the two coefficient maps. -/
private def normalizeStateCoefficient (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C)
    (same : f ≫ g = h) (x : poly.fiber A T) :
    (poly.coefficientChange g T).obj ((poly.coefficientChange f T).obj x) ≅
      (poly.coefficientChange h T).obj x :=
  (poly.coefficientComposition f g T).app x ≪≫
    eqToIso (congrArg (fun j => (poly.coefficientChange j T).obj x) same)

/-- The original theory comparison commutes with the same coefficient
normalization at both the fixed realization and its theory pullback. -/
private theorem normalizeStateCoefficient_interchange
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (same : f ≫ g = h)
    (u : T ⟶ W) (x : poly.fiber A W) :
    normalizeStateCoefficient f g h same ((poly.theoryPullback A u).obj x) ≪≫
      (poly.interchange h u).app x =
      (poly.coefficientChange g T).mapIso ((poly.interchange f u).app x) ≪≫
        (poly.interchange g u).app ((poly.coefficientChange f W).obj x) ≪≫
        (poly.theoryPullback C u).mapIso (normalizeStateCoefficient f g h same x) := by
  subst h
  apply Iso.ext
  simpa only [normalizeStateCoefficient, eqToIso_refl, Iso.trans_refl, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom] using
      poly.interchange_coefficientComposition f g u x

/-- The polynomial coefficient compositor is the existing equality
transport of the same whole fixed-rank models. -/
private theorem normalizeStateCoefficient_eqToIso
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (same : f ≫ g = h)
    (x : poly.fiber A T)
    (objects : (poly.coefficientChange g T).obj ((poly.coefficientChange f T).obj x) =
      (poly.coefficientChange h T).obj x) :
    normalizeStateCoefficient f g h same x = eqToIso objects := by
  unfold normalizeStateCoefficient
  rw [polynomialCoefficientFamily_coefficientComposition]
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom,
    eqToHom_app, eqToHom_trans]

end Normalization

section TestMap

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
  [Algebra R S] [Algebra R U]

/-- Bundle the algebra structure map as the coefficient arrow extending the fixed realization in
Construction 8.8. -/
private abbrev extensionMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)

/-- View a test algebra morphism as a ring arrow so its scalar compatibility normalizes the two
extensions in Construction 8.8. -/
private abbrev testMap (b : S →ₐ[R] U) :
    CommRingCat.of S ⟶ CommRingCat.of U := CommRingCat.ofHom b.toRingHom

/-- Changing first from R to S and then along the test map is direct
extension from R to U. -/
private theorem extensionMap_testMap (b : S →ₐ[R] U) :
    extensionMap R S ≫ testMap b = extensionMap R U :=
  CommRingCat.hom_ext (RingHom.ext fun r => b.commutes r)

/-- The normalized fixed-model coefficient comparison in its actual
polynomial theory fiber. -/
def fixedTheoryCoefficientIso {T : PolynomialTheory.{u}}
    (a : poly.fiber (CommRingCat.of R) T) (b : S →ₐ[R] U) :
    (poly.coefficientChange (testMap b) T).obj
        ((poly.coefficientChange (extensionMap R S) T).obj a) ≅
      (poly.coefficientChange (extensionMap R U) T).obj a :=
  normalizeStateCoefficient (extensionMap R S) (testMap b) (extensionMap R U)
    (extensionMap_testMap b) a

/-- The fixed-model comparison agrees with equality transport after the
original scalar extension equalities have been checked. -/
theorem fixedTheoryCoefficientIso_eqToIso {T : PolynomialTheory.{u}}
    (a : poly.fiber (CommRingCat.of R) T) (b : S →ₐ[R] U)
    (objects : (poly.coefficientChange (testMap b) T).obj
          ((poly.coefficientChange (extensionMap R S) T).obj a) =
        (poly.coefficientChange (extensionMap R U) T).obj a) :
    fixedTheoryCoefficientIso a b = eqToIso objects :=
  normalizeStateCoefficient_eqToIso _ _ _ (extensionMap_testMap b) a objects

/-- The actual χ commutes with normalized extension along an arbitrary
test map, retaining the specified original quotient theory map. -/
theorem fixedTheoryCoefficientIso_interchange {T W : PolynomialTheory.{u}}
    (u : T ⟶ W) (a : poly.fiber (CommRingCat.of R) W) (b : S →ₐ[R] U) :
    fixedTheoryCoefficientIso ((poly.theoryPullback (CommRingCat.of R) u).obj a) b ≪≫
      (poly.interchange (extensionMap R U) u).app a =
      (poly.coefficientChange (testMap b) T).mapIso ((poly.interchange (extensionMap R S) u).app a) ≪≫
        (poly.interchange (testMap b) u).app ((poly.coefficientChange (extensionMap R S) W).obj a) ≪≫
        (poly.theoryPullback (CommRingCat.of U) u).mapIso (fixedTheoryCoefficientIso a b) :=
  normalizeStateCoefficient_interchange _ _ _ (extensionMap_testMap b) u a

end TestMap

/-- Reindexing fixed-rank models is the original isomorphism composed with
the given equality comparisons at its source and target. -/
private theorem modelIsoReindex_paste {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m n : T.signature.SortType → ℕ}
    {A A' : NaturalModel S T m} {B B' : NaturalModel S T n}
    (source : A = A') (target : B = B')
    (α : (⟨m, A⟩ : NaturalModels S T) ≅ ⟨n, B⟩) :
    modelIsoReindex A A' B B' source target α =
      (eqToIso (congrArg (fun M => (⟨m, M⟩ : NaturalModels S T)) source)).symm ≪≫ α ≪≫
        eqToIso (congrArg (fun M => (⟨n, M⟩ : NaturalModels S T)) target) := by
  cases source
  cases target
  apply Iso.ext
  change α.hom = 𝟙 _ ≫ α.hom ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra R U] [Algebra k S] [Algebra k U]
  [IsScalarTower k R S] [IsScalarTower k R U]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (a : TotalCategory (polynomialTotalSemantics R)) (τ : diagramPolynomialTheory P v ≅ a.base)

/-- Use the relation-free vertex signature from Definition 8.5 to form the model fiber for the
theory and coefficient interchange. -/
local instance chiRelationEmpty : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- The total signature in Definition 8.5 supplies the empty partial type needed to reindex the
relative isomorphism before interchange. -/
local instance chiPartialEmpty : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Use natural models of the chosen polynomial vertex over the source algebra to append the
interchange of Setting 7.1 to the identification. -/
local instance chiSourceCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
/-- Over the target algebra, compose the source comparison, interchange and fixed-model comparison
in the same vertex fiber of Setting 7.1. -/
local instance chiTargetCategory : Category.{u+1,u+1} (NaturalModels U (P.theory v)) :=
  @NaturalModels.instCategory U inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

variable (f : BaseRing (R := R) P →ₐ[R] S)
  (x : RelativePoint P v (theoryFixedModel P v a τ).1 (theoryFixedModel P v a τ).2 f)

/-- The literal relative input to the theory-state equivalence appends the
original χ to its native fixed-theory identification. -/
theorem theoryStatePointEquiv_relative_iso :
    (theoryStatePointEquiv (S := S) P v a τ ⟨f, x⟩).2 =
      relativePointEquiv P v (theoryFixedModel P v a τ).1 (theoryFixedModel P v a τ).2 f x ≪≫
        (poly.interchange (extensionMap R S) τ.hom).app a.fiber := rfl

/-- The coefficient model at the postcomposed candidate point is identified
by the exact original model equality on the chosen vertex. -/
def theorySourceCoefficientIso (b : S →ₐ[R] U) :
    (poly.coefficientChange (testMap b) (diagramPolynomialTheory P v)).obj
        (diagramTotalModel (semanticPointEquiv (R := R) P f) v).fiber ≅
      (diagramTotalModel (semanticPointEquiv (R := R) P (b.comp f)) v).fiber :=
  eqToIso (congrArg (fun M => (⟨P.rank v, M⟩ : NaturalModels U (P.theory v)))
    (relativeCoefficientSourceSame P v b f))

/-- Changing coefficients of a chart point transports the actual forward
theory-state identification by the original native functor, χ, and the
normalized fixed-realization comparison. The equation compares whole
isomorphisms in the source theory fiber. -/
theorem theoryStatePointEquiv_coefficient (b : S →ₐ[R] U) :
    (theoryStatePointEquiv (S := U) P v a τ
      ⟨b.comp f, relativeCoefficientPoint P v (theoryFixedModel P v a τ).1
        (theoryFixedModel P v a τ).2 b f x⟩).2 =
      (theorySourceCoefficientIso P v f b).symm ≪≫
        (poly.coefficientChange (testMap b) (diagramPolynomialTheory P v)).mapIso
          (theoryStatePointEquiv (S := S) P v a τ ⟨f, x⟩).2 ≪≫
        (poly.interchange (testMap b) τ.hom).app (extendedFixed (S := S) a).fiber ≪≫
        (poly.theoryPullback (CommRingCat.of U) τ.hom).mapIso (fixedTheoryCoefficientIso a.fiber b) := by
  let B := theoryFixedModel P v a τ
  have relative := relativePointEquiv_coefficient P v B.1 B.2 b f x
  rw [modelIsoReindex_paste] at relative
  have normalized := fixedTheoryCoefficientIso_eqToIso (R := R) (S := S) (U := U)
    (T := diagramPolynomialTheory P v) B b
    (congrArg (fun M => (⟨B.1, M⟩ : NaturalModels U (P.theory v)))
      (relativeCoefficientTargetSame P v B.1 B.2 b))
  rw [← normalized] at relative
  rw [theoryStatePointEquiv_relative_iso, theoryStatePointEquiv_relative_iso, relative]
  simp only [theorySourceCoefficientIso, Functor.mapIso_trans, Iso.trans_assoc]
  exact congrArg (fun t =>
    (theorySourceCoefficientIso P v f b).symm ≪≫
      (poly.coefficientChange (testMap b) (diagramPolynomialTheory P v)).mapIso
        (relativePointEquiv P v B.1 B.2 f x) ≪≫ t)
    (fixedTheoryCoefficientIso_interchange τ.hom a.fiber b)

section WholeFixed

open Pseudofunctor.CoGrothendieck FinitePolynomialConditionalAffine
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U] [Algebra R S] [Algebra R U]

/-- Read the forward arrow of the same comparison in the original theory fiber. -/
private theorem fixedTheoryCoefficientIso_hom_formula
    (a : TotalCategory (polynomialTotalSemantics R)) (b : S →ₐ[R] U) :
    (fixedTheoryCoefficientIso a.fiber b).hom =
      (poly.coefficientComposition (extensionMap R S) (testMap b) a.base).hom.app a.fiber ≫
      eqToHom (congrArg (fun j => (poly.coefficientChange j a.base).obj a.fiber)
        (extensionMap_testMap b)) := rfl

/-- The actual normalized fixed endpoint transport in the core is the
inclusion of the same normalized comparison in its original theory fiber. -/
theorem fixedAtTestCoefficientIso_hom_inclusion
    (a : TotalCategory (polynomialTotalSemantics R)) (b : S →ₐ[R] U) :
    ((fixedAtTestCoefficientIso ⟨a⟩ b).hom).iso.hom =
      (ι (polynomialTotalSemantics U) a.base).map (fixedTheoryCoefficientIso a.fiber b).hom := by
  rw [fixedAtTestCoefficientIso_hom, fixedTheoryCoefficientIso_hom_formula]
  exact normalizedTotalCoefficientIso_hom_inclusion poly
    (extensionMap R S) (testMap b) (extensionMap R U) (extensionMap_testMap b) a

end WholeFixed

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
