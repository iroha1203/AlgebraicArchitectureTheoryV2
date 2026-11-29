import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalImageBaseChange
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAtlasComparison
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualSourceKernelSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualImageQuotientSections
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAffineCoordinates
import Formal.SHIGURE.Part2.StackQuantities.FixedSetRelativeSpecComparison
import Formal.SHIGURE.Part2.StackQuantities.RelativeOriginalModelSectionsNaturality
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualProjectionIdeals
import Formal.SHIGURE.Part2.StackQuantities.RelativeOriginalModelSections
import Formal.SHIGURE.Part2.StackQuantities.RelativeGeometryCore
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOnStack
import Formal.SHIGURE.Part2.StackQuantities.RelativeFlatTests
import Formal.SHIGURE.Part2.StackQuantities.RelativeSymmetricAlgebra
import Formal.SHIGURE.Part2.StackQuantities.AlgebraModuleOnStack
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCoherence
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityCoherence
import Formal.SHIGURE.Part2.StackQuantities.FixedSetOriginalModels
import Formal.SHIGURE.Part2.StackQuantities.FixedSetProblem
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityModels
import Formal.SHIGURE.Part2.Schemes.RelativeSpecOnStack
import Formal.SHIGURE.Part2.Schemes.AlgebraModuleMaps
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraOnStack
import Formal.SHIGURE.Part2.StackQuantities.NonflatWrittenLaw
import Formal.SHIGURE.Part2.Quantities.Representation

/-! # Quantity geometry over the structure stack (Theorem 6.10)

Implementation notes: the input consists of primitive module/set sheaves,
their original operations, and fixed written Laws. The descended quantity
module, symmetric algebra, residual module and quotient algebra are outputs.
The residual module is Cartesian as a module; its inclusion is asserted mono
only over the flat site. Every arbitrary test uses the image of the pulled-back
map. No injectivity assertion is hidden in the data for a general test.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct Pseudofunctor.StrongTrans

universe u a b

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)
  (valid : P.Valid) (atlas : CommonSplittingAtlas P) (atlas_valid : atlas.IsValid)

/-- Definition 6.9 and Theorem 6.10: the total descended module has the
same arbitrary-value Hom universal property as the original quantity types. -/
def StackQuantityProblem.quantitySheaf_homEquiv (T : CoGrothendieck F) (N : T.base.Modules) :
    ((P.quantitySheaf valid atlas atlas_valid).module T ⟶ N) ≃
      OriginalQuantitiesWithValues P T (atlas.carriers_locallySplit P atlas_valid valid.1 T)
        N :=
  originalQuantityCoproductHomEquiv P T (atlas.carriers_locallySplit P atlas_valid valid.1 T) N

/-- Postcompose each original typed quantity with the actual map of value
module sheaves. This changes values without changing the original input types. -/
def originalQuantitiesPostcompose (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit} {N N' : T.base.Modules}
    (f : N ⟶ N') (q : OriginalQuantitiesWithValues P T hD N) :
    OriginalQuantitiesWithValues P T hD N' := fun j => q j ≫ f

/-- The arbitrary-value Hom universal property is natural in its value
module, using postcomposition on the original quantities on the right. -/
theorem StackQuantityProblem.quantitySheaf_homEquiv_postcompose (T : CoGrothendieck F)
    {N N' : T.base.Modules} (f : N ⟶ N')
    (q : (P.quantitySheaf valid atlas atlas_valid).module T ⟶ N) :
    P.quantitySheaf_homEquiv valid atlas atlas_valid T N' (q ≫ f) =
      originalQuantitiesPostcompose P T f (P.quantitySheaf_homEquiv valid atlas atlas_valid T N q) := by
  exact originalQuantityCoproductHomEquiv_postcompose P T
    (atlas.carriers_locallySplit P atlas_valid valid.1 T) f q

/-- The independently defined Laws are preserved by the actual original
quantity restriction; no ideal-vanishing predicate is substituted here. -/
theorem originalLawsHold_restrict {T T' : CoGrothendieck F}
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit} (f : T' ⟶ T)
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) (hq : OriginalLawsHold P valid T q) :
    OriginalLawsHold P valid T' (restrictOriginalQuantities P valid f q) := by
  intro T'' g c d U hc hd
  simpa only [← restrictOriginalQuantities_comp] using hq T'' (g ≫ f) c d U hc hd

/-- Pull back the original model by restricting its actual quantities and
using preservation of its independently specified Laws. -/
def originalModelRestrict {T T' : CoGrothendieck F}
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit} (f : T' ⟶ T)
    (q : OriginalModel P valid T hD) : OriginalModel P valid T'
      (fun j => carrier_locallySplit_along valid.1 f j (hD j)) :=
  ⟨restrictOriginalQuantities P valid f q.val, originalLawsHold_restrict P valid f q.val q.property⟩

/-- Original model restriction uses identity on both the structure and its quantities. -/
theorem originalModelRestrict_id (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit} (q : OriginalModel P valid T hD) :
    originalModelRestrict P valid (𝟙 T) q = q := by
  apply Subtype.ext
  exact restrictOriginalQuantities_id P valid T q.val

/-- The original model pullback satisfies composition before any passage
to quotient-algebra sections. -/
theorem originalModelRestrict_comp {T₀ T₁ T₂ : CoGrothendieck F}
    {hD : ∀ j, (B.setCarrier T₂ j).IsLocallySplit}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (q : OriginalModel P valid T₂ hD) :
    originalModelRestrict P valid (f ≫ g) q =
      originalModelRestrict P valid f (originalModelRestrict P valid g q) := by
  apply Subtype.ext
  exact restrictOriginalQuantities_comp P valid f g q.val

/-- Transport a model along a structural arrow by the actual inverse
structure comparison. All base fibers are groupoids by Definition 6.9. -/
def originalModelMap (T : Scheme.{u}) {x y : F.obj (.mk (op T))} (h : x ⟶ y)
    (q : OriginalModel P valid (⟨T, x⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, x⟩ : CoGrothendieck F))) :
    OriginalModel P valid (⟨T, y⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, y⟩ : CoGrothendieck F)) := by
  letI : IsGroupoid (F.obj (.mk (op T))) := atlas_valid.2.1 T
  exact originalModelRestrict P valid ((CoGrothendieck.ι F T).map (inv h)) q

/-- The functor of original models on the actual structure groupoid.
Its maps use original quantity restriction, rather than transport through an
equivalence with algebra sections. -/
def StackQuantityProblem.originalModelsFunctor (T : Scheme.{u}) : F.obj (.mk (op T)) ⥤ Type u where
  obj x := OriginalModel P valid (⟨T, x⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, x⟩ : CoGrothendieck F))
  map h := originalModelMap P valid atlas atlas_valid T h
  map_id := by
    intro x
    funext q
    letI : IsGroupoid (F.obj (.mk (op T))) := atlas_valid.2.1 T
    change originalModelRestrict P valid ((CoGrothendieck.ι F T).map (inv (𝟙 x))) q = q
    rw [IsIso.inv_id, (CoGrothendieck.ι F T).map_id x]
    exact originalModelRestrict_id P valid _ q
  map_comp := by
    intro x y z f g
    funext q
    letI : IsGroupoid (F.obj (.mk (op T))) := atlas_valid.2.1 T
    change originalModelRestrict P valid ((CoGrothendieck.ι F T).map (inv (f ≫ g))) q =
      originalModelRestrict P valid ((CoGrothendieck.ι F T).map (inv g))
        (originalModelRestrict P valid ((CoGrothendieck.ι F T).map (inv f)) q)
    rw [IsIso.inv_comp, Functor.map_comp]
    exact originalModelRestrict_comp P valid _ _ q

/-- Theorem 6.10: original typed quantities and their independently defined
Law semantics are exactly the actual sections of the constructed quotient algebra. -/
def StackQuantityProblem.originalModelSectionsEquiv (T : CoGrothendieck F) :
    OriginalModel P valid T
      (atlas.carriers_locallySplit P atlas_valid valid.1 T) ≃ (P.lawAlgebra valid atlas atlas_valid).sections T.fiber := by
  exact ResidualOnStack.originalModelLawSectionsEquiv P valid atlas atlas_valid T
    (atlas.carriers_locallySplit P atlas_valid valid.1 T)

/-- The model/section correspondence preserves every structural arrow,
including the original quantity comparison, in the actual base groupoid. -/
theorem StackQuantityProblem.originalModelSectionsEquiv_structure (T : Scheme.{u})
    {x y : F.obj (.mk (op T))} (h : x ⟶ y)
    (q : OriginalModel P valid (⟨T, x⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, x⟩ : CoGrothendieck F))) :
    P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, y⟩ : CoGrothendieck F)
      (originalModelMap P valid atlas atlas_valid T h q) =
        ((P.lawAlgebra valid atlas atlas_valid).sectionsFunctor T).map h
          (P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, x⟩ : CoGrothendieck F) q) := by
  exact ResidualOnStack.originalModelLawSectionsEquiv_structure P valid atlas atlas_valid T h q
    (originalModelMap P valid atlas atlas_valid T h q) rfl

/-- The model/section correspondence commutes with arbitrary test-scheme
pullback via the actual Cartesian lift and the existing algebra restriction. -/
theorem StackQuantityProblem.originalModelSectionsEquiv_restrict {S T : Scheme.{u}}
    (f : S ⟶ T) (b : F.obj (.mk (op T)))
    (q : OriginalModel P valid (⟨T, b⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, b⟩ : CoGrothendieck F))) :
    P.originalModelSectionsEquiv valid atlas atlas_valid (CoGrothendieck.domainCartesianLift b f)
      (originalModelRestrict P valid (CoGrothendieck.cartesianLift b f) q) =
        (P.lawAlgebra valid atlas atlas_valid).restrictedSection f b
          (P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, b⟩ : CoGrothendieck F) q) := by
  exact ResidualOnStack.originalModelLawSectionsEquiv_restrict P valid atlas atlas_valid f b q
    (originalModelRestrict P valid (CoGrothendieck.cartesianLift b f) q) rfl

/-- The natural test restriction on the original-model functors, with
components given by the actual original model pullback. -/
def StackQuantityProblem.originalModelsRestriction {S T : Scheme.{u}} (f : S ⟶ T) :
    P.originalModelsFunctor valid atlas atlas_valid T ⟶
      (F.map f.op.toLoc).toFunctor ⋙ P.originalModelsFunctor valid atlas atlas_valid S where
  app b := originalModelRestrict P valid (CoGrothendieck.cartesianLift b f)
  naturality := by
    intro x y h
    funext q
    letI : IsGroupoid (F.obj (.mk (op T))) := atlas_valid.2.1 T
    letI : IsGroupoid (F.obj (.mk (op S))) := atlas_valid.2.1 S
    change originalModelRestrict P valid (CoGrothendieck.cartesianLift y f)
        (originalModelRestrict P valid ((CoGrothendieck.ι F T).map (inv h)) q) =
      originalModelRestrict P valid ((CoGrothendieck.ι F S).map
        (inv ((F.map f.op.toLoc).toFunctor.map h)))
        (originalModelRestrict P valid (CoGrothendieck.cartesianLift x f) q)
    rw [← originalModelRestrict_comp, ← originalModelRestrict_comp]
    have arrows := (cartesianLift_vertical F f (inv h)).trans
      (vertical_cartesianLift F f x ((F.map f.op.toLoc).toFunctor.map (inv h))).symm
    rw [(F.map f.op.toLoc).toFunctor.map_inv h] at arrows
    exact congrArg (fun a : CoGrothendieck.domainCartesianLift y f ⟶
        (⟨T, x⟩ : CoGrothendieck F) =>
      (show OriginalModel P valid (CoGrothendieck.domainCartesianLift y f)
        (atlas.carriers_locallySplit P atlas_valid valid.1 _)
        from originalModelRestrict P valid a q)) arrows

/-- The identity test restriction agrees with the pseudofunctor's actual
identity structure comparison on original models. -/
theorem StackQuantityProblem.originalModelsRestriction_id (T : Scheme.{u})
    (b : F.obj (.mk (op T))) (q : OriginalModel P valid (⟨T, b⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, b⟩ : CoGrothendieck F))) :
    (P.originalModelsFunctor valid atlas atlas_valid T).map ((F.mapId (.mk (op T))).hom.toNatTrans.app b)
      ((P.originalModelsRestriction valid atlas atlas_valid (𝟙 T)).app b q) = q := by
  apply (P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, b⟩ : CoGrothendieck F)).injective
  change P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, b⟩ : CoGrothendieck F)
    (originalModelMap P valid atlas atlas_valid T _
      (originalModelRestrict P valid (CoGrothendieck.cartesianLift b (𝟙 T)) q)) = _
  rw [P.originalModelSectionsEquiv_structure, P.originalModelSectionsEquiv_restrict]
  exact (P.lawAlgebra valid atlas atlas_valid).restriction_identity b _

/-- Iterated original-model restriction uses the original structural
composition comparison, before its identification with quotient sections. -/
theorem StackQuantityProblem.originalModelsRestriction_comp {R S T : Scheme.{u}}
    (f : S ⟶ T) (g : R ⟶ S) (b : F.obj (.mk (op T)))
    (q : OriginalModel P valid (⟨T, b⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, b⟩ : CoGrothendieck F))) :
    (P.originalModelsFunctor valid atlas atlas_valid R).map
      ((F.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app b)
        ((P.originalModelsRestriction valid atlas atlas_valid (g ≫ f)).app b q) =
      (P.originalModelsRestriction valid atlas atlas_valid g).app ((F.map f.op.toLoc).toFunctor.obj b)
        ((P.originalModelsRestriction valid atlas atlas_valid f).app b q) := by
  apply (P.originalModelSectionsEquiv valid atlas atlas_valid
    (CoGrothendieck.domainCartesianLift ((F.map f.op.toLoc).toFunctor.obj b) g)).injective
  change P.originalModelSectionsEquiv valid atlas atlas_valid
    (CoGrothendieck.domainCartesianLift ((F.map f.op.toLoc).toFunctor.obj b) g)
      (originalModelMap P valid atlas atlas_valid R _
        (originalModelRestrict P valid (CoGrothendieck.cartesianLift b (g ≫ f)) q)) =
    P.originalModelSectionsEquiv valid atlas atlas_valid
      (CoGrothendieck.domainCartesianLift ((F.map f.op.toLoc).toFunctor.obj b) g)
        (originalModelRestrict P valid
          (CoGrothendieck.cartesianLift ((F.map f.op.toLoc).toFunctor.obj b) g)
          (originalModelRestrict P valid (CoGrothendieck.cartesianLift b f) q))
  rw [P.originalModelSectionsEquiv_structure, P.originalModelSectionsEquiv_restrict,
    P.originalModelSectionsEquiv_restrict, P.originalModelSectionsEquiv_restrict]
  exact (P.lawAlgebra valid atlas atlas_valid).restriction_composition f g b _

/-- The original quantity/Law models form their own actual fiberwise
section family on the base structure stack. -/
def StackQuantityProblem.originalModelsFiberwiseSections : FiberwiseSections F where
  fiber T := P.originalModelsFunctor valid atlas atlas_valid T.as.unop
  restrict f := P.originalModelsRestriction valid atlas atlas_valid f.as.unop
  restrict_id T b q := P.originalModelsRestriction_id valid atlas atlas_valid T.as.unop b q
  restrict_comp f g b q := P.originalModelsRestriction_comp valid atlas atlas_valid f.as.unop g.as.unop b q

/-- The equivalences on original models assemble to a natural isomorphism
of the actual functors on each structure fiber. -/
def StackQuantityProblem.originalModelSectionsNatIso (T : Scheme.{u}) :
    P.originalModelsFunctor valid atlas atlas_valid T ≅
      (P.lawAlgebra valid atlas atlas_valid).sectionsFunctor T := by
  refine NatIso.ofComponents (fun b => (P.originalModelSectionsEquiv valid atlas atlas_valid
    (⟨T, b⟩ : CoGrothendieck F)).toIso) ?_
  intro x y h
  funext q
  exact P.originalModelSectionsEquiv_structure valid atlas atlas_valid T h q

/-- The natural isomorphism reads the same original quantity models as
the pointwise equivalence, fixing its components rather than choosing an
unrelated natural isomorphism. -/
theorem StackQuantityProblem.originalModelSectionsNatIso_apply (T : Scheme.{u})
    (b : F.obj (.mk (op T))) (q : OriginalModel P valid (⟨T, b⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, b⟩ : CoGrothendieck F))) :
    (P.originalModelSectionsNatIso valid atlas atlas_valid T).hom.app b q =
      P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, b⟩ : CoGrothendieck F) q := by
  rfl

/-- The natural fiber comparison is compatible with the actual original
test restriction and the quotient-algebra restriction on every scheme map. -/
theorem StackQuantityProblem.originalModelSectionsNatIso_restrict {S T : Scheme.{u}}
    (f : S ⟶ T) (b : F.obj (.mk (op T)))
    (q : OriginalModel P valid (⟨T, b⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, b⟩ : CoGrothendieck F))) :
    (P.originalModelSectionsNatIso valid atlas atlas_valid S).hom.app
      ((F.map f.op.toLoc).toFunctor.obj b)
        ((P.originalModelsRestriction valid atlas atlas_valid f).app b q) =
      (P.lawAlgebra valid atlas atlas_valid).restrictedSection f b
        ((P.originalModelSectionsNatIso valid atlas atlas_valid T).hom.app b q) := by
  exact P.originalModelSectionsEquiv_restrict valid atlas atlas_valid f b q

/-- The original models and all their structure-preserving arrows, with
their original test restrictions, form the category-of-elements pseudofunctor. -/
def StackQuantityProblem.originalModelsPseudofunctor : StackGeometry.SchemePF.{u} :=
  (P.originalModelsFiberwiseSections valid atlas atlas_valid).pseudofunctor

/-- The image of the pulled-back residual morphism is an ideal in the
ambient algebra, even on a nonflat test. Its underlying set is identified
with the actual module-map range in the following theorem. -/
def StackQuantityProblem.residualImageIdeal (T : CoGrothendieck F) (U : T.base.Opens) :
    Ideal (((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf.right.val.obj (op U)) := by
  exact ResidualProjectionIdeals.originalLawImageIdeal P valid atlas atlas_valid T U

/-- On any test, `I_b` is exactly the image of `ι_b`; ideal generation
does not enlarge its underlying module image. -/
theorem StackQuantityProblem.mem_residualImageIdeal_iff (T : CoGrothendieck F) (U : T.base.affineOpens)
    (x : ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf.right.val.obj (op U.1)) :
    x ∈ P.residualImageIdeal valid atlas atlas_valid T U.1 ↔
      ∃ y, ((P.residualInclusion valid atlas atlas_valid T).val.app (op U.1)) y = x := by
  exact ResidualSourceKernelSections.mem_originalLawImageIdeal_iff_source
    P valid atlas atlas_valid T U x

/-- The native algebra structure on sections of an actual `𝒪`-algebra sheaf. -/
def sheafAlgebraSections {T : Scheme.{u}} (C : Under T.sheaf) (U : T.Opens) :
    CommAlgCat Γ(T, U) := by
  letI : Algebra Γ(T, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  exact CommAlgCat.of Γ(T, U) (C.right.val.obj (op U))

/-- Morphism API for `sheafAlgebraSectionsIso`, retaining the structure-ring
action supplied by the algebra-sheaf map on the chosen open. -/
private def sheafAlgebraSectionsMap {T : Scheme.{u}} {C D : Under T.sheaf}
    (f : C ⟶ D) (U : T.Opens) : sheafAlgebraSections C U ⟶ sheafAlgebraSections D U := by
  letI : Algebra Γ(T, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  letI : Algebra Γ(T, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
  exact CommAlgCat.ofHom {
    toRingHom := (f.right.val.app (op U)).hom
    commutes' := fun r => congrArg (fun h : T.sheaf ⟶ D.right => (h.val.app (op U)).hom r) f.w.symm }

/-- Section comparison for `symmetricAlgebra_affineIso`, transporting an
algebra-sheaf isomorphism to the native algebras on the chosen open. -/
private def sheafAlgebraSectionsIso {T : Scheme.{u}} {C D : Under T.sheaf}
    (e : C ≅ D) (U : T.Opens) : sheafAlgebraSections C U ≅ sheafAlgebraSections D U where
  hom := sheafAlgebraSectionsMap e.hom U
  inv := sheafAlgebraSectionsMap e.inv U
  hom_inv_id := by
    ext x
    exact congrArg (fun f : C ⟶ C => f.right.val.app (op U) x) e.hom_inv_id
  inv_hom_id := by
    ext x
    exact congrArg (fun f : D ⟶ D => f.right.val.app (op U) x) e.inv_hom_id

/-- The quotient on an arbitrary test is the quotient by the actual image
ideal. The source of the pulled-back inclusion may have a nonzero kernel. -/
def StackQuantityProblem.lawAlgebra_imageQuotientIso (T : CoGrothendieck F)
    (U : T.base.affineOpens) :
    let C := ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    sheafAlgebraSections ((P.lawAlgebra valid atlas atlas_valid).algebra T).algebraSheaf U.1 ≅
      CommAlgCat.of Γ(T.base, U.1)
        (C.right.val.obj (op U.1) ⧸ P.residualImageIdeal valid atlas atlas_valid T U.1) := by
  exact ResidualImageQuotientSections.originalLawImageQuotientIso P valid atlas atlas_valid T U

/-- Actual affine symmetric algebra identification, with the original module
and no finite-generation condition on the quantity syntax. -/
def StackQuantityProblem.symmetricAlgebra_affineIso
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    CommAlgCat.of Γ(T.base, U.1)
      (SymmetricAlgebra Γ(T.base, U.1)
        (quantityModule (B.affineOperations valid.1 T c U) P.quantities)) ≅
    sheafAlgebraSections ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf U.1 := by
  letI := B.affineAlgebra T U
  let E := P.quantitySheaf valid atlas atlas_valid
  letI : Algebra Γ(T.base, U.1)
      ((SymmetricAlgebraSheaf.algebra (E.module T)).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra (E.module T)).hom.val.app (op U.1)).hom.toAlgebra
  let qc : E.IsQuasiCoherent := P.quantitySheaf_quasiCoherent valid atlas atlas_valid
  let cart : E.IsCartesian := (P.quantitySheaf_cartesian valid atlas atlas_valid).1
  let coh : E.IsCoherent := (P.quantitySheaf_cartesian valid atlas atlas_valid).2
  let e := P.quantitySheafAffineEquiv valid atlas atlas_valid T c U
  exact CommAlgCat.isoMk ((SHIGURE.symmetricMapEquiv e).trans
    (SymmetricAlgebraSheaf.affineSectionIso (E.module T) (qc T) U)) ≪≫
      sheafAlgebraSectionsIso (E.symmetricAlgebra_sheafIso qc cart coh T).symm U.1

/-- The actual image ideal on a common affine splitting chart is generated
by every coefficient of the original finite-formal-input residuals. -/
theorem StackQuantityProblem.residualImageIdeal_affine
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (splitOperations : c.PreservesOperations) (splitInputs : d.PreservesInputs) :
    letI := B.affineAlgebra T U
    let C := B.affineCarriers T c U
    let ops := B.affineOperations valid.1 T c U
    let setOps := B.affineSetOperations T c U
    let L := P.laws.instantiate C (P.allowedSets T c d U)
    ∀ (G : ∀ l, InputGenerators C (L.inputs l)), (∀ l, (G l).Spans) →
      (residualIdeal ops setOps P.quantities L G).map
        (P.symmetricAlgebra_affineIso valid atlas atlas_valid T c U).hom.hom.toRingHom =
          P.residualImageIdeal valid atlas atlas_valid T U.1 := by
  letI := B.affineAlgebra T U
  dsimp only
  intro G spans
  let C := ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf
  letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) :=
    (C.hom.val.app (op U.1)).hom.toAlgebra
  have coordinates : (P.symmetricAlgebra_affineIso valid atlas atlas_valid T c U).hom.hom.toRingHom =
      (ResidualAffineCoordinates.writtenActualCoordinateEquiv P valid atlas atlas_valid T c U).toRingHom := by
    apply RingHom.ext
    intro z
    exact (ResidualAffineCoordinates.writtenActualCoordinateEquiv_actual_apply
      P valid atlas atlas_valid T c U z).symm
  rw [coordinates]
  exact ResidualAffineCoordinates.originalLawImageIdeal_written
    P valid atlas atlas_valid T c d U splitOperations splitInputs G spans

/-- The actual algebra transition, read on any two compatible affine opens. -/
def StackQuantityProblem.coordinateRestriction {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf.right.val.obj (op U.1) →+*
      ((P.symmetricAlgebra valid atlas atlas_valid).algebra T').algebraSheaf.right.val.obj (op V.1) :=
  (((P.symmetricAlgebra valid atlas atlas_valid).algebra T').algebraSheaf.right.val.map
    (homOfLE inside).op).hom.comp
      (((P.symmetricAlgebra valid atlas atlas_valid).transition f).right.val.app (op U.1)).hom

/-- Arbitrary coefficient changes commute with the residual image ideal.
This is an equality of image ideals and asserts no tensor-inclusion monicity. -/
theorem StackQuantityProblem.residualImageIdeal_baseChange {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    (P.residualImageIdeal valid atlas atlas_valid T U.1).map
      (P.coordinateRestriction valid atlas atlas_valid f U V inside) =
        P.residualImageIdeal valid atlas atlas_valid T' V.1 := by
  exact ResidualProjectionIdeals.originalLawImageIdeal_baseChange
    P valid atlas atlas_valid f U V inside

/-- The Law quotient on an arbitrary test uses the image ideal of the
pulled-back residual map, rather than its source module. -/
theorem StackQuantityProblem.quotient_affineIso
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (splitOperations : c.PreservesOperations) (splitInputs : d.PreservesInputs) :
    letI := B.affineAlgebra T U
    let C := B.affineCarriers T c U
    let ops := B.affineOperations valid.1 T c U
    let setOps := B.affineSetOperations T c U
    let L := P.laws.instantiate C (P.allowedSets T c d U)
    ∀ (G : ∀ l, InputGenerators C (L.inputs l)),
      (∀ l, (G l).Spans) →
      Nonempty (CommAlgCat.of Γ(T.base, U.1)
          (SymmetricAlgebra Γ(T.base, U.1) (quantityModule ops P.quantities) ⧸
            residualIdeal ops setOps P.quantities L G) ≅
        sheafAlgebraSections ((P.lawAlgebra valid atlas atlas_valid).algebra T).algebraSheaf U.1) := by
  letI := B.affineAlgebra T U
  dsimp only
  intro G hG
  let C := ((P.symmetricAlgebra valid atlas atlas_valid).algebra T).algebraSheaf
  letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) :=
    (C.hom.val.app (op U.1)).hom.toAlgebra
  let e := CommAlgCat.algEquivOfIso
    (P.symmetricAlgebra_affineIso valid atlas atlas_valid T c U)
  have ideal := P.residualImageIdeal_affine valid atlas atlas_valid T c d U
    splitOperations splitInputs G hG
  let quotient := Ideal.quotientEquivAlg _ _ e ideal.symm
  exact ⟨CommAlgCat.isoMk quotient ≪≫
    (P.lawAlgebra_imageQuotientIso valid atlas atlas_valid T U).symm⟩

/-- Equation (6.6) uses the existing relative spectrum of the constructed
quasi-coherent algebra, retaining all original structural isomorphisms. -/
def StackQuantityProblem.relativeSpec :
    Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u,u+1} :=
  (P.lawAlgebra valid atlas atlas_valid).relativeSpecOnStack

/-- A map of actual section families induces the corresponding map of
categories of elements, retaining every original structural arrow. -/
private def mapSectionFamilies (A₁ A₂ : FiberwiseSections F)
    (e : ∀ X, A₁.fiber X ⟶ A₂.fiber X)
    (comm : ∀ {X Y} (f : X ⟶ Y) (M : F.obj X) (s : (A₁.fiber X).obj M),
      (e Y).app ((F.map f).toFunctor.obj M) ((A₁.restrict f).app M s) =
        (A₂.restrict f).app M ((e X).app M s)) :
    A₁.pseudofunctor.StrongTrans A₂.pseudofunctor where
  app X := (NatTrans.mapElements (e X)).toCatHom
  naturality {X Y} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun S => CategoryOfElements.isoMk _ _ (Iso.refl _) (by
      simpa using comm f S.1 S.2)) (by
        intro S T m
        apply Subtype.ext
        change (F.map f).toFunctor.map m.val ≫ 𝟙 _ =
          𝟙 _ ≫ (F.map f).toFunctor.map m.val
        simp only [Category.comp_id, Category.id_comp]))
  naturality_naturality {X Y} {f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intro X
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext S
    apply Subtype.ext
    change 𝟙 _ ≫ (F.mapId X).hom.toNatTrans.app S.1 =
      (F.mapId X).hom.toNatTrans.app S.1 ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  naturality_comp := by
    intro X Y Z f g
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext S
    apply Subtype.ext
    change 𝟙 _ ≫ (F.mapComp f g).hom.toNatTrans.app S.1 =
      (F.mapComp f g).hom.toNatTrans.app S.1 ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (F.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rw [(F.map g).toFunctor.map_id]
    exact (Category.comp_id _).symm

/-- Inverse compatibility API for `sectionFamilyEquivalence`, deriving
restriction compatibility of inverse fiber maps from the supplied forward square. -/
private theorem sectionFamilyIso_reverse (A₁ A₂ : FiberwiseSections F)
    (e : ∀ X, A₁.fiber X ≅ A₂.fiber X)
    (comm : ∀ {X Y} (f : X ⟶ Y) (M : F.obj X) (s : (A₁.fiber X).obj M),
      (e Y).hom.app ((F.map f).toFunctor.obj M) ((A₁.restrict f).app M s) =
        (A₂.restrict f).app M ((e X).hom.app M s))
    {X Y} (f : X ⟶ Y) (M : F.obj X) (s : (A₂.fiber X).obj M) :
    (e Y).inv.app ((F.map f).toFunctor.obj M) ((A₂.restrict f).app M s) =
      (A₁.restrict f).app M ((e X).inv.app M s) := by
  have h := congrArg ((e Y).inv.app ((F.map f).toFunctor.obj M))
    (comm f M ((e X).inv.app M s))
  simpa only [FunctorToTypes.hom_inv_id_app_apply, FunctorToTypes.inv_hom_id_app_apply] using h.symm

/-- Unit comparison for `sectionFamilyEquivalence`, induced by the supplied
fiber isomorphisms and their restriction-compatible maps of categories of elements. -/
private def sectionFamilyIsoUnit (A₁ A₂ : FiberwiseSections F)
    (e : ∀ X, A₁.fiber X ≅ A₂.fiber X)
    (comm : ∀ {X Y} (f : X ⟶ Y) (M : F.obj X) (s : (A₁.fiber X).obj M),
      (e Y).hom.app ((F.map f).toFunctor.obj M) ((A₁.restrict f).app M s) =
        (A₂.restrict f).app M ((e X).hom.app M s)) :
    𝟙 A₁.pseudofunctor ≅
      Pseudofunctor.StrongTrans.vcomp (mapSectionFamilies A₁ A₂ (fun X => (e X).hom) comm)
        (mapSectionFamilies A₂ A₁ (fun X => (e X).inv) (sectionFamilyIso_reverse A₁ A₂ e comm)) :=
  Pseudofunctor.StrongTrans.isoMk (fun X => Cat.Hom.isoMk
    (NatIso.ofComponents (fun S => CategoryOfElements.isoMk _ _ (Iso.refl _) (by
      change (A₁.fiber X).map (𝟙 S.1) S.2 =
        (e X).inv.app S.1 ((e X).hom.app S.1 S.2)
      rw [(A₁.fiber X).map_id]
      exact (congrFun ((e X).hom_inv_id_app S.1) S.2).symm)) (by
      intro S T m
      apply Subtype.ext
      change m.val ≫ 𝟙 _ = 𝟙 _ ≫ m.val
      simp only [Category.comp_id, Category.id_comp]))) (by
        intro X Y f
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext S
        apply Subtype.ext
        change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
          (𝟙 _ ≫ 𝟙 _) ≫ (F.map f).toFunctor.map (𝟙 S.1)
        rw [(F.map f).toFunctor.map_id]
        simp only [Category.id_comp])

/-- Pseudofunctor comparison for `originalModelsRelativeSpecEquivalence`
and atlas independence, assembled from the supplied restriction-compatible fiber isomorphisms. -/
private def sectionFamilyEquivalence (A₁ A₂ : FiberwiseSections F)
    (e : ∀ X, A₁.fiber X ≅ A₂.fiber X)
    (comm : ∀ {X Y} (f : X ⟶ Y) (M : F.obj X) (s : (A₁.fiber X).obj M),
      (e Y).hom.app ((F.map f).toFunctor.obj M) ((A₁.restrict f).app M s) =
        (A₂.restrict f).app M ((e X).hom.app M s)) :
    Bicategory.Equivalence A₁.pseudofunctor A₂.pseudofunctor :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (sectionFamilyIsoUnit A₁ A₂ e comm)
    (sectionFamilyIsoUnit A₂ A₁ (fun X => (e X).symm)
      (sectionFamilyIso_reverse A₁ A₂ e comm)).symm

/-- Theorem 6.10 represents the original family and its arrows on every
test scheme, with the natural original restriction maps, by the existing
relative spectrum of the quotient algebra. -/
def StackQuantityProblem.originalModelsRelativeSpecEquivalence :
    Bicategory.Equivalence (P.originalModelsPseudofunctor valid atlas atlas_valid)
      (P.relativeSpec valid atlas atlas_valid) :=
  sectionFamilyEquivalence (P.originalModelsFiberwiseSections valid atlas atlas_valid)
    (P.lawAlgebra valid atlas atlas_valid).fiberwiseSections
    (fun X => P.originalModelSectionsNatIso valid atlas atlas_valid X.as.unop)
    (fun f M s => P.originalModelSectionsNatIso_restrict valid atlas atlas_valid f.as.unop M s)

/-- The pseudofunctor equivalence reads each original model by the
specified original model/section equivalence and keeps its base structure. -/
theorem StackQuantityProblem.originalModelsRelativeSpecEquivalence_obj (T : Scheme.{u})
    (b : F.obj (.mk (op T))) (q : OriginalModel P valid (⟨T, b⟩ : CoGrothendieck F)
      (atlas.carriers_locallySplit P atlas_valid valid.1 (⟨T, b⟩ : CoGrothendieck F))) :
    ((P.originalModelsRelativeSpecEquivalence valid atlas atlas_valid).hom.app (.mk (op T))).toFunctor.obj
      (⟨b, q⟩ : (P.originalModelsPseudofunctor valid atlas atlas_valid).obj (.mk (op T))) =
        (⟨b, P.originalModelSectionsEquiv valid atlas atlas_valid (⟨T, b⟩ : CoGrothendieck F) q⟩ :
          (P.relativeSpec valid atlas atlas_valid).obj (.mk (op T))) := by
  rfl

/-- The original-family equivalence is over the original structure
groupoid, so it also preserves the structure maps of all model arrows. -/
def StackQuantityProblem.originalModelsRelativeSpecEquivalence_over (T : Scheme.{u}) :
    ((P.originalModelsRelativeSpecEquivalence valid atlas atlas_valid).hom.app (.mk (op T))).toFunctor ⋙
      (P.lawAlgebra valid atlas atlas_valid).relativeSpecForgetFiber T ≅
        CategoryOfElements.π (P.originalModelsFunctor valid atlas atlas_valid T) := by
  refine NatIso.ofComponents (fun S => Iso.refl S.1) ?_
  intro S T m
  change m.val ≫ 𝟙 _ = 𝟙 _ ≫ m.val
  simp only [Category.comp_id, Category.id_comp]

/-- Theorem 6.10: the original quantity/Law family is an fppf stack. -/
theorem StackQuantityProblem.relativeSpec_isFppfStack :
    (P.relativeSpec valid atlas atlas_valid).IsStack fppfTopology := by
  letI : F.IsStack fppfTopology := atlas_valid.1
  exact (P.lawAlgebra valid atlas atlas_valid).relativeSpecOnStack_isFppfStack

/-- Every fixed original structure has an affine representative on its
entire category of scheme tests, through the actual B.7 construction. -/
def StackQuantityProblem.affineRepresentation {T : Scheme.{u}} (b : F.obj (.mk (op T))) :
    AffineRepresentedSections (P.lawAlgebra valid atlas atlas_valid).fiberwiseSections b :=
  (P.lawAlgebra valid atlas atlas_valid).affineRepresentation b

/-- The original constructed quotient algebra has the existing Cartesian
pullback comparison for every test morphism, including nonflat ones. -/
def StackQuantityProblem.lawAlgebra_pullbackIso {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T))) :
    (pullbackAlgebra f).obj ((P.lawAlgebra valid atlas atlas_valid).sheafAt b) ≅
      (P.lawAlgebra valid atlas atlas_valid).sheafAt ((F.map f.op.toLoc).toFunctor.obj b) :=
  (P.lawAlgebra valid atlas atlas_valid).algebraPullbackIso f b

/-- Theorem 6.10 fixed-structure fiber is the actual B.7 Hom set, for
every scheme map and with the structural arrow fixed to the identity. -/
def StackQuantityProblem.fixedStructureFiber {S T : Scheme.{u}} (f : S ⟶ T)
    (b : F.obj (.mk (op T))) :
    ((P.lawAlgebra valid atlas atlas_valid).relativeSpecForgetFiber S).Fiber ((F.map f.op.toLoc).toFunctor.obj b) ≌
      Discrete (Over.mk f ⟶ Over.mk ((P.lawAlgebra valid atlas atlas_valid).algebra (⟨T, b⟩ : CoGrothendieck F)).projection) :=
  (P.lawAlgebra valid atlas atlas_valid).fixedStructureFiber f b

/-- Changing the representable atlas or its common splitting refinement
produces the canonical algebra-sheaf comparison on every test scheme. -/
def StackQuantityProblem.lawAlgebra_atlasIso (atlas' : CommonSplittingAtlas P)
    (atlas_valid' : atlas'.IsValid) (T : CoGrothendieck F) :
    ((P.lawAlgebra valid atlas atlas_valid).algebra T).algebraSheaf ≅
      ((P.lawAlgebra valid atlas' atlas_valid').algebra T).algebraSheaf := by
  exact ResidualOnStack.originalLawAlgebraAtlasIso P valid atlas atlas_valid atlas' atlas_valid' T

/-- The original arbitrary-value universal property canonically identifies
quantity modules obtained from different atlas/splitting choices. -/
def StackQuantityProblem.quantitySheaf_atlasIso (atlas' : CommonSplittingAtlas P)
    (atlas_valid' : atlas'.IsValid) (T : CoGrothendieck F) :
    (P.quantitySheaf valid atlas atlas_valid).module T ≅
      (P.quantitySheaf valid atlas' atlas_valid').module T := by
  let Q := (P.quantitySheaf valid atlas atlas_valid).module T
  let Q' := (P.quantitySheaf valid atlas' atlas_valid').module T
  let e := P.quantitySheaf_homEquiv valid atlas atlas_valid T
  let e' := P.quantitySheaf_homEquiv valid atlas' atlas_valid' T
  let f : Q ⟶ Q' := (e Q').symm (e' Q' (𝟙 Q'))
  let g : Q' ⟶ Q := (e' Q).symm (e Q (𝟙 Q))
  have hf : e Q' f = e' Q' (𝟙 Q') := (e Q').apply_symm_apply _
  have hg : e' Q g = e Q (𝟙 Q) := (e' Q).apply_symm_apply _
  refine ⟨f, g, ?_, ?_⟩
  · apply (e Q).injective
    change P.quantitySheaf_homEquiv valid atlas atlas_valid T Q (f ≫ g) = e Q (𝟙 Q)
    rw [P.quantitySheaf_homEquiv_postcompose valid atlas atlas_valid T g f]
    change originalQuantitiesPostcompose P T g (e Q' f) = e Q (𝟙 Q)
    rw [hf, ← hg]
    exact (P.quantitySheaf_homEquiv_postcompose valid atlas' atlas_valid' T g (𝟙 Q')).symm.trans
      (congrArg (e' Q) (Category.id_comp g))
  · apply (e' Q').injective
    change P.quantitySheaf_homEquiv valid atlas' atlas_valid' T Q' (g ≫ f) = e' Q' (𝟙 Q')
    rw [P.quantitySheaf_homEquiv_postcompose valid atlas' atlas_valid' T f g]
    change originalQuantitiesPostcompose P T f (e' Q g) = e' Q' (𝟙 Q')
    rw [hg, ← hf]
    exact (P.quantitySheaf_homEquiv_postcompose valid atlas atlas_valid T f (𝟙 Q)).symm.trans
      (congrArg (e Q') (Category.id_comp f))

/-- Atlas comparison for `relativeSpec_atlasEquivalence`: the original model
functors retain the same quantities and structural arrows for both valid atlas choices. -/
private def originalModelAtlasNatIso (atlas' : CommonSplittingAtlas P)
    (atlas_valid' : atlas'.IsValid) (T : Scheme.{u}) :
    P.originalModelsFunctor valid atlas atlas_valid T ≅
      P.originalModelsFunctor valid atlas' atlas_valid' T :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y h
    funext q
    rfl)

/-- Inverse-equivalence API for `relativeSpec_atlasEquivalence`, reversing
the supplied bicategorical equivalence through its unit and counit. -/
private def inverseSectionEquivalence {C : Type*} [Bicategory C] {G H : C}
    (e : Bicategory.Equivalence G H) : Bicategory.Equivalence H G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm

/-- Composition API for `relativeSpec_atlasEquivalence`, assembling the
units and counits of the supplied bicategorical equivalences. -/
private def composeSectionEquivalences {C : Type*} [Bicategory C] {G H K : C}
    (e : Bicategory.Equivalence G H) (d : Bicategory.Equivalence H K) :
    Bicategory.Equivalence G K :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := e.hom ≫ d.hom) (g := d.inv ≫ e.inv)
    (e.unit ≪≫ Bicategory.whiskerLeftIso e.hom
      ((Bicategory.leftUnitor e.inv).symm ≪≫ Bicategory.whiskerRightIso d.unit e.inv ≪≫
        Bicategory.associator d.hom d.inv e.inv) ≪≫
      (Bicategory.associator e.hom d.hom (d.inv ≫ e.inv)).symm)
    (Bicategory.associator d.inv e.inv (e.hom ≫ d.hom) ≪≫
      Bicategory.whiskerLeftIso d.inv
        ((Bicategory.associator e.inv e.hom d.hom).symm ≪≫
          Bicategory.whiskerRightIso e.counit d.hom ≪≫ Bicategory.leftUnitor d.hom) ≪≫
      d.counit)

/-- The relative quantity/Law stack is independent of the atlas and the
common splitting refinement, as a pseudofunctor on all scheme tests. -/
def StackQuantityProblem.relativeSpec_atlasEquivalence (atlas' : CommonSplittingAtlas P)
    (atlas_valid' : atlas'.IsValid) :
    Bicategory.Equivalence (P.relativeSpec valid atlas atlas_valid)
      (P.relativeSpec valid atlas' atlas_valid') :=
  composeSectionEquivalences
    (composeSectionEquivalences
      (inverseSectionEquivalence (P.originalModelsRelativeSpecEquivalence valid atlas atlas_valid))
      (sectionFamilyEquivalence
        (P.originalModelsFiberwiseSections valid atlas atlas_valid)
        (P.originalModelsFiberwiseSections valid atlas' atlas_valid')
        (fun X => originalModelAtlasNatIso P valid atlas atlas_valid atlas' atlas_valid' X.as.unop)
        (fun _ _ _ => rfl)))
    (P.originalModelsRelativeSpecEquivalence valid atlas' atlas_valid')

/-- Structure isomorphisms induce the original covariant coordinate
comparison, using the inverse structural arrow in the Cartesian algebra. -/
def StackQuantityProblem.structureCoordinateIso {T : Scheme.{u}}
    {x y : F.obj (.mk (op T))} (h : x ≅ y) (U : T.Opens) :
    ((P.symmetricAlgebra valid atlas atlas_valid).algebra (⟨T, x⟩ : CoGrothendieck F)).algebraSheaf.right.val.obj (op U) ≅
      ((P.symmetricAlgebra valid atlas atlas_valid).algebra (⟨T, y⟩ : CoGrothendieck F)).algebraSheaf.right.val.obj (op U) :=
  ((CategoryTheory.evaluation _ CommRingCat).obj (op U)).mapIso
    ((sheafToPresheaf _ _).mapIso ((Under.forget _).mapIso
      (((P.symmetricAlgebra valid atlas atlas_valid).algebraFunctor T).mapIso h.symm.op)))

/-- Definition 6.9: ψ_h transports the full residual image ideal exactly,
including set comparisons represented by orthogonal-idempotent rows. -/
theorem StackQuantityProblem.residualImageIdeal_structureIso {T : Scheme.{u}}
    {x y : F.obj (.mk (op T))} (h : x ≅ y) (U : T.Opens) :
    (P.residualImageIdeal valid atlas atlas_valid (⟨T, x⟩ : CoGrothendieck F) U).map
      (P.structureCoordinateIso valid atlas atlas_valid h U).hom.hom =
        P.residualImageIdeal valid atlas atlas_valid (⟨T, y⟩ : CoGrothendieck F) U := by
  exact ResidualProjectionIdeals.originalLawImageIdeal_structureIso P valid atlas atlas_valid h U

end SHIGURE.StackQuantities

namespace SHIGURE.StackQuantities

open SHIGURE.Quantities AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] {sig : SHIGURE.Signature.{u}} {A : SHIGURE.Structure sig}

/-- Section 6.5 verification: the fixed-set fiber of Theorem 6.10 is the
actual representing affine scheme of Theorem 5.4, over Spec k. -/
def fixedSetRelativeSpecIso (L : Presentation k A) :
    Over.mk (((fixedSetQuantityProblem L).lawAlgebra (fixedSetQuantityProblem_valid L)
      (fixedSetSplittingAtlas L) (fixedSetSplittingAtlas_valid L)).algebra
        (⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩ : CoGrothendieck
          (StackGeometry.representedScheme (Spec (CommRingCat.of k))))).projection ≅ L.lawScheme := by
  exact FixedSetRelativeSpecComparison.fixedSetRelativeSpecIso L

/-- The identification with Theorem 5.4 also reads back into the original
Chapter 5 model set, rather than merely identifying scheme names. -/
def fixedSetOriginalModelEquiv (L : Presentation k A) :
    OriginalModel (fixedSetQuantityProblem L) (fixedSetQuantityProblem_valid L)
      (⟨Spec (CommRingCat.of k), fixedSetBasePoint⟩ : CoGrothendieck
        (StackGeometry.representedScheme (Spec (CommRingCat.of k))))
      ((fixedSetSplittingAtlas L).carriers_locallySplit (fixedSetQuantityProblem L)
        (fixedSetSplittingAtlas_valid L) (fixedSetQuantityProblem_valid L).1 _) ≃ L.Model k :=
  fixedSetOriginalModelsEquivalence L
    ((fixedSetSplittingAtlas L).carriers_locallySplit (fixedSetQuantityProblem L)
      (fixedSetSplittingAtlas_valid L) (fixedSetQuantityProblem_valid L).1 _)

/-- The nonflat example's original primitive Law is a*q(c)=0, on the
scalar carrier with designated section c=1 over k[a]. -/
def nonflatOriginalLaws (k : Type u) [CommRing k] :
    QuantityLawPresentation
      (sectionExampleCarriers (ModuleCat.of (Polynomial k) (Polynomial k)))
      linearExampleSetSignature (sectionExampleQuantities (R := Polynomial k)) where
  Law := PUnit
  inputs _ := sectionExampleInputs
  allowedSets _ := Set.univ
  left _ := .mul (.scalar Polynomial.X) sectionExampleApplication
  right _ := .scalar 0

/-- The original nonflat quantity's symmetric-algebra coordinate t. -/
def nonflatOriginalCoordinates (k : Type u) [CommRing k] :
    SymmetricAlgebra (Polynomial k)
      (quantityModule (sectionExampleOperations (ModuleCat.of (Polynomial k) (Polynomial k)) 1)
        (sectionExampleQuantities (R := Polynomial k))) ≃ₐ[Polynomial k] Nonflat.Ambient k := by
  classical
  let M := ModuleCat.of (Polynomial k) (Polynomial k)
  let K := ((sectionExampleQuantities (R := Polynomial k)).type PUnit.unit).module
    (sectionExampleCarriers M) (sectionExampleOperations M 1)
  let e₁ : quantityModule (sectionExampleOperations M 1)
      (sectionExampleQuantities (R := Polynomial k)) ≃ₗ[Polynomial k] K :=
    (DFinsupp.linearEquivFunOnFintype (R := Polynomial k)
      (ι := PUnit.{u+1}) (M := fun _ => K)).trans
      (LinearEquiv.funUnique PUnit (Polynomial k) K)
  let e₂ : K ≃ₗ[Polynomial k] Polynomial k :=
    Submodule.quotEquivOfEqBot _ (by
      simp [sectionExampleQuantities, LinearExpression.eval])
  exact SymmetricAlgebra.equivMvPolynomial
    ((Module.Basis.singleton Unit (Polynomial k)).map (e₁.trans e₂).symm)

/-- The primitive quantity applied to its actual unit section is the
coordinate `t` under the chosen symmetric-algebra basis comparison. -/
private theorem nonflatOriginalCoordinates_quantity (k : Type u) [CommRing k] :
    nonflatOriginalCoordinates k
      (SymmetricAlgebra.ι (Polynomial k) _
        (quantityGenerator (sectionExampleOperations (ModuleCat.of (Polynomial k) (Polynomial k)) 1)
          (sectionExampleQuantities (R := Polynomial k)) PUnit.unit (1 : Polynomial k))) = MvPolynomial.X () := by
  classical
  let M := ModuleCat.of (Polynomial k) (Polynomial k)
  let K := ((sectionExampleQuantities (R := Polynomial k)).type PUnit.unit).module
    (sectionExampleCarriers M) (sectionExampleOperations M 1)
  let e₁ : quantityModule (sectionExampleOperations M 1)
      (sectionExampleQuantities (R := Polynomial k)) ≃ₗ[Polynomial k] K :=
    (DFinsupp.linearEquivFunOnFintype (R := Polynomial k)
      (ι := PUnit.{u+1}) (M := fun _ => K)).trans
      (LinearEquiv.funUnique PUnit (Polynomial k) K)
  let e₂ : K ≃ₗ[Polynomial k] Polynomial k :=
    Submodule.quotEquivOfEqBot _ (by
      simp [sectionExampleQuantities, LinearExpression.eval])
  let b := (Module.Basis.singleton Unit (Polynomial k)).map (e₁.trans e₂).symm
  change SymmetricAlgebra.equivMvPolynomial b _ = _
  rw [← SymmetricAlgebra.equivMvPolynomial_ι_apply b ()]
  apply congrArg (SymmetricAlgebra.equivMvPolynomial b)
  apply congrArg (SymmetricAlgebra.ι (Polynomial k) _)
  apply (e₁.trans e₂).injective
  simp only [b, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.singleton_apply]
  have he₁ (z : quantityModule (sectionExampleOperations M 1)
      (sectionExampleQuantities (R := Polynomial k))) :
      e₁ z = (show (Π₀ _ : PUnit.{u+1}, K) from z) PUnit.unit := rfl
  rw [LinearEquiv.trans_apply, he₁]
  exact (congrArg e₂ (quantityGenerator_apply_same (sectionExampleOperations M 1)
    (sectionExampleQuantities (R := Polynomial k)) PUnit.unit (1 : Polynomial k))).trans
      (Submodule.quotEquivOfEqBot_apply_mk _ _ _)

/-- This Law has no external input variable, so its original formal
residual is the constant polynomial whose coefficient is `a*q(c)`. -/
private theorem nonflatOriginal_formalResidual (k : Type u) [CommRing k]
    (l : (nonflatOriginalLaws k).Law)
    (γ : {γ // γ ∈ (nonflatOriginalLaws k).allowedSets l})
    (F : FormalSupport (canonicalInputGenerators (C :=
      sectionExampleCarriers (ModuleCat.of (Polynomial k) (Polynomial k))) sectionExampleInputs)) :
    formalResidual (sectionExampleOperations (ModuleCat.of (Polynomial k) (Polynomial k)) 1)
      (sectionExampleSetOperations (ModuleCat.of (Polynomial k) (Polynomial k)))
      (sectionExampleQuantities (R := Polynomial k)) (nonflatOriginalLaws k)
      (fun _ => canonicalInputGenerators sectionExampleInputs) l γ F =
    MvPolynomial.C (algebraMap (Polynomial k) _ Polynomial.X *
      SymmetricAlgebra.ι (Polynomial k) _
        (quantityGenerator (sectionExampleOperations (ModuleCat.of (Polynomial k) (Polynomial k)) 1)
          (sectionExampleQuantities (R := Polynomial k)) PUnit.unit (1 : Polynomial k))) := by
  classical
  simp [formalResidual, nonflatOriginalLaws, sectionExampleApplication,
    ScalarLawTerm.eval, ModuleInputTerm.eval, LinearExpression.eval,
    sectionExampleOperations, extendedQuantity, LinearMap.baseChange_tmul,
    LinearMap.toSpanSingleton]
  congr 4
  exact one_smul (Polynomial k) (1 : Polynomial k)

/-- The actual primitive AST's all-coefficient residual ideal is (at),
connecting the general construction to the nonflat calculation. -/
theorem nonflatOriginal_residualIdeal (k : Type u) [CommRing k] :
    (residualIdeal (sectionExampleOperations (ModuleCat.of (Polynomial k) (Polynomial k)) 1)
      (sectionExampleSetOperations (ModuleCat.of (Polynomial k) (Polynomial k)))
      sectionExampleQuantities (nonflatOriginalLaws k)
      (fun _ => canonicalInputGenerators sectionExampleInputs)).map
        (nonflatOriginalCoordinates k).toRingHom = Nonflat.residualIdeal k := by
  classical
  rw [residualIdeal, Ideal.map_span, Nonflat.residualIdeal]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨b, ⟨l, γ, F, m, rfl⟩, rfl⟩
    rw [nonflatOriginal_formalResidual, MvPolynomial.coeff_C]
    split_ifs with hm
    · rw [map_mul]
      change (nonflatOriginalCoordinates k) _ * (nonflatOriginalCoordinates k) _ ∈ _
      rw [(nonflatOriginalCoordinates k).commutes, nonflatOriginalCoordinates_quantity]
      exact Ideal.subset_span rfl
    · rw [map_zero]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro a (rfl : a = Nonflat.generator k)
    apply Ideal.subset_span
    refine ⟨_, ⟨PUnit.unit, ⟨(fun i => Fin.elim0 i), Set.mem_univ _⟩,
      (fun i => Fin.elim0 i), 0, rfl⟩, ?_⟩
    rw [nonflatOriginal_formalResidual, MvPolynomial.coeff_C]
    simp only [ite_true]
    rw [map_mul]
    change (nonflatOriginalCoordinates k) _ * (nonflatOriginalCoordinates k) _ = _
    rw [(nonflatOriginalCoordinates k).commutes, nonflatOriginalCoordinates_quantity]
    rfl

/-- Section 6.5 verification: the source ideal module survives the nonflat
specialization, while the actual inclusion is zero and its image ideal is zero. -/
theorem nonflat_pulledBackIdeal_nonzero_image_zero (k : Type u) [CommRing k] [Nontrivial k] :
    letI : Algebra (Polynomial k) (Polynomial k) := Algebra.id _
    letI : Module (Polynomial k) (Polynomial k) := Semiring.toModule
    letI : Algebra (Polynomial k) (Nonflat.Ambient k) := inferInstance
    letI : Module (Polynomial k) (Nonflat.Ambient k) := inferInstance
    letI : Module (Polynomial k) (Nonflat.residualIdeal k) := inferInstance
    letI : Algebra (Polynomial k) k := (Nonflat.specialize k).toAlgebra
    (¬ Subsingleton (k ⊗[Polynomial k] Nonflat.residualIdeal k)) ∧
      ((((Nonflat.residualIdeal k).subtype.restrictScalars (Polynomial k)).baseChange k) = 0) ∧
        SHIGURE.baseChangeIdeal (R := Polynomial k) k (Nonflat.residualIdeal k) = ⊥ := by
  refine ⟨?_, Nonflat.inclusion_baseChange_eq_zero k, Nonflat.imageIdeal_eq_bot k⟩
  intro h
  exact Nonflat.tensor_generator_ne_zero k (h.elim _ _)

/-- The corresponding specialized quotient is the actual polynomial algebra k[t]. -/
def nonflat_specializedQuotientIso (k : Type u) [CommRing k] :
    letI : Algebra (Polynomial k) (Polynomial k) := Algebra.id _
    letI : Module (Polynomial k) (Polynomial k) := Semiring.toModule
    letI : Algebra (Polynomial k) (Nonflat.Ambient k) := inferInstance
    letI : Module (Polynomial k) (Nonflat.Ambient k) := inferInstance
    letI : Module (Polynomial k) (Nonflat.residualIdeal k) := inferInstance
    letI : Algebra (Polynomial k) k := (Nonflat.specialize k).toAlgebra
    ((k ⊗[Polynomial k] Nonflat.Ambient k) ⧸
      SHIGURE.baseChangeIdeal (R := Polynomial k) k (Nonflat.residualIdeal k)) ≃ₐ[k]
        MvPolynomial Unit k := Nonflat.quotientEquivPolynomial k

end SHIGURE.StackQuantities
