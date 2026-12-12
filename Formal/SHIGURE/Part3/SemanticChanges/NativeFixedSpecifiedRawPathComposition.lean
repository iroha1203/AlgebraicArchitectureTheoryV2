import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSimplex
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawStateComposition

/-! # Linear maps of composite and constant edges on specified tensor paths -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges
universe x

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

local notation "Path" n:max => RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n
local notation "presentation" n:max =>
  rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n

local notation "read" =>
  rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

/-- Theorem 7.7. The two arbitrary long edges of the evaluated witnessed
path have all their original linear maps. Reading back their composite gives
the second map at the translated sort after the first map. -/
theorem rawPath_comp_onSort {n : ℕ} (path : Path n)
    (i l p : Fin (n + 1)) (hil : i ≤ l) (hlp : l ≤ p)
    (s : (U.val (((presentation n).functor.obj path).of.obj i).base).selected.signature.SortType) :
    let X := (presentation n).functor.obj path
    let H := changeNerveEdge X i l hil
    let G := changeNerveEdge X l p hlp
    let u := restrictRepresentative (A.rep H.base) (U.val (X.of.obj i).base)
      (U.val (X.of.obj l).base) (U.property.representative H.base)
    HEq (((changeNerveEdge X i p (hil.trans hlp)).fiber.val.hom.val s).hom)
      (((G.fiber.val.hom.val (u.program.onSort s)).hom).comp ((H.fiber.val.hom.val s).hom)) := by
  let X := (presentation n).functor.obj path
  let H := changeNerveEdge X i l hil
  let G := changeNerveEdge X l p hlp
  let M := (X.of.obj i).fiber
  let N := (X.of.obj l).fiber
  let P := (X.of.obj p).fiber
  have raw := rawStateComposition_onSort A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R data H.base G.base M N P ((read H.base M N).symm H.fiber) ((read G.base N P).symm G.fiber) s
  exact (congr_arg_heq (fun f : X.of.obj i ⟶ X.of.obj p => (f.fiber.val.hom.val s).hom)
    (changeNerveEdge_comp X i l p hil hlp).symm).trans raw

/-- Theorem 7.7. A constant ordinal edge of the same witnessed path reads
the identity at each retained sort, through the original theory unit. -/
theorem rawPath_refl_onSort {n : ℕ} (path : Path n) (i : Fin (n + 1))
    (s : (U.val (((presentation n).functor.obj path).of.obj i).base).selected.signature.SortType) :
    let X := (presentation n).functor.obj path
    let M := (X.of.obj i).fiber
    HEq (((changeNerveEdge X i i le_rfl).fiber.val.hom.val s).hom)
      (LinearMap.id : M.val.obj.carrier s →ₗ[R] M.val.obj.carrier s) := by
  let X := (presentation n).functor.obj path
  exact (congr_arg_heq (fun f : X.of.obj i ⟶ X.of.obj i => (f.fiber.val.hom.val s).hom)
    (changeNerveEdge_refl X i)).trans
      (rawStateIdentity_onSort A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R data (X.of.obj i).fiber s)

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
