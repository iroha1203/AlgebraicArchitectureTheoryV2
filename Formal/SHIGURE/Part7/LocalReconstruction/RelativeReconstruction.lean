import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyTransport
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyMap
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeReindex

/-! # Reconstruction of the entire family of solutions (Theorem 22.5)

Read the components of Construction 20.5 over each input. Then change
input names by the equivalence from the primitive input data. The formula
on the projection is literal on arrows, so the Hom correspondence restricts
to every prescribed input comparison.

## Implementation notes

Combine the comparison over a fixed base with transport along the input equivalence.
This separates the two instances of fullness used by Theorem 22.5. A collection of
equivalences at isolated inputs would not cover arrows between different inputs.
-/

noncomputable section

universe b h v u w m k i j l n d e

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Functor CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)

/-- Equation (22.4) before changing the names of the inputs. -/
def total : A.Total ⥤ (P.evaluation A).Total := FamilyMap.total (P.comparison A)

/-- Before changing input names the total reading strictly commutes with the projection of
Construction 20.5. -/
theorem total_projection :
    P.total A ⋙ (P.evaluation A).projection = A.projection := rfl

/-- The family comparison induces an equivalence on the total categories over the original
base. -/
theorem total_isEquivalence : (P.total A).IsEquivalence := by
  letI : ∀ a : U, ((P.comparison A).app a).IsEquivalence :=
    fun a => (P.atInput A a).isEquivalence_functor
  exact FamilyMap.isEquivalence (P.comparison A)

/-- The three primitive components of every solution are sent by their
stated readings. The projection supplies the fourth component. -/
theorem total_components (x : A.Total) :
    let y := (P.total A).obj x
    y.fiber.fst.fst = (P.record x.base).functor.obj x.fiber.fst.fst ∧
      y.fiber.fst.iso = (P.model x.base).functor.mapIso
        ((R.endpoint.app x.base).mapIso ((P.record x.base).unitIso.symm.app x.fiber.fst.fst) ≪≫
          x.fiber.fst.iso) ∧ y.fiber.snd.as.val = x.fiber.snd.as.val :=
  P.components A x.base x.fiber

/-- Every comparison above τ is recovered by the record correspondence
at its target, corrected by the stated comparison of transports. -/
theorem total_record {x y : A.Total} (f : x ⟶ y) :
    ((P.total A).map f).fiber.fst.fst =
      (P.recordReading.naturality f.base).inv.app x.fiber.fst.fst ≫
        (P.record y.base).functor.map f.fiber.fst.fst := by
  have h := (P.movement A f.base).hom_inv_id_app x.fiber
  have eq := congrArg (fun g => g.fst.fst) h
  change (P.recordReading.naturality f.base).hom.app x.fiber.fst.fst ≫
    ((P.movement A f.base).inv.app x.fiber).fst.fst = 𝟙 _ at eq
  have k : ((P.movement A f.base).inv.app x.fiber).fst.fst =
      (P.recordReading.naturality f.base).inv.app x.fiber.fst.fst := by
    rw [← cancel_epi ((P.recordReading.naturality f.base).hom.app x.fiber.fst.fst),
      eq, Iso.hom_inv_id_app]
  exact congrArg (fun g => g ≫ (P.record y.base).functor.map f.fiber.fst.fst) k

/-- The image of a solution along an arbitrary input arrow contains
T, β, the input realization comparison, and exactly the original E action. -/
theorem push_components (x : A.Total) {b : U} (τ : x.base ⟶ b) :
    let y := (P.total A).obj x
    (push y τ).fiber.fst.fst =
      (P.localRecords.changes.map τ.toLoc).toFunctor.obj y.fiber.fst.fst ∧
      (push y τ).fiber.fst.iso = P.localRecords.carryIso τ y.fiber.fst.fst y.fiber.fst.iso ∧
      (push y τ).fiber.snd.as.val = A.values.map τ x.fiber.snd.as.val :=
  (P.evaluation A).push_components ((P.total A).obj x) τ

variable {I : Type d} [Category.{e} I] (N : U ≌ I)

/-- Independent local solution family indexed by the primitive input tables. -/
abbrev family := along (P.evaluation A).family N.inverse

/-- The local total category combines the independently constructed evaluated fibers with the
new input names. -/
abbrev Local := Grothendieck (P.family A N)

/-- The functor in (22.4) over the specified reading of the base. -/
def reading : A.Total ⥤ P.Local A N :=
  P.total A ⋙ Reindex.reading (P.evaluation A).family N

/-- The entire reading projects to the prescribed input comparison. -/
theorem projection :
    P.reading A N ⋙ Grothendieck.forget (P.family A N) =
      A.projection ⋙ N.functor := rfl

/-- The displayed projection formula holds for each individual input arrow, including
noninvertible ones. -/
theorem input_arrow {x y : A.Total} (f : x ⟶ y) :
    ((P.reading A N).map f).base = N.functor.map f.base := rfl

/-- On reinserting the primitive input names, the comparison is the
chosen transport along the input unit, naturally on the joint base. -/
def inputNames :
    P.total A ≅ P.reading A N ⋙ includeAlong (P.evaluation A).family N.inverse :=
  isoWhiskerLeft (P.total A) (Reindex.unit (P.evaluation A).family N)

/-- This comparison is above the specified round trip, without choosing
a different automorphism of the input. -/
theorem inputNames_base (x : A.Total) :
    ((P.inputNames A N).hom.app x).base = N.unitIso.hom.app x.base := rfl

/-- For a comparison into a composite, write the two successive maps separately
before specializing to Grothendieck categories. -/
private theorem comparison_naturality {X Y Z : Type*}
    [Category* X] [Category* Y] [Category* Z] {F : X ⥤ Z} {G : X ⥤ Y}
    {H : Y ⥤ Z} (η : F ≅ G ⋙ H) {x y : X} (f : x ⟶ y) :
    F.map f ≫ η.hom.app y = η.hom.app x ≫ H.map (G.map f) :=
  η.hom.naturality f

/-- In particular this square also holds for coefficient, context and
permitted-range arrows present in the joint base. -/
theorem inputNames_square {x y : A.Total} (f : x ⟶ y) :
    (P.total A).map f ≫ (P.inputNames A N).hom.app y =
      (P.inputNames A N).hom.app x ≫ (includeAlong (P.evaluation A).family N.inverse).map
        ((P.reading A N).map f) :=
  comparison_naturality (P.inputNames A N) f

/-- Theorem 22.5, including changes between different inputs and all
noninvertible coefficient arrows present in the joint base. -/
def equivalence : A.Total ≌ P.Local A N :=
  letI := P.total_isEquivalence A
  letI := Reindex.isEquivalence (P.evaluation A).family N
  (P.total A).asEquivalence.trans (Reindex.reading (P.evaluation A).family N).asEquivalence

/-- All comparison data, without passage to classes of solutions. -/
def totalHom (x y : A.Total) :
    (x ⟶ y) ≃ ((P.reading A N).obj x ⟶ (P.reading A N).obj y) :=
  (P.equivalence A N).fullyFaithfulFunctor.homEquiv

/-- The forward correspondence on comparisons uses the actual reading functor. -/
theorem totalHom_apply {x y : A.Total} (f : x ⟶ y) :
    P.totalHom A N x y f = (P.reading A N).map f := rfl

/-- Each comparison over a specified input arrow lifts over exactly that arrow. -/
def homOver (x y : A.Total) (τ : x.base ⟶ y.base) :
    {f : x ⟶ y // f.base = τ} ≃
      {g : (P.reading A N).obj x ⟶ (P.reading A N).obj y // g.base = N.functor.map τ} :=
  (P.totalHom A N x y).subtypeEquiv fun _ => N.functor.map_injective.eq_iff.symm

/-- Recover a unique comparison over the prescribed base arrow by a bijection
on all comparisons commuting with projection. -/
private theorem unique_over {X Y Z : Type*} (e : X ≃ Y) (r : X → Y)
    (ap : ∀ f, e f = r f) (a : X → Z) (b : Y → Z) (comm : ∀ f, b (r f) = a f)
    (g : Y) : ∃! f, a f = b g ∧ r f = g := by
  have h : r (e.symm g) = g := (ap _).symm.trans (e.apply_symm_apply _)
  refine ⟨e.symm g, ⟨(comm _).symm.trans (congrArg b h), h⟩, ?_⟩
  exact fun f hf => e.injective ((ap f).trans (hf.2.trans (e.apply_symm_apply g).symm))

/-- A componentwise inverse test for arbitrary comparisons of local solutions. -/
theorem unique_lift {x y : A.Total} (g : (P.reading A N).obj x ⟶ (P.reading A N).obj y) :
    ∃! f : x ⟶ y, N.functor.map f.base = g.base ∧ (P.reading A N).map f = g :=
  unique_over (P.totalHom A N x y) (P.reading A N).map (P.totalHom_apply A N)
    (fun f => N.functor.map f.base) (fun t => t.base) (P.input_arrow A N) g

end Presentation

end SHIGURE.Reconstruction.Relative
