import Formal.SHIGURE.Part7.LocalReconstruction.RelativeNamedModes
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeExactModes
import Formal.SHIGURE.Part7.LocalReconstruction.AffineTestReconstruction

/-! # Named changes of sheaf models using all test rings

## Implementation notes

For the sheaf case of Theorem 22.5 keep the original site tables
together with the tables on test algebras. Each test arrow recovers
the ambient arrow uniquely by density. A comparison between test
tables alone need not remember which name was given to a carrier on
the larger site. Joining the two presentations retains arbitrary
name-sensitive criteria without imposing invariance under all ambient
isomorphisms. The tests for formulas continue to use local witnesses.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Modes

open AlgebraicGeometry CategoryTheory Opposite AffineTests SheafTables

variable (T : Theory.{u}) (R : CommRingCat.{u})

/-- Over the whole relative site the original names form a strict presentation.
Together with an algebra table and a specified comparison they give a strict
row for Equations (22.5) and (22.6). -/
def algebraTests : ExactRow (Diagram.semanticLaws T (relative R)).FullSubcategory :=
  let J := Diagram.modelIso T (relative R)
  ⟨Named.row (Cat.equivOfIso J) (modelEquivalence R T),
    Named.recovery _ _ (Row.ofIso_recovery J)⟩

section Site

variable {T} {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {A B : (Diagram.semanticLaws T J).FullSubcategory}

/-- Transport an individual observation along equality of the two endofunctors. -/
private theorem transport_app
    (F : (Diagram.semanticLaws T J).FullSubcategory ⥤ (Diagram.semanticLaws T J).FullSubcategory)
    (e : F = 𝟭 _) (f : A ⟶ B) (s : T.signature.SortType) (U : Cᵒᵖ)
    (x : ((F.obj A).obj.carrier s).val.obj U) (y : (A.obj.carrier s).val.obj U) (h : HEq x y) :
    HEq (((F.map f).hom.onSort s).val.app U x) ((f.hom.onSort s).val.app U y) := by
  subst F
  cases h
  rfl

/-- At a fixed site the graph read on the model subcategory still contains
the original arrow on every section. -/
private theorem site_action (f : A ⟶ B) (s : T.signature.SortType) (U : Cᵒᵖ)
    (x : (A.obj.carrier s).val.obj U) (y : (B.obj.carrier s).val.obj U) :
    ((((Diagram.modelIso T J).hom.toFunctor.map f).hom.val s).val.graph U x y ↔
      (f.hom.onSort s).val.app U x = y) := by
  rw [SheafGraph.mem_iff, ← Diagram.assembleHom_app]
  exact iff_of_eq (congrArg (fun z => z = y) (eq_of_heq
    (transport_app _ (Row.ofIso_recovery (Diagram.modelIso T J)) f s U x x HEq.rfl)))

end Site

section Graphs

variable {R T} {A B : (Diagram.semanticLaws T (relative R)).FullSubcategory}

/-- Evaluate the original model map at the spectrum of every test algebra. -/
private theorem test_action (f : A ⟶ B) (s : T.signature.SortType) (U : (Site R)ᵒᵖ)
    (x : (A.obj.carrier s).val.obj ((spectrum R).op.obj U))
    (y : (B.obj.carrier s).val.obj ((spectrum R).op.obj U)) :
    ((((modelEquivalence R T).functor.map f).hom.val s).val.graph U x y ↔
      (f.hom.onSort s).val.app ((spectrum R).op.obj U) x = y) :=
  site_action ((DenseTests.restricted (spectrum R) (topology R) (relative R)
    (Diagram.semanticLaws T (relative R)) (Diagram.semanticLaws T (topology R))
    (fun M => forall_congr' fun l => DenseTests.holds_iff _ _ _ M (T.law l))).map f) s U x y

/-- All finite section observations characterize the image of an ambient
map between the same endpoints. Negative graph entries are included. -/
theorem algebra_map_iff (f : A ⟶ B)
    (g : (modelEquivalence R T).functor.obj A ⟶ (modelEquivalence R T).functor.obj B) :
    (modelEquivalence R T).functor.map f = g ↔
      ∀ s (U : (Site R)ᵒᵖ) (x : (A.obj.carrier s).val.obj ((spectrum R).op.obj U))
        (y : (B.obj.carrier s).val.obj ((spectrum R).op.obj U)),
        (g.hom.val s).val.graph U x y ↔ (f.hom.onSort s).val.app ((spectrum R).op.obj U) x = y := by
  refine ⟨fun e => e ▸ test_action f, fun h => ?_⟩
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  funext s
  apply SheafGraph.ext
  intro U x
  apply (SheafGraph.mem_iff _ U x _).mp
  exact (test_action f s U x _).mpr ((h s U x _).mp ((SheafGraph.mem_iff _ U x _).mpr rfl))

/-- Every algebra-test arrow identifies exactly one actual model map,
including its values over test schemes that are not affine. -/
theorem algebra_arrow
    (g : (modelEquivalence R T).functor.obj A ⟶ (modelEquivalence R T).functor.obj B) :
    ∃! f : A ⟶ B,
      ∀ s (U : (Site R)ᵒᵖ) (x : (A.obj.carrier s).val.obj ((spectrum R).op.obj U))
        (y : (B.obj.carrier s).val.obj ((spectrum R).op.obj U)),
        (g.hom.val s).val.graph U x y ↔ (f.hom.onSort s).val.app ((spectrum R).op.obj U) x = y := by
  let K := (modelEquivalence R T).fullyFaithfulFunctor
  refine ⟨K.preimage g, (algebra_map_iff _ g).mp (K.map_preimage g), fun f hf => ?_⟩
  exact K.map_injective (((algebra_map_iff f g).mpr hf).trans (K.map_preimage g).symm)

/-- Specifying a test identification prescribes both inverse graphs in
the named category. No separate representative of a sheaf is required. -/
theorem algebra_identification
    (g : (modelEquivalence R T).functor.obj A ≅ (modelEquivalence R T).functor.obj B) :
    ∃! f : A ≅ B,
      ∀ s (U : (Site R)ᵒᵖ) (x : (A.obj.carrier s).val.obj ((spectrum R).op.obj U))
        (y : (B.obj.carrier s).val.obj ((spectrum R).op.obj U)),
        ((g.hom.hom.val s).val.graph U x y ↔
          (f.hom.hom.onSort s).val.app ((spectrum R).op.obj U) x = y) ∧
        ((g.inv.hom.val s).val.graph U y x ↔
          (f.inv.hom.onSort s).val.app ((spectrum R).op.obj U) y = x) := by
  let K := (modelEquivalence R T).fullyFaithfulFunctor
  let f := K.preimageIso g
  have h := (algebra_map_iff f.hom g.hom).mp (K.map_preimage g.hom)
  have q := (algebra_map_iff f.inv g.inv).mp (K.map_preimage g.inv)
  exact ⟨f, fun s U x y => ⟨h s U x y, q s U y x⟩,
    fun e he => Iso.ext ((algebra_arrow g.hom).unique (fun s U x y => (he s U x y).1) h)⟩

/-- The second table of a named candidate tests each local existential
and disjunction on the original covers, with no global witness condition. -/
theorem algebra_formula {Γ : List T.signature.SortType} (p : Formula T.signature Γ)
    (U : Site R) (x : (sheafTuple A.obj.carrier Γ).val.obj (op ((spectrum R).obj U))) :
    (((algebraTests T R).val.reading.functor.obj A).snd.obj).formula p (op U) x ↔
      x ∈ (A.obj.interpretFormula p).carrier.obj (op ((spectrum R).obj U)) :=
  reading_formula R A.obj p U x

end Graphs

end SHIGURE.Reconstruction.Relative.Modes
