import Formal.SHIGURE.Part7.LocalReconstruction.CopyingTranslation
import Formal.SHIGURE.Part2.Recovery.LocalLawDescent

/-! # Testing the full copying conditions (Theorem 22.2a)

## Implementation notes

The same two constants on a product spectrum separate the admitted Law
from a single global disjunct. They also separate the identity graph from
a natural permutation of the carrier which exchanges the two constants.
The latter fails both ordinary and translated comparison equations.
-/

namespace SHIGURE.Reconstruction.SheafExamples

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying SheafTables CopyingTables SemanticChanges

universe u

noncomputable section

/-- The two-value signature with a single specified Law. -/
def designated (l : Law twoValueSignature.{u}) : Theory.{u} :=
  ⟨twoValueSignature, PUnit, fun _ => l⟩

/-- Both constants are allowed in the intended theory. -/
abbrev eitherValue := designated twoValueLaw.{u}

/-- The competing Law demands equality to the first constant on every test. -/
def onlyZero : Law twoValueSignature.{u} := ⟨[PUnit.unit], .truth, equalDesignated false⟩

variable (k : Type u) [CommRing k]

/-- A genuine locally split model of the allowed disjunction. -/
def twoValueModel : ZariskiCopyingModels eitherValue (k × k) :=
  (constantCopyingModelFunctor eitherValue (k × k)).obj
    ⟨twoValueStructure, fun _ => twoValueLaw_native⟩

/-- The entire diagram of operations and predicates for these two labels. -/
abbrev entries := Diagram.read (constantStructure (productSpectrum k) twoValueStructure)

/-- The indicated Law is satisfied and the stronger Law fails on the very same tables. -/
theorem law_pair [Nontrivial k] :
    (entries k).holds twoValueLaw ∧ ¬ (entries k).holds onlyZero := by
  rw [entries, Diagram.read_holds_iff, Diagram.read_holds_iff]
  refine ⟨productChoice_law k, ?_⟩
  intro h
  apply productChoice_no_global_disjunct k false
  exact h (whole k) (SheafPredicate.mem_truth _ _)

/-- Splitting of the whole structure relative to the designated theory also
distinguishes the two cases. A putative second splitting would imply the false Law. -/
theorem simultaneous_pair [Nontrivial k] :
    Simultaneous eitherValue (entries k) ∧ ¬ Simultaneous (designated onlyZero) (entries k) := by
  rw [simultaneous_iff, simultaneous_iff, entries, Diagram.assemble_read]
  refine ⟨(twoValueModel k).property.1, ?_⟩
  rintro ⟨C, h⟩
  apply (law_pair k).2
  rw [entries, Diagram.read_holds_iff]
  apply holdsLaw_of_openCover C
  intro i
  obtain ⟨M, ⟨e⟩⟩ := h i
  exact SheafStructure.holdsLaw_of_iso e.symm onlyZero
    (constantStructure_holdsLaw M.obj onlyZero (M.property PUnit.unit))

/-- Each of the two inputs gives a constant section at the entire test. -/
def label (b : Bool) : LocallyConstant (productSpectrum k) (ULift.{u} Bool) :=
  LocallyConstant.const _ (ULift.up b)

/-- No preserving map can send the second distinguished section to the first.
Endpoint equalities allow the same test on any assembled presentation. -/
theorem no_exchange [Nontrivial k]
    {A B : SheafStructure twoValueSignature (Scheme.zariskiTopology.over (productSpectrum k))}
    (ha : A = (twoValueModel k).obj) (hb : B = (twoValueModel k).obj) (f : A ⟶ B)
    (x : (A.carrier PUnit.unit).val.obj (whole k)) (y : (B.carrier PUnit.unit).val.obj (whole k))
    (hx : HEq x (label k true)) (hy : HEq y (label k false)) :
    (f.onSort PUnit.unit).val.app (whole k) x ≠ y := by
  subst A B
  have ex := eq_of_heq hx
  have ey := eq_of_heq hy
  subst x y
  let z : (sheafTuple (twoValueModel k).obj.carrier []).val.obj (whole k) :=
    ⟨fun i => nomatch i⟩
  have h : (f.onSort PUnit.unit).val.app (whole k) (label k true) = label k true :=
    congrArg (fun g => g.val.app (whole k) z) (f.preservesTotal (ULift.up true))
  intro he
  let p : productSpectrum k := Classical.choice (inferInstance : Nonempty (PrimeSpectrum (k × k)))
  exact Bool.false_ne_true (congrArg (fun a : LocallyConstant (productSpectrum k) (ULift.{u} Bool) =>
    (a p).down) (he.symm.trans h))

/-- The underlying sheaf permutation exchanges the Boolean labels. -/
def swapMap := constantCarrierMap (productSpectrum k)
  (fun b : ULift.{u} Bool => ULift.up (!b.down))

/-- The permutation is natural for the transports reconstructed from the carrier tables. -/
def exchange : Diagram.Family (entries k) (entries k) := fun s =>
  ⟨(SheafGraph.read (swapMap k)).val, by
    intro U V f x
    have hr (z : ((entries k).carrier s).val.obj U) :
        ((entries k).carrier s).val.map f z =
          (constantCarrier (productSpectrum k) (ULift.{u} Bool)).val.map f z :=
      Transport.value_read (constantCarrier (productSpectrum k) (ULift.{u} Bool)).val f z
    rw [hr, hr]
    exact (SheafGraph.read (swapMap k)).property f x⟩

/-- Its graph sends the designated second section to the first. -/
theorem exchange_value :
    SheafGraph.value (exchange k PUnit.unit) (whole k) (label k true) = label k false :=
  SheafGraph.value_read (swapMap k) (whole k) (label k true)

/-- The identity comparison supplies the admitted graph family. -/
abbrev identityComparison : Diagram.Arrow (entries k) (entries k) := 𝟙 (entries k)

/-- A natural carrier graph must still satisfy the primitive equations. -/
theorem compatible_pair [Nontrivial k] :
    Diagram.Compatible (identityComparison k).val ∧ ¬ Diagram.Compatible (exchange k) := by
  refine ⟨(identityComparison k).property, ?_⟩
  intro h
  let f := Diagram.assembleHom (A := entries k) (B := entries k) ⟨exchange k, h⟩
  exact no_exchange k (Diagram.assemble_read _) (Diagram.assemble_read _) f
    (label k true) (label k false) HEq.rfl HEq.rfl (exchange_value k)

/-- The admissible copying presentation, with both constants and its Law. -/
abbrev admitted := (reading eitherValue (productSpectrum k)).obj (twoValueModel k)

/-- Even for the identity interpretation, a natural exchange of values
fails the translated preserving equations. The identity gives a positive comparison. -/
theorem translated_pair [Nontrivial k] :
    let i := Interpretation.identity eitherValue
    let A := admitted k
    (∃ d : Graphs i A A, Preserves i A A d) ∧ ¬ Preserves i A A (exchange k) := by
  intro i A
  let e : A ⟶ (translate i (productSpectrum k)).obj A :=
    eqToHom (Functor.congr_obj (translate_id eitherValue _) A).symm
  let d := (localHomEquiv i A A).symm e
  refine ⟨⟨d.val, d.property⟩, ?_⟩
  intro h
  let q : Comparison i A A := ⟨exchange k, h⟩
  let M := (assembly eitherValue (productSpectrum k)).obj A
  have ha : M.obj = (twoValueModel k).obj := Diagram.assemble_read _
  have hb : ((CopyingTheory.pullback i (productSpectrum k)).obj M).obj = (twoValueModel k).obj :=
    (congrArg ObjectProperty.FullSubcategory.obj
      (Functor.congr_obj (CopyingTheory.pullback_identity _) M)).trans ha
  exact no_exchange k ha hb (modelHomEquiv i A A q).hom
    (label k true) (label k false) HEq.rfl HEq.rfl
    ((modelHomEquiv_onSort_apply i A A q PUnit.unit (whole k) (label k true)).trans (exchange_value k))

end

end SHIGURE.Reconstruction.SheafExamples
