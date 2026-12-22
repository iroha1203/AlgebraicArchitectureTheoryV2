import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAlgorithm
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRealization
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRecords

/-! # Timed changes in the local model category (§E.4, Theorems 22.5 and 23.2)

## Implementation notes

Unlike a marked conditional change, an interior step has neither endpoint
marked in advance. The independent inputs here are the original two
model inventories, one permitted interpretation, and the parameter and
witness tables. The step comparisons retain the permitted pair of theory
components of the actual local square. The comparison of restricted records
keeps exactly the parameter and witness correspondences tested by the solver.
-/

noncomputable section

universe u v w p ph b bh

namespace SHIGURE.TimedPaths.Native.Local

open CategoryTheory Reconstruction SemanticChanges FiniteDetermination.Search
  FiniteDetermination.Search.Labeling

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
  {P : Type p} [Groupoid.{ph} P] {B : Type b} [Groupoid.{bh} B]
  (S : Steps L P) (D : Restrictions S.Solution B)

/-- A local semantic arrow over the listed interpretation on the given named models. -/
abbrev Changes :=
  Σ t : P, Σ a : (S.left t).Lawful, Σ b : (S.right t).Lawful,
    {f : Translated.reading.obj ((S.left t).endpoint a) ⟶
      Translated.reading.obj ((S.right t).endpoint b) //
        f.base = Theory.ofInterpretation (S.word t)}

/-- Every local arrow over the indicated interpretation is recovered by exactly one table. -/
def changes : S.Solution ≃ Changes S :=
  S.nativeEquiv.trans (Equiv.sigmaCongrRight fun t =>
    Equiv.sigmaCongrRight fun a => Equiv.sigmaCongrRight fun b =>
      Translated.fixedHomEquiv ((S.left t).endpoint a) ((S.right t).endpoint b)
        (Theory.ofInterpretation (S.word t)))

/-- Each actual step keeps its tag and has the prescribed component on state maps. -/
theorem changes_val (x : S.Solution) :
    (changes S x).1 = x.raw.tag ∧ (changes S x).2.2.2.val = Translated.reading.map x.hom :=
  ⟨rfl, rfl⟩

/-- The unmarked comparison of changes supplied by Theorem 22.5. -/
abbrev step := S.native ⋙ Relative.Changes.native.functor

/-- All local comparison squares with their joint tag in the prescribed catalogue. -/
abbrev Square (x y : S.Solution) :=
  Σ g : x.raw.tag ⟶ y.raw.tag, {q : (step S).obj x ⟶ (step S).obj y //
    q.iso.hom.left.base = (L.theoryIso (S.src.map g)).hom ∧
    q.iso.hom.right.base = (L.theoryIso (S.tgt.map g)).hom}

/-- Full recovery at an unmarked step, with both theory projections checked. -/
def squares (x y : S.Solution) : (x ⟶ y) ≃ Square S x y :=
  let arrow : (Arrow.mk x.hom ≅ Arrow.mk y.hom) ≃ (S.native.obj x ⟶ S.native.obj y) :=
    ⟨fun q => ⟨q⟩, fun q => q.iso, fun _ => rfl, fun _ => rfl⟩
  let localHom := arrow.trans Relative.Changes.native.fullyFaithfulFunctor.homEquiv
  ((x.squareEquiv y).trans (x.actualSquareEquiv y)).trans
    (Equiv.sigmaCongrRight fun _ => localHom.subtypeEquiv fun _ => Iff.rfl)

/-- A computed comparison reads as exactly its permitted name and its actual square. -/
theorem squares_val {x y : S.Solution} (f : x ⟶ y) :
    (squares S x y f).1 = f.val.1 ∧ (squares S x y f).2.val = (step S).map f :=
  ⟨rfl, rfl⟩

/-- The object and arrow criteria of Setting 22.4 on the displayed primitive tables.
The three arrow tests check the comparison, parameter and witness separately. -/
def criteria : Relative.Criteria (S.Solution × B) where
  objects := Reconstruction.Tables.read D.objects.valid
  arrows x y := Reconstruction.Tables.read (fun f => (D.compare x y).valid f)
  refl hx := D.refl hx
  trans hx hy hz f g hf hg := D.trans hx hy hz f g hf hg
  symm {x y} hx hy f hf := by
    change (D.compare y x).valid (inv f)
    rw [← Groupoid.inv_eq_inv]
    exact D.symm hx hy f hf

/-- Read the combined step using exactly the primitive conditions of the finite search. -/
def records : D.Record ⥤ (criteria S D).Record where
  obj x := ⟨x.data, x.valid⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restore the same named input and each accepted witness correspondence. -/
def restore : (criteria S D).Record ⥤ D.Record where
  obj x := ⟨x.data, x.admitted⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The search and the relative tables agree strictly on the chosen names. -/
def recordIso : Cat.of D.Record ≅ Cat.of (criteria S D).Record where
  hom := (records S D).toCatHom
  inv := (restore S D).toCatHom
  hom_inv_id := Cat.ext rfl
  inv_hom_id := Cat.ext rfl

/-- Read a change from the local relative record without forgetting the witness in its domain. -/
def rules : (criteria S D).Record ⥤ ChangeGroupoid Translated.Total.{u} :=
  (criteria S D).underlying ⋙ CategoryTheory.Prod.fst _ _ ⋙ step S

/-- The exact natural comparison required by the fixed-path map of Chapter 8. -/
def cell : records S D ⋙ rules S D ≅ (D.underlying ⋙ S.native) ⋙ mapChanges Translated.reading :=
  Iso.refl _

/-- The finite solver lists precisely the admitted local changes with all witness choices. -/
def admissible : D.Record ≃
    {p : Changes S × B // D.objects.valid ((changes S).symm p.1, p.2)} :=
  restrictedObjects D (changes S)

/-- At both endpoints the tagged local square retains its witness correspondence. -/
def compared (x y : D.Record) :
    (x ⟶ y) ≃ {p : Square S x.data.1 y.data.1 × (x.data.2 ⟶ y.data.2) //
      (D.compare x.data y.data).valid ((squares S _ _).symm p.1, p.2)} :=
  restrictedHom D x y (squares S _ _)

/-- All three maps agree on each actual comparison in the relative table. -/
theorem compared_val {x y : D.Record} (f : x ⟶ y) :
    (compared S D x y f).val.1.1 = f.val.1.val.1 ∧
    (compared S D x y f).val.1.2.val = (rules S D).map ((records S D).map f) ∧
    (compared S D x y f).val.2 = D.witnesses.map f :=
  ⟨rfl, rfl, rfl⟩

end SHIGURE.TimedPaths.Native.Local
