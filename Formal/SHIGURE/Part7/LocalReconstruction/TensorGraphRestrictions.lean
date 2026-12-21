import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphTransport

/-! # Restricting tensor tables along supported declarations (Theorem 22.2a)

## Implementation notes

An interpretation already provides its typing and Law checks. Pulling
back a table uses the recovered multilinear maps. The calculation for a
substitution of names identifies this functor with the direct restriction
of operations and quantities in Chapter 4. The functor equations also
control maps between distinct local objects. They do not require the
interpretation to be an injection, or the maps of models to be invertible.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open CategoryTheory SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {P Q T : Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q) (A : CommAlgCat.{u} k)

/-- Restrict by the interpretation on each operation and each quantity. -/
def reindex : Models Q A ⥤ Models P A :=
  ReadingTransport.transport (modelIso Q A) (modelIso P A) (modelPullback i A)

/-- The selection of carrier tables is exactly the specified selection of sorts. -/
theorem reindex_carrier (X : Models Q A) (s : P.signature.SortType) :
    ((reindex i A).obj X).obj.carrier s = X.obj.carrier (i.onSort s) := by
  change (Object.read (structurePullback
    (i.toSubstitution.mapScalars (algebraMap k A)) X.obj.assemble)).carrier s = _
  rw [Object.read_carrier]
  exact congrArg (fun Y => (Object.carrier Y) (i.onSort s)) (Object.read_assemble X.obj)

/-- A selection of names retains the original Part II rows on its whole support. -/
theorem reindex_names (n : SignatureNames P.signature Q.signature)
    (h : i.toSubstitution = SemanticChanges.TensorTheory.Substitution.ofNames n) (X : Models Q A) :
    ((reindex i A).obj X).obj = Object.read (X.obj.assemble.restrict n) := by
  change Object.read (structurePullback
    (i.toSubstitution.mapScalars (algebraMap k A)) X.obj.assemble) = _
  rw [h, mapScalars_names, structurePullback_ofNames]

/-- Restriction is independent of the representative chosen for a theory morphism. -/
theorem reindex_eq (j : SemanticChanges.TensorTheory.Interpretation P Q) (h : i.Equivalent j) :
    reindex i A = reindex j A :=
  congrArg (ReadingTransport.transport (modelIso Q A) (modelIso P A)) (modelPullback_eq i j h A)

/-- Reading commutes with substitution, including the action on arbitrary comparisons. -/
theorem reindex_reading :
    reading Q A ⋙ reindex i A = modelPullback i A ⋙ reading P A :=
  ReadingTransport.reading (modelIso Q A) (modelIso P A) _

/-- Assembly recovers the native pullback of all Law models and every map. -/
theorem reindex_assembly :
    reindex i A ⋙ assembly P A = assembly Q A ⋙ modelPullback i A :=
  ReadingTransport.assembly (modelIso Q A) (modelIso P A) _

/-- A comparison on the selected sorts has its original values after assembly. -/
theorem reindex_map (X Y : Models Q A) (f : X ⟶ Y) :
    HEq ((assembly P A).map ((reindex i A).map f))
      ((modelPullback i A).map ((assembly Q A).map f)) := by
  change HEq ((reindex i A ⋙ assembly P A).map f)
    ((assembly Q A ⋙ modelPullback i A).map f)
  rw [reindex_assembly]

/-- Selecting all declarations without substitution is the identity on tables. -/
theorem reindex_identity (P : Presentation k) :
    reindex (SemanticChanges.TensorTheory.Interpretation.identity P) A = 𝟭 _ := by
  unfold reindex
  rw [modelPullback_identity, ReadingTransport.transport_id]

/-- Two successive restrictions use the composite substitution in the original order. -/
theorem reindex_comp (j : SemanticChanges.TensorTheory.Interpretation Q T) :
    reindex j A ⋙ reindex i A = reindex (j.comp i) A := by
  unfold reindex
  rw [ReadingTransport.transport_comp, modelPullback_comp]

/-- The square of restrictions and changes of coefficients commutes strictly. -/
theorem reindex_change {B : CommAlgCat.{u} k} (f : A ⟶ B) :
    reindex i A ⋙ change P f = change Q f ⋙ reindex i B :=
  ReadingTransport.transport_square (modelIso Q A) (modelIso P A) (modelIso P B)
    (modelIso Q B) (model_coefficient_square i f)

/-- For the free presentation of scalar extension, the square uses the
isomorphisms sending each generator to its pure tensor. -/
def reindex_quotientChange {B : CommAlgCat.{u} k} (f : A ⟶ B) :
    reindex i A ⋙ quotientChange P f ≅ quotientChange Q f ⋙ reindex i B :=
  Functor.isoWhiskerLeft (reindex i A) (quotientComparison P f) ≪≫
    eqToIso (reindex_change i A f) ≪≫
    Functor.isoWhiskerRight (quotientComparison Q f).symm (reindex i B)

end SHIGURE.Reconstruction.TensorGraphs
