import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDeclarationContexts
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainSpecified

/-! # Restriction to retained tensor declarations and their supports

## Implementation notes

Theorem 22.2a(1) uses the chosen declaration contexts of Chapter 7.
Keeping a partial symbol retains both its input submodule and its value,
with the original output cast. We restrict representatives under their
support proofs before using equality of theory arrows. Restricting an
arbitrary representative of a quotient arrow would discard the required
support of the actual programs and of their comparison derivations.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.SpecifiedTables

open CategoryTheory SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {P Q W : Specified.Presentation k}
    (i : Specified.Interpretation P Q) (R : CommAlgCat.{u} k)

/-- The pullback on local tables along the prescribed typed programs and names. -/
def reindex : Models Q R ⥤ Models P R :=
  ReadingTransport.transport (modelIso Q R) (modelIso P R) (Specified.pullback i R)

/-- Reading retains the whole restricted structure on both objects and morphisms. -/
theorem reindex_reading :
    reading Q R ⋙ reindex i R = Specified.pullback i R ⋙ reading P R :=
  ReadingTransport.reading (modelIso Q R) (modelIso P R) _

/-- Assembly intertwines the original interpretation and its action on tables. -/
theorem reindex_assembly :
    reindex i R ⋙ assembly P R = assembly Q R ⋙ Specified.pullback i R :=
  ReadingTransport.assembly (modelIso Q R) (modelIso P R) _

/-- The pullback is determined by the theory arrow in the coherent family of
Chapter 7. This comparison uses all the diagram arrows of the native category. -/
theorem reindex_eq (j : Specified.Interpretation P Q) (h : i.arrow = j.arrow) :
    reindex i R = reindex j R := by
  obtain ⟨F, _, pull, _⟩ := Specified.bundled k
  have a := pull R i
  rw [h] at a
  exact congrArg (ReadingTransport.transport (modelIso Q R) (modelIso P R))
    (eq_of_heq (a.symm.trans (pull R j)))

/-- Identity programs, relation names and partial declarations act by identity. -/
theorem reindex_identity (P : Specified.Presentation k) :
    reindex (.id P) R = 𝟭 _ := by
  unfold reindex
  rw [Specified.theory_identity, ReadingTransport.transport_id]

/-- Consecutive restrictions compose by their original programs and name maps. -/
theorem reindex_comp (j : Specified.Interpretation Q W) :
    reindex j R ⋙ reindex i R = reindex (j.comp i) R := by
  unfold reindex
  rw [ReadingTransport.transport_comp, Specified.theory_composition]

/-- For the specified coefficient mode every scalar map commutes with restriction. -/
theorem reindex_change {S : CommAlgCat.{u} k} (f : R ⟶ S) :
    reindex i R ⋙ change P f = change Q f ⋙ reindex i S :=
  ReadingTransport.transport_square (modelIso Q R) (modelIso P R) (modelIso P S) (modelIso Q S)
    (Specified.coefficient_square i f)

/-- Evaluation of the restricted table commutes with assembly and reading
at an arbitrary interpretation, prior to selecting subcontexts. -/
theorem reindex_obj (A : Models Q R) :
    ((reindex i R).obj A).obj =
      Object.read ((Specified.pullback i R).obj ((assembly Q R).obj A)).obj :=
  reading_obj P R ((Specified.pullback i R).obj ((assembly Q R).obj A))

section Tables

variable {K : Type u} [CommRing K] {σ : Signature.{u}}
    {D : Object K σ} {N : TensorDomainStructure.Diagrams K σ}

/-- Identify the entire membership and inclusion report from the object
comparison, before specializing either endpoint to an interpretation. -/
private theorem relation_of_read (e : D = Object.read N) (r : σ.Rel) :
    HEq (D.rel r) (Extension.relTable N r) := by
  subst D
  exact Object.read_rel N r

/-- The same object comparison retains the domain and the value graph. -/
private theorem partial_of_read (e : D = Object.read N) (p : σ.Partial) :
    HEq (D.op p) (Extension.opTable N p) := by
  subst D
  exact Object.read_op N p

end Tables

/-- The whole relation table reads the actual relation selected by the
interpretation. This includes negative graph entries. -/
theorem reindex_relation (A : Models Q R) (r : P.Rel) :
    let B := (assembly Q R).obj A
    let N := (Specified.pullback i R).obj B
    HEq (((reindex i R).obj A).obj.rel r) (Extension.relTable N.obj r) :=
  relation_of_read (reindex_obj i R A) r

/-- Reindexing retains the selected domain together with the map on that domain. -/
theorem reindex_partial (A : Models Q R) (p : P.Partial) :
    let B := (assembly Q R).obj A
    let N := (Specified.pullback i R).obj B
    HEq (((reindex i R).obj A).obj.op p) (Extension.opTable N.obj p) :=
  partial_of_read (reindex_obj i R A) p

variable {U V Z : Specified.Context P} {X Y : Specified.Context Q}

/-- A representative whose entire program supports lie in the target context
acts on the selected tables. -/
def supported (U : Specified.Context P) (X : Specified.Context Q)
    (h : Specified.Supported i U X) : Models X.selected R ⥤ Models U.selected R :=
  reindex (Specified.restrictRepresentative i U X h) R

/-- Supported comparison derivations give identical restrictions, provided the
relation and partial names agree as required by the specified mode. -/
theorem supported_eq {j : Specified.Interpretation P Q} (w : Specified.Comparison i j)
    (hi : Specified.Supported i U X) (hj : Specified.Supported j U X)
    (trees : ComparisonSupported w.program U.total X.total) :
    supported i R U X hi = supported j R U X hj := by
  let q := w.restrict U X hi hj trees
  exact reindex_eq _ R _ (Quotient.sound ⟨⟨q.program⟩, q.relations, q.partials⟩)

/-- Pullback along a declaration inclusion preserving the required sorts. -/
def restrict (h : U ≤ V) : Models V.selected R ⥤ Models U.selected R :=
  reindex (Specified.Context.between h) R

/-- Restricting a context to itself loses no table entries. -/
theorem restrict_id (U : Specified.Context P) : restrict R (le_refl U) = 𝟭 _ :=
  (reindex_eq _ R (.id U.selected) (Specified.Context.between_id U)).trans
    (reindex_identity R U.selected)

/-- Restriction through an intermediate support agrees with direct restriction. -/
theorem restrict_comp (h : U ≤ V) (g : V ≤ Z) :
    restrict R g ⋙ restrict R h = restrict R (h.trans g) :=
  (reindex_comp (Specified.Context.between h) R (Specified.Context.between g)).trans
    (reindex_eq _ R _ (Specified.Context.between_comp h g))

/-- The two paths of a supported representative through nested contexts coincide. -/
theorem supported_square (h : U ≤ V) (g : X ≤ Y)
    (small : Specified.Supported i U X) (large : Specified.Supported i V Y) :
    supported i R V Y large ⋙ restrict R h =
      restrict R g ⋙ supported i R U X small := by
  unfold supported restrict
  rw [reindex_comp, reindex_comp]
  exact reindex_eq _ R _ (Specified.Context.representativeSquare i h g small large)

/-- An arbitrary scalar map commutes with selection of declarations. -/
theorem restrict_change (h : U ≤ V) {S : CommAlgCat.{u} k} (f : R ⟶ S) :
    restrict R h ⋙ change U.selected f = change V.selected f ⋙ restrict S h :=
  reindex_change (Specified.Context.between h) R f

/-- The underlying object of the restricted table is read from the
native model of the selected context. -/
theorem restrict_obj (h : U ≤ V) (A : Models V.selected R) :
    ((restrict R h).obj A).obj =
      Object.read ((Specified.Context.models h R).obj ((assembly V.selected R).obj A)).obj :=
  reindex_obj (Specified.Context.between h) R A

/-- The recovered relation is the inverse image of the actual ambient
relation. The graph equality and the submodule equation are simultaneous. -/
theorem restrict_relation (h : U ≤ V) (A : Models V.selected R) (r : U.relations) :
    let B := (assembly V.selected R).obj A
    let N := (Specified.Context.models h R).obj B
    let j := (Specified.Context.between h).substitution.mapScalars (algebraMap k R)
    HEq (((restrict R h).obj A).obj.rel r) (Extension.relTable N.obj r) ∧
      N.obj.rel r = (B.obj.rel ⟨r.val, h.2.1 r.property⟩).comap
        (domainInputs B.obj.toTensorStructure j.onSort _ _ (j.relationInputs r)).toLinearMap :=
  ⟨relation_of_read (restrict_obj R h A) r,
    Specified.Context.models_relation h R ((assembly V.selected R).obj A) r⟩

/-- The selected domain and value map are read as a single graph. The two
formulae use the retained name and output identification at every point. -/
theorem restrict_partial (h : U ≤ V) (A : Models V.selected R) (p : U.partials) :
    let B := (assembly V.selected R).obj A
    let N := (Specified.Context.models h R).obj B
    let j := (Specified.Context.between h).substitution.mapScalars (algebraMap k R)
    let e := domainInputs B.obj.toTensorStructure j.onSort _ _ (j.partialInputs p)
    HEq (((restrict R h).obj A).obj.op p) (Extension.opTable N.obj p) ∧
      N.obj.dom p = (B.obj.dom ⟨p.val, h.2.2 p.property⟩).comap e.toLinearMap ∧
      ∀ x : N.obj.dom p, N.obj.partialValue p x =
        (eqToIso (congrArg B.obj.carrier (j.partialOutput p).symm)).hom
          (B.obj.partialValue ⟨p.val, h.2.2 p.property⟩ ⟨e x.val, x.property⟩) :=
  ⟨partial_of_read (restrict_obj R h A) p,
    Specified.Context.models_domain h R ((assembly V.selected R).obj A) p,
    Specified.Context.models_partialValue h R ((assembly V.selected R).obj A) p⟩

/-- At every retained sort, assembly of the restricted comparison is exactly
the original comparison at that sort, with the endpoint equalities understood. -/
theorem restrict_map (h : U ≤ V) {A B : Models V.selected R} (f : A ⟶ B) (s) :
    HEq (((assembly U.selected R).map ((restrict R h).map f)).hom.val s)
      (((assembly V.selected R).map f).hom.val ((Context.namesOfLE h.1).val.onSort s)) := by
  have e := reindex_assembly (Specified.Context.between h) R
  change HEq (((restrict R h ⋙ assembly U.selected R).map f).hom.val s) _
  unfold restrict
  rewrite [e]
  exact heq_of_eq (Specified.Context.models_onSort h R ((assembly V.selected R).map f) s)

end SHIGURE.Reconstruction.TensorDomains.SpecifiedTables
