import Formal.SHIGURE.Part3.SemanticChanges.TensorDeclarationContexts
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDomainFamily

/-! # Selecting specified tensor relations, domains, and partial values

A partial symbol selects both its declared submodule and its map on that submodule.
Its ordered argument sorts and result sort belong to the selected total context.
-/

open CategoryTheory
universe u j h
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified
variable {k : Type u} [CommRing k] {P Q W : Presentation k}

/-- A declaration context of Setting 7.1 retains each selected diagram together with its sorts. -/
structure Context (P : Presentation k) where
  total : TensorTheory.Context P.totalTheory
  relations : Set P.Rel
  partials : Set P.Partial
  relationInputs (r : relations) : ∀ s ∈ P.relInputs r.val, Declaration.sort s ∈ total.kept
  partialInputs (p : partials) : ∀ s ∈ (P.partialArity p.val).inputs, Declaration.sort s ∈ total.kept
  partialOutput (p : partials) : Declaration.sort (P.partialArity p.val).output ∈ total.kept

/-- Context inclusion compares the total declarations and the two sets of diagram names. -/
instance : Preorder (Context P) where
  le U V := U.total ≤ V.total ∧ U.relations ⊆ V.relations ∧ U.partials ⊆ V.partials
  le_refl _ := ⟨le_rfl,Set.Subset.rfl,Set.Subset.rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

/-- Read the ordered inputs of each retained diagram and the output of each retained partial map. -/
def Context.selected (U : Context P) : Presentation k where
  totalTheory := U.total.selected
  Rel := U.relations
  Partial := U.partials
  relInputs r := (P.relInputs r.val).attach.map fun s => U.total.readSort s.val (U.relationInputs r _ s.property)
  partialArity p :=
    ⟨(P.partialArity p.val).inputs.attach.map (fun s => U.total.readSort s.val (U.partialInputs p _ s.property)),
      U.total.readSort _ (U.partialOutput p)⟩

omit [CommRing k] in
/-- The selected names recover every occurrence in an ordered input list. -/
private theorem readInputs_spec (U : TensorTheory.Context P.totalTheory)
    (xs : List P.totalTheory.signature.SortType) (h : ∀ s ∈ xs, Declaration.sort s ∈ U.kept) :
    (xs.attach.map (fun s => U.readSort s.val (h _ s.property))).map U.names.val.onSort = xs := by
  rw [List.map_map]
  exact (List.map_congr_left (g := Subtype.val) (fun s _ => U.readSort_spec _ _)).trans
    (List.attach_map_subtype_val xs)

omit [CommRing k] in
/-- The original relation arity is recovered by the total context embedding. -/
private theorem relationInputs_spec (U : Context P) (r : U.relations) :
    (U.selected.relInputs r).map U.total.names.val.onSort = P.relInputs r.val :=
  readInputs_spec (P := P) U.total _ (U.relationInputs r)

omit [CommRing k] in
/-- The original domain arity is recovered by the total context embedding. -/
private theorem partialInputs_spec (U : Context P) (p : U.partials) :
    (U.selected.partialArity p).inputs.map U.total.names.val.onSort = (P.partialArity p.val).inputs :=
  readInputs_spec (P := P) U.total _ (U.partialInputs p)

omit [CommRing k] in
/-- The output of a selected partial operation still has its original sort name. -/
private theorem partialOutput_spec (U : Context P) (p : U.partials) :
    U.total.names.val.onSort (U.selected.partialArity p).output = (P.partialArity p.val).output :=
  U.total.readSort_spec _ _

/-- An injective target sort embedding detects equality of translated ordered arities. -/
private theorem map_inputs_of_square {A B C D : Type u} {xs : List A} {ys : List B}
    {n : A → C} {m : B → D} {t : A → B} (f : C → D) (hm : Function.Injective m)
    (comm : ∀ s, m (t s) = f (n s)) (he : (xs.map n).map f = ys.map m) :
    xs.map t = ys := by
  apply List.map_injective_iff.mpr hm
  simpa only [List.map_map, Function.comp_def, comm] using he

/-- Inclusion uses the fixed names of relations and partial maps at their recovered types. -/
def Context.between {U V : Context P} (h : U ≤ V) : Interpretation U.selected V.selected where
  program := TensorTheory.Context.between h.1
  relation r := ⟨r.val,h.2.1 r.property⟩
  partialOp p := ⟨p.val,h.2.2 p.property⟩
  relationInputs r := by
    apply map_inputs_of_square id V.total.names.property.1 (TensorTheory.Context.namesOfLE_sort h.1)
    rw [relationInputs_spec U r, List.map_id, relationInputs_spec]
  partialInputs p := by
    apply map_inputs_of_square id V.total.names.property.1 (TensorTheory.Context.namesOfLE_sort h.1)
    rw [partialInputs_spec U p, List.map_id, partialInputs_spec]
  partialOutput p := V.total.names.property.1
    (((TensorTheory.Context.namesOfLE_sort h.1 _).trans (partialOutput_spec U p)).trans
      (partialOutput_spec V ⟨p.val,h.2.2 p.property⟩).symm)

/-- Embed the selected diagrams and their ordered sorts in the ambient presentation. -/
def Context.inclusion (U : Context P) : Interpretation U.selected P where
  program := U.total.inclusion
  relation r := r.val
  partialOp p := p.val
  relationInputs := relationInputs_spec U
  partialInputs := partialInputs_spec U
  partialOutput := partialOutput_spec U

/-- Support includes the translated relation and domain/value symbols themselves,
as well as the complete selected programs and derivations on the total signature. -/
structure Supported (i : Interpretation P Q) (U : Context P) (V : Context Q) : Prop where
  programs : TensorTheory.Supported i.program U.total V.total
  relationNames (r : U.relations) : i.relation r.val ∈ V.relations
  partialNames (p : U.partials) : i.partialOp p.val ∈ V.partials

/-- Restrict the chosen representative, keeping each translated relation and partial name. -/
def restrictRepresentative (i : Interpretation P Q) (U : Context P) (V : Context Q)
    (h : Supported i U V) : Interpretation U.selected V.selected where
  program := restrictedInterpretation i.program U.total V.total h.programs
  relation r := ⟨i.relation r.val,h.relationNames r⟩
  partialOp p := ⟨i.partialOp p.val,h.partialNames p⟩
  relationInputs r := by
    apply map_inputs_of_square i.program.onSort V.total.names.property.1
      (restrictedPrograms_spec i.program U.total V.total h.programs).1
    rw [relationInputs_spec U r, relationInputs_spec]
    exact i.relationInputs r.val
  partialInputs p := by
    apply map_inputs_of_square i.program.onSort V.total.names.property.1
      (restrictedPrograms_spec i.program U.total V.total h.programs).1
    rw [partialInputs_spec U p, partialInputs_spec]
    exact i.partialInputs p.val
  partialOutput p := V.total.names.property.1
    (((restrictedPrograms_spec i.program U.total V.total h.programs).1 _).trans
      ((congrArg i.program.onSort (partialOutput_spec U p)).trans
        ((i.partialOutput p.val).trans (partialOutput_spec V ⟨i.partialOp p.val,h.partialNames p⟩).symm)))

/-- Derivable comparison on total programs, with the equalities of the two
translated relation names and of the two domain/value names. -/
structure Comparison {P Q : Presentation k} (i j : Interpretation P Q) where
  program : ComparisonWitness i.program j.program
  relations : i.relation = j.relation
  partials : i.partialOp = j.partialOp

/-- The given comparison trees restrict on the total theory, and equality of names restricts pointwise. -/
def Comparison.restrict {i j : Interpretation P Q} (w : Comparison i j)
    (U : Context P) (V : Context Q) (hi : Supported i U V) (hj : Supported j U V)
    (trees : ComparisonSupported w.program U.total V.total) :
    Comparison (restrictRepresentative i U V hi) (restrictRepresentative j U V hj) where
  program := restrictComparison w.program U.total V.total hi.programs hj.programs trees
  relations := funext fun r => Subtype.ext (congrFun w.relations r.val)
  partials := funext fun p => Subtype.ext (congrFun w.partials p.val)

/-- The declaration inclusion pulls back models with their submodules and partial maps. -/
def Context.models {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k) :=
  pullback (Context.between h) R

/-- Restriction acts on each linear family through the retained sort name. -/
theorem Context.models_onSort {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k)
    {A B : Models V.selected R} (f : A ⟶ B) (s) :
    (((Context.models h R).map f).hom.val s) = f.hom.val ((TensorTheory.Context.namesOfLE h.1).val.onSort s) := rfl

/-- The retained relation is the inverse image along the ordered input identification. -/
theorem Context.models_relation {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k)
    (A : Models V.selected R) (r : U.relations) :
    let i := ((Context.between h).substitution.mapScalars (algebraMap k R))
    (((Context.models h R).obj A).obj.rel r) = (A.obj.rel ⟨r.val,h.2.1 r.property⟩).comap
      (domainInputs A.obj.toTensorStructure i.onSort _ _ (i.relationInputs r)).toLinearMap := rfl

/-- The retained domain is the inverse image of the named partial domain. -/
theorem Context.models_domain {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k)
    (A : Models V.selected R) (p : U.partials) :
    let i := ((Context.between h).substitution.mapScalars (algebraMap k R))
    (((Context.models h R).obj A).obj.dom p) = (A.obj.dom ⟨p.val,h.2.2 p.property⟩).comap
      (domainInputs A.obj.toTensorStructure i.onSort _ _ (i.partialInputs p)).toLinearMap := rfl

/-- A retained value evaluates by mapping the actual input into the original
submodule and applying the original partial map at the same ambient name. -/
theorem Context.models_partialValue {U V : Context P} (h : U ≤ V) (R : CommAlgCat.{u} k)
    (A : Models V.selected R) (p : U.partials) (x : ((Context.models h R).obj A).obj.dom p) :
    let i := ((Context.between h).substitution.mapScalars (algebraMap k R))
    let e := domainInputs A.obj.toTensorStructure i.onSort _ _ (i.partialInputs p)
    ((Context.models h R).obj A).obj.partialValue p x =
      (eqToIso (congrArg A.obj.carrier (i.partialOutput p).symm)).hom
        (A.obj.partialValue ⟨p.val,h.2.2 p.property⟩ ⟨e x.val,x.property⟩) := rfl

/-- Change of coefficients commutes with restriction of the specified diagrams. -/
theorem Context.coefficientSquare {U V : Context P} (h : U ≤ V) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    Context.models h R ⋙ coefficientChange U.selected f =
      coefficientChange V.selected f ⋙ Context.models h S := coefficient_square _ _

/-- A repeated declaration context induces the identity on programs and diagram names. -/
theorem Context.between_id (U : Context P) : (Context.between (le_refl U)).arrow = 𝟙 U.selected :=
  Quotient.sound ⟨Quotient.exact (TensorTheory.Context.between_id U.total), rfl, rfl⟩

/-- Nested restrictions compose on programs and on both kinds of diagram name. -/
theorem Context.between_comp {U V W : Context P} (h : U ≤ V) (g : V ≤ W) :
    (Context.between h).arrow ≫ (Context.between g).arrow = (Context.between (h.trans g)).arrow :=
  Quotient.sound ⟨Quotient.exact (TensorTheory.Context.between_comp h.1 g.1), rfl, rfl⟩

/-- For the fixed representative, both paths through nested contexts induce the same arrow. -/
theorem Context.representativeSquare (i : Interpretation P Q) {U V : Context P} {X Y : Context Q}
    (h : U ≤ V) (g : X ≤ Y) (small : Supported i U X) (large : Supported i V Y) :
    (Context.between h).arrow ≫ (restrictRepresentative i V Y large).arrow =
      (restrictRepresentative i U X small).arrow ≫ (Context.between g).arrow :=
  Quotient.sound ⟨Quotient.exact
    (TensorTheory.Context.representativeSquare i.program h.1 g.1 small.programs large.programs), rfl, rfl⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified
