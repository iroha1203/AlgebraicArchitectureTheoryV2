import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationGroupoid
import Mathlib.Data.Fintype.EquivFin
import Mathlib.CategoryTheory.HomCongr

/-! # Renaming finite carriers and preserving all Hom sets (Theorem 23.2)

The transport is explicit on the primitive tables. It includes the
Boolean relation and domain bits, measured operations and named slots.
The chosen bijections act on actual model isomorphisms and hence on all
total-category arrows by conjugation. Neither recovery of arrows nor
the fixed comparison condition requires an injectivity assumption on
the candidate state maps.

## Implementation notes

Conjugate the maps in the total category by the model isomorphisms constructed from
the carrier bijections of §23.1. Separate choices of labels for each occurrence of a
slot could change an equality constraint, so the same assignment is transported
throughout the record.
-/

universe u v w

namespace SHIGURE.FiniteDetermination.Search

open Observation CategoryTheory

variable {σ : Signature.{u}}

/-- The carrier names are changed by sortwise bijections. All named values
are transported simultaneously, allowing slots with dependent value ranges. -/
structure Alias (F G : Frame σ) where
  /-- No sort names, arities, or interpretation words are changed. -/
  sort : ∀ s, F.carrier s ≃ G.carrier s
  /-- The designated fixed sorts are still the same ones. -/
  fixed : F.fixed = G.fixed
  /-- The accompanying parameter and witness transport. -/
  slots : ((a : F.Slot) → F.Value a) ≃ ((a : G.Slot) → G.Value a)

namespace Alias

variable {F G : Frame σ} (e : Alias F G)

/-- The inverse uses the inverse sort bijections and the inverse transport of named data. -/
def symm : Alias G F :=
  ⟨fun s => (e.sort s).symm, e.fixed.symm, e.slots.symm⟩

/-- Cardinal equality suffices for existence of an alias. The search uses the
specified bijections, not a call to this existence proof. -/
theorem nonempty_of_card_eq [∀ s, Fintype (F.carrier s)] [∀ s, Fintype (G.carrier s)]
    (h : ∀ s, Fintype.card (F.carrier s) = Fintype.card (G.carrier s))
    (fix : F.fixed = G.fixed)
    (slots : ((a : F.Slot) → F.Value a) ≃ ((a : G.Slot) → G.Value a)) :
    Nonempty (Alias F G) :=
  ⟨⟨fun s => Fintype.equivOfCardEq (h s),fix,slots⟩⟩

/-- Enumerate even the choices of carrier bijections, if they are not fixed in advance. -/
def choices (d : F.FiniteData) (c : G.FiniteData)
    (sorts : Enumeration σ.SortType) [DecidableEq σ.SortType] :
    Enumeration (∀ s, F.carrier s ≃ G.carrier s) :=
  letI := d.carrierEq
  letI := c.carrierEq
  sorts.pi fun s => bijections (d.carrier s) (c.carrier s)

/-- Rename every coordinate of an input tuple. -/
def tuple {Γ : List σ.SortType} (x : Assignment F.carrier Γ) : Assignment G.carrier Γ :=
  x.map fun s => e.sort s

/-- Undoing the renaming returns each coordinate. -/
theorem undo {Γ : List σ.SortType} (x : Assignment F.carrier Γ) :
    e.symm.tuple (e.tuple x) = x :=
  Assignment.ext fun i => (e.sort _).symm_apply_apply (x i)

/-- Rename inputs contravariantly and outputs covariantly.
In particular an undefined entry remains undefined. -/
def move (x : World F) : World G where
  total f v := e.sort _ (x.total f (e.symm.tuple v))
  relation r v := x.relation r (e.symm.tuple v)
  partialOp p v := (x.partialOp p (e.symm.tuple v)).map (e.sort _)
  quantity q v := e.sort _ (x.quantity q (e.symm.tuple v))
  slot := e.slots x.slot

/-- Every partial graph entry is carried to the corresponding renamed entry. -/
theorem partial_move (x : World F) (p : σ.Partial) (v) :
    (e.move x).partialOp p (e.tuple v) = (x.partialOp p v).map (e.sort _) := by
  simp only [move, e.undo]

/-- Absence of a partial output is invariant in both directions. -/
theorem absent (x : World F) (p : σ.Partial) (v) :
    (e.move x).partialOp p (e.tuple v) = none ↔ x.partialOp p v = none := by
  rw [e.partial_move]
  cases x.partialOp p v <;> simp

/-- A defined value and its renamed value always occur together. -/
theorem present (x : World F) (p : σ.Partial) (v) (y) :
    (e.move x).partialOp p (e.tuple v) = some (e.sort _ y) ↔ x.partialOp p v = some y := by
  rw [e.partial_move]
  cases x.partialOp p v <;> simp

/-- Transport and inverse transport recover the whole table, including every witness. -/
theorem undo_move (x : World F) : e.symm.move (e.move x) = x := by
  change World.mk (F := F)
    (fun f v => (e.sort _).symm ((e.move x).total f (e.tuple v)))
    (fun r v => (e.move x).relation r (e.tuple v))
    (fun p v => ((e.move x).partialOp p (e.tuple v)).map (e.sort _).symm)
    (fun q v => (e.sort _).symm ((e.move x).quantity q (e.tuple v)))
    (e.slots.symm (e.slots x.slot)) = x
  have hp : (fun p v => ((e.move x).partialOp p (e.tuple v)).map (e.sort _).symm) =
      x.partialOp := by
    funext p v
    rw [e.partial_move]
    cases x.partialOp p v <;> simp
  rw [hp]
  simp only [move, e.undo, Equiv.symm_apply_apply]

/-- Bijection on all independent structure and parameter tables. -/
def worlds : World F ≃ World G :=
  ⟨e.move,e.symm.move,e.undo_move,e.symm.undo_move⟩

/-- Both directions of preservation of relation membership. -/
theorem relation (x : World F) (r : σ.Rel) (v : Assignment F.carrier (σ.relInputs r)) :
    e.tuple v ∈ (e.move x).model.relation r ↔ v ∈ x.model.relation r := by
  change x.relation r (e.symm.tuple (e.tuple v)) = true ↔ x.relation r v = true
  rw [e.undo]

/-- Both directions of preservation of a partial domain. -/
theorem domain (x : World F) (p : σ.Partial) (v : Assignment F.carrier (σ.partialArity p).inputs) :
    e.tuple v ∈ (e.move x).model.partialDomain p ↔ v ∈ x.model.partialDomain p := by
  change ((e.move x).partialOp p (e.tuple v)).isSome = true ↔ (x.partialOp p v).isSome = true
  rw [e.partial_move]
  cases x.partialOp p v <;> rfl

/-- Each renamed world comes with an actual Part 1 structure map. -/
def mapping (x : World F) : StructureMap x.model (e.move x).model where
  onSort s := e.sort s
  total_comm f v := by
    change e.sort _ (x.total f v) = e.sort _ (x.total f (e.symm.tuple (e.tuple v)))
    rw [e.undo]
  relation_mem r v := (e.relation x r v).mpr
  partial_mem p v := (e.domain x p v).mpr
  partial_comm p v := by
    have h : x.model.Graph (.partialOp p) v.val (x.model.partialValue p v) :=
      (x.model.graph_partial_iff _ _ _).mpr ⟨v.property,rfl⟩
    have moved := ((e.move x).graph_partial p (e.tuple v.val) _).mpr
      ((e.present x p v.val _).mpr ((x.graph_partial _ _ _).mp h))
    exact (e.move x).model.graph_rightUnique _ moved
      (((e.move x).model.graph_partial_iff _ _ _).mpr ⟨(e.domain x p v.val).mpr v.property,rfl⟩)
  quantity_comm q v := by
    change e.sort _ (x.quantity q v) = e.sort _ (x.quantity q (e.symm.tuple (e.tuple v)))
    rw [e.undo]

/-- Thus the actual structure at the representative and the renamed structure are isomorphic. -/
noncomputable def iso (x : World F) : x.model ≅ (e.move x).model :=
  (e.mapping x).iso_of_bijective_reflects (fun s => (e.sort s).bijective)
    (fun r v => (e.relation x r v).mp) (fun p v => (e.domain x p v).mp)

/-- All Laws hold after transport exactly when they held before. -/
theorem holds (T : Theory.{u}) {F G : Frame T.signature} (a : Alias F G) (x : World F) :
    T.Holds (a.move x).model ↔ T.Holds x.model :=
  ⟨fun h n => Structure.law_holds_of_iso (a.iso x).symm (h n),
   fun h n => Structure.law_holds_of_iso (a.iso x) (h n)⟩

end Alias

namespace Inventory

variable {T : Theory.{u}} (d d' : Inventory T) (e : Alias d.frame d'.frame)

/-- The finite search on a representative recovers all the renamed models. -/
def renamed : d.Lawful ≃ d'.Lawful :=
  Equiv.subtypeEquiv e.worlds (fun x => (Alias.holds T e x).symm)

/-- Any original solution on a differently named carrier occurs after inverse transport. -/
theorem renamed_complete (y : d'.Lawful) :
    ∃ x ∈ d.models.values, d.renamed d' e x = y :=
  ⟨(d.renamed d' e).symm y, d.models.complete _, (d.renamed d' e).apply_symm_apply y⟩

/-- Transport of the associated actual models. -/
noncomputable def renamedIso (x : d.Lawful) :
    d.native x ≅ d'.native (d.renamed d' e x) where
  hom := ⟨(e.iso x.val).hom⟩
  inv := ⟨(e.iso x.val).inv⟩
  hom_inv_id := ObjectProperty.hom_ext T.modelProperty (e.iso x.val).hom_inv_id
  inv_hom_id := ObjectProperty.hom_ext T.modelProperty (e.iso x.val).inv_hom_id

end Inventory

namespace Total

variable {T : Theory.{u}} {A B : Model T}

/-- A map over the unchanged theory, keeping the strict semantic comparison. -/
noncomputable def vertical (f : A ⟶ B) :
    TotalModel.ofModel T A ⟶ TotalModel.ofModel T B :=
  TotalModel.homMk (𝟙 T) (f ≫ eqToHom
    ((congrArg (fun F : Model T ⥤ Model T => F.obj B) (Theory.modelPullback_id T)).symm))

/-- Its entire action is the original family, with unchanged sort names. -/
theorem vertical_action (f : A ⟶ B) (p : States (TotalModel.ofModel T A)) :
    action (vertical f) p = ⟨p.1,f.hom.onSort _ p.2⟩ := by
  change Sigma.mk p.1 (cast _ ((f ≫ eqToHom _).hom.onSort p.1 p.2)) = _
  rw [Model.comp_apply, Model.eqToHom_apply]
  rfl

/-- The same renaming gives an isomorphism over the identity interpretation. -/
noncomputable def verticalIso (i : A ≅ B) :
    TotalModel.ofModel T A ≅ TotalModel.ofModel T B := by
  refine ofInverse (vertical i.hom) (vertical i.inv) (Iso.refl T) rfl rfl ?_ ?_
  · intro p
    rw [vertical_action, vertical_action]
    have he := congrArg (fun f : A ⟶ A => f.hom.onSort p.1 p.2) i.hom_inv_id
    exact congrArg (Sigma.mk p.1) he
  · intro p
    rw [vertical_action, vertical_action]
    have he := congrArg (fun f : B ⟶ B => f.hom.onSort p.1 p.2) i.inv_hom_id
    exact congrArg (Sigma.mk p.1) he

end Total

namespace Inventory

variable {T U : Theory.{u}} {d d' : Inventory T} {c c' : Inventory U}
variable (e : Alias d.frame d'.frame) (h : Alias c.frame c'.frame)
variable (x : d.Lawful) (y : c.Lawful)

/-- Rename a recorded endpoint as an actual isomorphism over the unchanged theory. -/
noncomputable def renameEndpoint : d.endpoint x ≅ d'.endpoint (d.renamed d' e x) :=
  Total.verticalIso (d.renamedIso d' e x)

/-- On actual states, the action of the isomorphism uses the chosen sort bijection. -/
theorem rename_action (p : d.Tagged) :
    Total.action (renameEndpoint e x).hom p = ⟨p.1,e.sort _ p.2⟩ :=
  Total.vertical_action (d.renamedIso d' e x).hom p

/-- Bijection of complete Hom sets between the fixed endpoints, with inverse transport. -/
noncomputable def renamedHom : (d.endpoint x ⟶ c.endpoint y) ≃
    (d'.endpoint (d.renamed d' e x) ⟶ c'.endpoint (c.renamed c' h y)) :=
  (renameEndpoint e x).homCongr (renameEndpoint h y)

/-- This bijection does not collapse the theory interpretation. -/
theorem renamed_base (f : d.endpoint x ⟶ c.endpoint y) :
    (renamedHom e h x y f).base = f.base := by
  change (𝟙 T) ≫ f.base ≫ (𝟙 U) = f.base
  exact (Category.id_comp _).trans (Category.comp_id f.base)

/-- All actual maps over the specified interpretation are recovered separately. -/
noncomputable def renamedOver (i : Interpretation T U) : d.Over c i x y ≃
    d'.Over c' i (d.renamed d' e x) (c.renamed c' h y) :=
  Equiv.subtypeEquiv (renamedHom e h x y) fun f => by rw [renamed_base]

/-- The actual componentwise bijections are transported in both directions as well. -/
noncomputable def renamedIsos : (d.endpoint x ≅ c.endpoint y) ≃
    (d'.endpoint (d.renamed d' e x) ≅ c'.endpoint (c.renamed c' h y)) :=
  (renameEndpoint e x).isoCongr (renameEndpoint h y)

/-- A state map is renamed by conjugating each component by the chosen bijections. -/
def moveState (i : Interpretation T U) (f : d.State c i) : d'.State c' i :=
  fun s a => h.sort _ (f s ((e.sort s).symm a))

/-- The semantic transport computes exactly this prescribed change to the state table. -/
theorem renamed_state (i : Interpretation T U) (f : d.Maps c i x.val y.val) (p : d'.Tagged) :
    Total.action (renamedHom e h x y (d.totalHomEquiv c i x y f).val) p =
      d'.act c' i (moveState e h i f.val) p := by
  let q : d.Tagged := ⟨p.1, (e.sort p.1).symm p.2⟩
  have hq : Total.action (renameEndpoint e x).hom q = p := by
    rw [rename_action]
    exact congrArg (Sigma.mk p.1) ((e.sort p.1).apply_symm_apply p.2)
  have hinv : Total.action (renameEndpoint e x).inv p = q :=
    (congrArg (Total.action (renameEndpoint e x).inv) hq.symm).trans
      ((Total.equivalence (renameEndpoint e x)).left_inv q)
  rw [renamedHom, Iso.homCongr_apply, Total.action_comp, Total.action_comp,
    Function.comp_apply, hinv, Function.comp_apply, rename_action]
  rfl

end Inventory

namespace Alias

variable {C : Type w} [Category.{v} C] {A A' B B' D D' E E' : C}

/-- Preservation in both directions of a comparison square, transporting its four
vertices independently. This includes generator squares in a diagram. -/
theorem square_iff (a : A ≅ A') (b : B ≅ B') (d : D ≅ D') (e : E ≅ E')
    (p : A ⟶ B) (q : B ⟶ E) (r : A ⟶ D) (s : D ⟶ E) :
    a.homCongr b p ≫ b.homCongr e q = a.homCongr d r ≫ d.homCongr e s ↔ p ≫ q = r ≫ s := by
  rw [← Iso.homCongr_comp, ← Iso.homCongr_comp]
  exact (a.homCongr e).injective.eq_iff

/-- The recorded fixed comparison is renamed along with both candidates. -/
theorem fixed_iff (a : A ≅ A') (b : B ≅ B') (d : D ≅ D')
    (p : A ⟶ B) (q : B ⟶ D) (r : A ⟶ D) :
    a.homCongr b p ≫ b.homCongr d q = a.homCongr d r ↔ p ≫ q = r := by
  rw [← Iso.homCongr_comp]
  exact (a.homCongr d).injective.eq_iff

/-- Move any additional finite witness or parameter test along the chosen renaming. -/
def moveScan {A : Type u} {B : Type w} {P : A → Prop} (a : A ≃ B) (p : Scan P) :
    Scan (fun x : B => P (a.symm x)) := p.onInput a.symm

/-- Its full set of solutions, including the chosen witnesses, is transported bijectively. -/
def moveAccepted {A : Type u} {B : Type w} (a : A ≃ B) (P : A → Prop) :
    {x // P x} ≃ {y // P (a.symm y)} :=
  Equiv.subtypeEquiv a fun x => by rw [Equiv.symm_apply_apply]

end Alias

end SHIGURE.FiniteDetermination.Search
