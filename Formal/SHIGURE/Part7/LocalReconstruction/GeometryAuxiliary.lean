import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryInvariants

/-! # Forgetting auxiliary presentations on both sides (Example 22.2b)

## Implementation notes

A representative is a principal comparison with extra presentation
data. The setoid compares just the principal components. It is a
congruence for the actual composition of representatives, even if
different auxiliary presentations of one map can never be equal.
The construction is applied to the invariant identifications on named
records and to the corresponding finite inverse graphs on local records.
Lifts place the choices in the same universe as the coefficient comparisons.
The hom-set equivalence of the lifted isomorphism is computed first for
arbitrary principal categories, so the final comparison with representative
descent does not normalize all six layers of a geometry record.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- Auxiliary presentations for an arbitrary family of comparisons. -/
structure ChoiceData (C : Type u) [Category.{v} C] where
  /-- Data forgotten by the quotient. -/
  Extra : ∀ {X Y : C}, (X ⟶ Y) → Type v
  /-- A presentation of each identity. -/
  unit : ∀ X, Extra (𝟙 X)
  /-- The actual chosen presentations can be composed. -/
  comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), Extra f → Extra g → Extra (f ≫ g)

/-- Every principal comparison has an auxiliary presentation. This condition
is tested on candidates already closed under identities and composition. -/
def ChoiceData.Available {C : Type u} [Category.{v} C] (P : ChoiceData C) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), Nonempty (P.Extra f)

/-- Candidates passing the independent availability test. -/
abbrev Choices (C : Type u) [Category.{v} C] := {P : ChoiceData C // P.Available}

namespace Choices

variable {C : Type u} [Category.{v} C] (P : Choices C)

/-- Apply availability at the chosen arrow without selecting a preferred representative. -/
theorem available {X Y : C} (f : X ⟶ Y) : Nonempty (P.val.Extra f) := P.property f

/-- The represented objects carry the original names. -/
structure Object (P : Choices C) where
  /-- Principal object. -/
  obj : C

/-- Both the principal comparison and the actual choice are retained before quotienting. -/
abbrev Representative (X Y : C) := Σ f : X ⟶ Y, P.val.Extra f

/-- The equivalence relation ignores exactly the presentation choice. -/
def same (X Y : C) : Setoid (P.Representative X Y) where
  r f g := f.1 = g.1
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- The actual quotient hom-set. -/
abbrev Arrows (X Y : C) := Quotient (P.same X Y)

variable {X Y Z : C}

/-- Equality after quotienting is precisely equality of the principal components. -/
theorem equal_iff (a b : P.Representative X Y) :
    Quotient.mk (P.same X Y) a = Quotient.mk (P.same X Y) b ↔ a.1 = b.1 :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

/-- Before quotienting, compose the witnesses as well as the principal components. -/
def compose (a : P.Representative X Y) (b : P.Representative Y Z) : P.Representative X Z :=
  ⟨a.1 ≫ b.1, P.val.comp a.1 b.1 a.2 b.2⟩

/-- Auxiliary choices are a congruence for composition. -/
theorem congruence (a a' : P.Representative X Y) (b b' : P.Representative Y Z)
    (h : (P.same X Y).r a a') (k : (P.same Y Z).r b b') :
    (P.same X Z).r (P.compose a b) (P.compose a' b') :=
  congrArg₂ (fun f g => f ≫ g) h k

/-- The induced operation on classes, using the actual composition of representatives. -/
def multiply (a : P.Arrows X Y) (b : P.Arrows Y Z) : P.Arrows X Z :=
  Quotient.map₂ (P.compose (X := X) (Y := Y) (Z := Z))
    (fun {_ _} h {_ _} k => P.congruence _ _ _ _ h k) a b

/-- Forgetting the choice recovers every principal map, including noninvertible ones. -/
def erase (X Y : C) : P.Arrows X Y ≃ (X ⟶ Y) where
  toFun := Quotient.lift (fun a => a.1) (fun _ _ h => h)
  invFun f := Quotient.mk _ ⟨f, Classical.choice (P.available f)⟩
  left_inv a := Quotient.inductionOn a fun _ => Quotient.sound rfl
  right_inv _ := rfl

/-- The identity class is independent of any other representative. -/
def identity (X : C) : P.Arrows X X := Quotient.mk _ ⟨𝟙 X, P.val.unit X⟩

/-- Erasure reads the actual identity from the class. -/
theorem erase_identity (X : C) : P.erase X X (P.identity X) = 𝟙 X := rfl

/-- Composition descends to exactly the given operation on principal maps. -/
theorem erase_multiply (a : P.Arrows X Y) (b : P.Arrows Y Z) :
    P.erase X Z (P.multiply a b) = P.erase X Y a ≫ P.erase Y Z b :=
  Quotient.inductionOn₂ a b fun _ _ => rfl

/-- The category after forgetting auxiliary choices. -/
instance category : Category.{v} P.Object where
  Hom X Y := P.Arrows X.obj Y.obj
  id X := P.identity X.obj
  comp a b := P.multiply a b
  id_comp {X Y} a := by
    apply (P.erase X.obj Y.obj).injective
    rw [erase_multiply, erase_identity, Category.id_comp]
  comp_id {X Y} a := by
    apply (P.erase X.obj Y.obj).injective
    rw [erase_multiply, erase_identity, Category.comp_id]
  assoc {X Y Z W} a b c := by
    apply (P.erase X.obj W.obj).injective
    simp only [erase_multiply, Category.assoc]

/-- The class-to-principal functor. -/
def forget : P.Object ⥤ C where
  obj X := X.obj
  map {X Y} f := P.erase X.obj Y.obj f
  map_id X := P.erase_identity X.obj
  map_comp f g := P.erase_multiply f g

/-- Every principal map has a unique class, regardless of the number of witnesses. -/
def fullyFaithful : P.forget.FullyFaithful where
  preimage {X Y} f := (P.erase X.obj Y.obj).symm f
  map_preimage {X Y} f := (P.erase X.obj Y.obj).apply_symm_apply f
  preimage_map {X Y} f := (P.erase X.obj Y.obj).symm_apply_apply f

/-- The choice-forgetting quotient recovers the principal category strictly. -/
def iso : Cat.of C ≅ Cat.of P.Object :=
  ReadingFunctor.iso P.fullyFaithful Object.mk (fun _ => rfl) (fun _ => rfl)

/-- Reading a principal arrow and then erasing the presentation returns that arrow. -/
theorem erase_read (f : X ⟶ Y) :
    P.erase X Y (P.iso.hom.toFunctor.map f) = f := by
  have h := ReadingFunctor.map P.fullyFaithful Object.mk (fun _ => rfl) f
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

variable {D : Type u} [Category.{v} D] (Q : Choices D)

/-- Transport an isomorphism of the principal categories to the categories of classes. -/
def liftIso (e : Cat.of C ≅ Cat.of D) : Cat.of P.Object ≅ Cat.of Q.Object :=
  P.iso.symm ≪≫ e ≪≫ Q.iso

/-- The hom-set equivalence of the actual inverse functor, indexed by principal
objects. The abstract endpoints avoid normalizing the particular presentations. -/
def invHomEquiv (e : Cat.of C ≅ Cat.of D) (A B : D) :
    Q.Arrows A B ≃ P.Arrows (e.inv.toFunctor.obj A) (e.inv.toFunctor.obj B) :=
  (Cat.equivOfIso (P.liftIso Q e)).fullyFaithfulInverse.homEquiv
    (X := ⟨A⟩) (Y := ⟨B⟩)

/-- The comparison on classes is determined by its erased value. -/
theorem invHomEquiv_apply_eq (e : Cat.of C ≅ Cat.of D) {A B : D} (f : Q.Arrows A B)
    (g : P.Arrows (e.inv.toFunctor.obj A) (e.inv.toFunctor.obj B))
    (h : P.erase _ _ g = e.inv.toFunctor.map (Q.erase A B f)) :
    P.invHomEquiv Q e A B f = g :=
  (P.erase _ _).injective ((P.erase_read _).trans h.symm)

end Choices

namespace Auxiliary

variable {m : Mode} {glue : Bool} {L : Type u}

/-- A representative can specify the invariant value bijections whose existence was tested. -/
abbrev Data {X Y : Record.{u,v} m glue L} (f : X ⟶ Y) :=
  LawMap.Witness f.val.law f.val.base.objects.obj X.data.quantities Y.data.quantities

/-- The independent graph presentation, including every inverse slot. -/
def rows {X Y : Record.{u,v} m glue L} (f : X ⟶ Y) : Rows (Data f) :=
  LawMap.Witness.rows f.val.law f.val.base.objects.obj X.data.quantities Y.data.quantities

/-- On the native side the choices are actual commuting identifications. -/
def native (m : Mode) (glue : Bool) (L : Type u) : Choices (Record.{u,v} m glue L) where
  val :=
    { Extra := fun f => ULift.{v} (Data f)
      unit := fun X => ⟨LawMap.Witness.identity X.data.quantities⟩
      comp := fun _ _ a b => ⟨a.down.comp b.down⟩ }
  property := fun f => (LawMap.Witness.exists_of_preserves f.property.law).map ULift.up

/-- On the table side the witnesses are specified by the inverse graphs.
There is no new existence hypothesis on any local comparison. -/
def tables (m : Mode) (glue : Bool) (L : Type u) : Choices (LocalRecord.{u,v} m glue L) where
  val :=
    { Extra := fun f => ULift.{v} (rows ((LocalRecord.assembly m glue L).map f)).Data
      unit := fun X => by
        rw [CategoryTheory.Functor.map_id]
        exact ⟨(rows _).assemble.symm (LawMap.Witness.identity X.realize.data.quantities)⟩
      comp := fun f g a b => by
        rw [Functor.map_comp]
        exact ⟨(rows _).assemble.symm
          (((rows ((LocalRecord.assembly m glue L).map f)).assemble a.down).comp
            ((rows ((LocalRecord.assembly m glue L).map g)).assemble b.down))⟩ }
  property := fun f => by
    let g := (LocalRecord.assembly m glue L).map f
    exact (LawMap.Witness.exists_of_preserves g.property.law).map
      (fun z => ULift.up ((rows g).assemble.symm z))

variable (X Y : LocalRecord.{u,v} m glue L)

/-- Before quotienting, assemble even the actual chosen invariant identifications. -/
def representatives :
    (tables m glue L).Representative X Y ≃
      (native m glue L).Representative X.realize Y.realize :=
  Equiv.sigmaCongr (LocalRecord.comparisons X Y).assemble (fun f =>
    Equiv.ulift.trans ((rows ((LocalRecord.assembly m glue L).map f)).assemble.trans
      Equiv.ulift.symm))

/-- This concrete representative reading preserves and reflects precisely the
equivalence relation of the two presentations. -/
theorem representatives_same (f g : (tables m glue L).Representative X Y) :
    ((tables m glue L).same X Y).r f g ↔
      ((native m glue L).same X.realize Y.realize).r
        (representatives X Y f) (representatives X Y g) :=
  (Equiv.apply_eq_iff_eq (LocalRecord.comparisons X Y).assemble).symm

/-- The actual map on classes is induced directly by the two inverse graphs. -/
def classes : (tables m glue L).Arrows X Y ≃
    (native m glue L).Arrows X.realize Y.realize :=
  Quotient.congr (representatives X Y) (representatives_same X Y)

/-- Erasing either before or after assembly gives the same principal map. -/
theorem erase_classes (f : (tables m glue L).Arrows X Y) :
    (native m glue L).erase X.realize Y.realize (classes X Y f) =
      (LocalRecord.assembly m glue L).map ((tables m glue L).erase X Y f) :=
  Quotient.inductionOn f fun _ => rfl

/-- Assembly of the identity class does not depend on the chosen unit witness. -/
theorem classes_identity :
    classes X X ((tables m glue L).identity X) =
      (native m glue L).identity X.realize := by
  apply ((native m glue L).erase X.realize X.realize).injective
  rw [erase_classes, Choices.erase_identity, Choices.erase_identity, CategoryTheory.Functor.map_id]
  rfl

/-- Directly reading a composite of classes agrees with composing the recovered classes. -/
theorem classes_multiply (Z : LocalRecord.{u,v} m glue L)
    (f : (tables m glue L).Arrows X Y) (g : (tables m glue L).Arrows Y Z) :
    classes X Z ((tables m glue L).multiply f g) =
      (native m glue L).multiply (classes X Y f) (classes Y Z g) := by
  apply ((native m glue L).erase X.realize Z.realize).injective
  rw [erase_classes, Choices.erase_multiply, Choices.erase_multiply,
    Functor.map_comp, erase_classes, erase_classes]

/-- Reconstruction on the two genuine choice-forgetting quotient categories. -/
def iso (m : Mode) (glue : Bool) (L : Type u) :
    Cat.of (native.{u,v} m glue L).Object ≅ Cat.of (tables.{u,v} m glue L).Object :=
  (native m glue L).liftIso (tables m glue L) (LocalRecord.iso m glue L)

/-- The inverse comparison on arrows is precisely the descent of the actual
assembly of representatives, even when their auxiliary graphs are distinct. -/
theorem invHomEquiv_eq :
    (native m glue L).invHomEquiv (tables m glue L) (LocalRecord.iso m glue L) X Y =
      classes X Y := by
  apply Equiv.ext
  intro f
  exact (native m glue L).invHomEquiv_apply_eq (tables m glue L) (LocalRecord.iso m glue L)
    (A := X) (B := Y) f (classes X Y f) (erase_classes X Y f)

/-- The quotient comparison induces the same reading functor on principal comparisons. -/
theorem same_reading (m : Mode) (glue : Bool) (L : Type u) :
    (native.{u,v} m glue L).iso.hom ≫ (iso m glue L).hom ≫ (tables m glue L).iso.inv =
      (LocalRecord.iso m glue L).hom := by
  simp [iso, Choices.liftIso]

end Auxiliary

end SHIGURE.Reconstruction.Geometry
