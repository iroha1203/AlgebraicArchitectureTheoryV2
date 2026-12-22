import Formal.SHIGURE.Part7.LocalReconstruction.GeometryAdditionalChoices
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLocalActions

/-! # Recovering chosen representatives and their classes (Example 22.2b)

## Implementation notes

Composition on a local representative checks the chosen maps before
passing to their class. Since the auxiliary row format depends on the
principal map, its answers are transported along the two functor laws.
The lemma on dependent pairs accounts for this transport explicitly.
The same proof applies to intersections and to both signed formats.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

namespace ChoiceTables

/-- Decoding a transported row recovers the original dependent pair. -/
private theorem decode_pair {I : Type v} {A : I → Type v} (r : ∀ i, Rows.{v,v} (A i))
    {i j : I} (h : i = j) (x : A j) :
    (⟨i, (r i).assemble
      (Eq.mpr (congrArg (fun k => (r k).Data) h) ((r j).assemble.symm x))⟩ : Σ k, A k) = ⟨j, x⟩ := by
  cases h
  exact congrArg (Sigma.mk _) ((r _).assemble.apply_symm_apply x)

variable {C : Type u} [Category.{v} C] (Q : ChoiceTables C) (P : TablePresentation C)
  (X Y Z : P.Object)

/-- The chosen identity graphs recover the specified identity witnesses. -/
theorem representatives_identity :
    Q.representatives P X X ⟨𝟙 X, (Q.tables P).val.unit X⟩ =
      ⟨𝟙 (P.realize X), Q.native.val.unit (P.realize X)⟩ :=
  decode_pair (fun f => Q.fields f) (P.assembly.map_id X) (Q.native.val.unit (P.realize X))

/-- Assembly respects composition even before quotienting the representatives. -/
theorem representatives_comp (a : (Q.tables P).Representative X Y)
    (b : (Q.tables P).Representative Y Z) :
    Q.representatives P X Z ((Q.tables P).compose a b) =
      Q.native.compose (Q.representatives P X Y a) (Q.representatives P Y Z b) :=
  decode_pair (fun f => Q.fields f) (P.assembly.map_comp a.1 b.1)
    (Q.native.val.comp _ _ ((Q.fields _).assemble a.2) ((Q.fields _).assemble b.2))

/-- The quotient comparison gives the original functor on principal graphs. -/
theorem same_reading :
    Q.native.iso.hom ≫ (Q.iso P).hom ≫ (Q.tables P).iso.inv = P.iso.hom := by
  change Q.native.iso.hom ≫
    (Q.native.iso.inv ≫ P.iso.hom ≫ (Q.tables P).iso.hom) ≫
    (Q.tables P).iso.inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id]

variable (A B : C)

/-- Formula (22.2) for the actual quotient of the local hom-set at the two
read endpoints. This assigns a unique class to every principal comparison. -/
def classEquiv : (A ⟶ B) ≃
    ((⟨P.read A⟩ : (Q.tables P).Object) ⟶ (⟨P.read B⟩ : (Q.tables P).Object)) :=
  (P.homEquiv A B).trans ((Q.tables P).erase (P.read A) (P.read B)).symm

/-- Erasing a local class reads the specified principal map exactly when
it is the unique class associated to that map. -/
theorem class_iff (f : A ⟶ B) (c : (Q.tables P).Arrows (P.read A) (P.read B)) :
    (Q.tables P).erase (P.read A) (P.read B) c = P.homEquiv A B f ↔
      c = Q.classEquiv P A B f :=
  ((Q.tables P).erase (P.read A) (P.read B)).eq_symm_apply.symm

/-- Reading the class of any representative gives the class of its principal graph. -/
theorem read_representative (a : Q.native.Representative A B) :
    (Q.iso P).hom.toFunctor.map (X := ⟨A⟩) (Y := ⟨B⟩) (Quotient.mk (Q.native.same A B) a) =
      Q.classEquiv P A B a.1 :=
  (Q.class_iff P A B a.1 _).1 ((Q.tables P).erase_read (P.homEquiv A B a.1))

/-- Reading, followed by the quotient, neither creates nor loses invertibility. -/
theorem class_isIso_iff (f : A ⟶ B) : IsIso (Q.classEquiv P A B f) ↔ IsIso f := by
  let F := (Cat.equivOfIso P.iso).functor
  let G := (Cat.equivOfIso (Q.tables P).iso).functor
  have h : Q.classEquiv P A B f = (F ⋙ G).map f :=
    (Q.class_iff P A B f _).mp ((Q.tables P).erase_read (P.homEquiv A B f)) |>.symm
  rw [h]
  exact ⟨fun _ => isIso_of_reflects_iso f (F ⋙ G), fun _ => (F ⋙ G).map_isIso f⟩

variable (R : ∀ X Y : C, Rows.{v,v} (X ⟶ Y))

/-- Passing to classes also respects the change of comparison format. -/
theorem translate_erase (c : (Q.tables P).Arrows X Y) :
    (Q.tables (P.usingRows R)).erase ((P.translate R).obj X) ((P.translate R).obj Y)
      ((Q.tables (P.usingRows R)).invHomEquiv (Q.tables P) (P.translateIso R) X Y c) =
      (P.translate R).map ((Q.tables P).erase X Y c) :=
  (Q.tables (P.usingRows R)).erase_read ((P.translate R).map ((Q.tables P).erase X Y c))

end ChoiceTables

/-- With named intersections the two quotients use the same principal graph relation. -/
def LocalRefined.quotientIso (m : Mode) (glue : Bool) (L : Type u) :
    Cat.of (Refined.choices.{u,v} m glue L).native.Object ≅
      Cat.of ((Refined.choices.{u,v} m glue L).tables (Refined.presentation m glue L)).Object :=
  (Refined.choices m glue L).iso (Refined.presentation m glue L)

/-- The signed quotient comparison in both raw modes, with either diagram test. -/
def LocalSigned.quotientIso (m : Mode) (glue diagrams : Bool) (L : Type u) :
    Cat.of (SignedRecord.choices.{u,v} m glue diagrams L).native.Object ≅
      Cat.of ((SignedRecord.choices.{u,v} m glue diagrams L).tables
        (SignedRecord.presentation m glue diagrams L)).Object :=
  (SignedRecord.choices m glue diagrams L).iso (SignedRecord.presentation m glue diagrams L)

/-- Even with independently supplied action blocks, the only choice being forgotten
is the family of identifications of the invariant values. -/
def LocalSigned.actionQuotientIso (glue diagrams : Bool) (L : Type u) :
    Cat.of (SignedRecord.choices.{u,v} .explicit glue diagrams L).native.Object ≅
      Cat.of ((SignedRecord.choices.{u,v} .explicit glue diagrams L).tables
        (SignedRecord.actionPresentation glue diagrams L)).Object :=
  (SignedRecord.choices .explicit glue diagrams L).iso
    (SignedRecord.actionPresentation glue diagrams L)

end SHIGURE.Reconstruction.Geometry
