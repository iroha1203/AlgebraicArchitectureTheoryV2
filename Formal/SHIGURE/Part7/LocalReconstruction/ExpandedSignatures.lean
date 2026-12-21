import Formal.SHIGURE.Part7.LocalReconstruction.FixedReconstruction
import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Observations and named choices in Construction 22.1

## Implementation notes

Use a typed inclusion into an arbitrary larger vocabulary, so the
additional observations, constants and quantities are exactly those of
the problem. A second inclusion selects the data that must be fixed.
The original Laws and additional Laws have separate indices. Forgetting
to the original theory thus retains the actual reduct. Reconstructing
only that reduct would lose the names of the chosen witnesses.
-/

universe u

namespace SHIGURE.Reconstruction

open CategoryTheory

/-- An enlargement of the vocabulary together with any extra written Laws. -/
structure Expansion (T : Theory.{u}) where
  /-- The extended signature, containing the observation operations and named constants. -/
  signature : Signature.{u}
  /-- The old names, with their original arities. -/
  old : Subsignature T.signature signature
  /-- Names only for the additional Laws. -/
  Added : Type u
  /-- These may refer to both old and new symbols. -/
  law : Added → Law signature

namespace Expansion

variable {T : Theory.{u}} (E : Expansion T)

/-- No marked constant is selected by evaluation of an existential formula. -/
def theory : Theory.{u} :=
  ⟨E.signature, T.LawName ⊕ E.Added, Sum.elim (fun n => E.old.val.law (T.law n)) E.law⟩

/-- An expanded model yields an actual model of the original theory. -/
noncomputable def underlying (A : Model E.theory) : Model T :=
  ⟨((E.old.val.toInterpretation (T := E.theory)).pullback.obj A).obj, fun i => by
    rw [SignatureNames.toInterpretation_pullback_obj_restrict]
    exact (E.old.val.restrict_law_iff _ _).mpr (A.property (.inl i))⟩

/-- Forget the added vocabulary, retaining every old comparison component. -/
noncomputable def forget : Model E.theory ⥤ Model T where
  obj := E.underlying
  map f := ObjectProperty.homMk ((E.old.val.toInterpretation (T := E.theory)).pullback.map f).hom
  map_id _ := Model.hom_ext fun _ _ => rfl
  map_comp _ _ := Model.hom_ext fun _ _ => rfl

/-- The forgetful functor on objects is exactly restriction to the old typed names. -/
theorem forget_obj (A : Model E.theory) :
    (E.forget.obj A).obj = E.old.val.restrict A.obj :=
  SignatureNames.toInterpretation_pullback_obj_restrict (K := T.signature) (T := E.theory) E.old.val A

/-- Restriction forgets only the comparison entries at the extra sorts. -/
theorem forget_map {A B : Model E.theory} (f : A ⟶ B) :
    (LocalModel.readHom (E.forget.map f)).table =
      (LocalModel.readHom f).table.restrict E.old.val :=
  (MapTable.restrict_read _ _).symm

/-- The same original slots are obtained by restriction after local reconstruction. -/
theorem forget_reduct (a : LocalModel E.theory) :
    a.reduct E.old.val = Raw.read (E.forget.obj a.assemble).obj := by
  rw [E.forget_obj, LocalModel.reduct_eq_iff]

variable {σ : Signature.{u}} (n : Subsignature σ E.signature) (M : Structure σ)

/-- Theorem 22.2 for a vocabulary enlarged by exactly the designated symbols, with fixed values. -/
noncomputable def modelIso :
    Cat.of (FixedModel E.theory n M) ≅ Cat.of (Fixed E.theory n M) :=
  Fixed.modelIso _ _ _

/-- Forgetting the additional symbols commutes with reading and assembly, including on arrows. -/
theorem forget_assembly :
    Fixed.reading E.theory n M ⋙ Fixed.assembly E.theory n M ⋙ FixedModel.forget ⋙ E.forget =
      FixedModel.forget ⋙ E.forget := by
  rw [← CategoryTheory.Functor.assoc, Fixed.reading_assembly, CategoryTheory.Functor.id_comp]

end Expansion

namespace Fixed

variable {T : Theory.{u}} {σ : Signature.{u}} {n : Subsignature σ T.signature}
  {M : Structure σ} {a b : Fixed T n M}

/-- The value of every retained quantity is preserved on its whole input space. -/
theorem quantity (f : a ⟶ b) (q : T.signature.Quantity)
    (x : Assignment a.ambient.carrier (T.signature.quantityArity q).inputs) :
    f.arrow.table.apply _ (a.ambient.tables.value (.quantity q x)) =
      b.ambient.tables.value (.quantity q (x.map f.arrow.table.apply)) :=
  (f.arrow.operation (.quantity q) x _ rfl).symm

/-- The two sides of a nullary preservation equation have the same empty input. -/
private theorem empty_eq {Γ : List T.signature.SortType} (h : Γ = [])
    {X : T.signature.SortType → Type u} (x y : Assignment X Γ) : x = y := by
  subst Γ
  rw [Assignment.eq_empty x, Assignment.eq_empty y]

/-- A state, parameter or chosen witness declared as a nullary quantity is carried to its namesake. -/
theorem named_choice (f : a ⟶ b) (q : T.signature.Quantity)
    (nullary : (T.signature.quantityArity q).inputs = [])
    (x : Assignment a.ambient.carrier (T.signature.quantityArity q).inputs)
    (y : Assignment b.ambient.carrier (T.signature.quantityArity q).inputs) :
    f.arrow.table.apply _ (a.ambient.tables.value (.quantity q x)) =
      b.ambient.tables.value (.quantity q y) := by
  rw [quantity f q x, empty_eq nullary (x.map f.arrow.table.apply) y]

/-- A chosen witness declared by a nullary total symbol is retained independently of
the spelling of the empty tuple on the target carrier. -/
theorem named_total (f : a ⟶ b) (i : T.signature.Total)
    (hi : (T.signature.totalArity i).inputs = [])
    (x : Assignment a.ambient.carrier (T.signature.totalArity i).inputs)
    (y : Assignment b.ambient.carrier (T.signature.totalArity i).inputs) :
    f.arrow.table.apply _ (a.ambient.tables.value (.constant i hi x)) =
      b.ambient.tables.value (.constant i hi y) := by
  rw [f.arrow.constant i hi x, empty_eq hi (x.map f.arrow.table.apply) y]

/-- Observations with fixed output are identical after transporting to the common value sort. -/
theorem observation (f : a ⟶ b) (o : T.signature.Total) (s : σ.SortType)
    (out : (T.signature.totalArity o).output = n.val.onSort s)
    (x : Assignment a.ambient.carrier (T.signature.totalArity o).inputs) :
    cast ((congrArg a.ambient.carrier out).trans (a.carrier_eq s))
      (a.ambient.assemble.obj.total o x) =
    cast ((congrArg b.ambient.carrier out).trans (b.carrier_eq s))
      (b.ambient.assemble.obj.total o (x.map f.arrow.table.apply)) := by
  have comm := (LocalModel.assembleHom f.arrow).hom.total_comm o x
  change f.arrow.table.apply _ (a.ambient.assemble.obj.total o x) =
    b.ambient.assemble.obj.total o (x.map f.arrow.table.apply) at comm
  rw [← comm]
  exact preserved out _
where
  preserved {t : T.signature.SortType} (e : t = n.val.onSort s) (z : a.ambient.carrier t) :
      cast ((congrArg a.ambient.carrier e).trans (a.carrier_eq s)) z =
      cast ((congrArg b.ambient.carrier e).trans (b.carrier_eq s)) (f.arrow.table.apply t z) := by
    subst t
    rw [f.fixes s, cast_cast]

end Fixed
end SHIGURE.Reconstruction
