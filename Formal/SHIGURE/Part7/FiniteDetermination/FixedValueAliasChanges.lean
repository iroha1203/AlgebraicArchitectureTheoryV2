import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueAliases
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueAdmission
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasChanges

/-! # Fixed values on renamed conditional changes (Theorem 23.2)

## Implementation notes

For Construction 8.8 the candidate change and the fixed endpoint may have
different systems of codes. Read the forward action of the change itself,
then the two actions of the fixed identification in their respective codes.
For a square use the two isomorphisms in the actual change groupoid.
Pull back the independent tests on choices by their own equivalences.
Testing only the original admissibility procedure would leave the renamed
actions on the prescribed sorts unspecified.
-/

universe u v w r s b c t z n

namespace SHIGURE.FiniteDetermination.Search.Alias.Carriers

open CategoryTheory Observation Labeling Steps

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {S : Steps L P} {side : Side} {a : L.Node}
variable (e d : Carriers L) (m : ValueNames.{u,v,w,n} L)

/-- The renamed native step of §23.1 is tested on its actual arrow. -/
theorem step_test (x : S.Solution) :
    (e.valueNames m).test x.source.index x.target.index
      (Total.action (e.stepEquiv S x).2.2.2.val) =
    m.test x.source.index x.target.index x.act :=
  e.test_hom_congr m x.hom

/-- Evaluate the fixed-value test on an arbitrary native change with
its own identification, on the new carriers of Theorem 23.2. -/
noncomputable def changeTest (p : e.Change d S side a) : Bool :=
  let b := ((e.steps S).atSide side).obj ((e.steps S).nativeEquiv.symm p.1)
  (e.valueNames m).test (S.src.obj p.1.1) (S.tgt.obj p.1.1) (Total.action p.1.2.2.2.val) &&
    (e.testTo d m b.index a.index (Total.action p.2.2.val.hom) &&
      d.testTo e m a.index b.index (Total.action p.2.2.val.inv))

/-- Conjugation along the two independently chosen aliases preserves
both tests of the endpoint isomorphism, including the inverse map. -/
theorem identification_check (x : Conditional (S.atSide side) a) :
    let p := e.changeEquiv d S side a x
    let b := ((e.steps S).atSide side).obj ((e.steps S).nativeEquiv.symm p.1)
    (e.testTo d m b.index a.index (Total.action p.2.2.val.hom) &&
      d.testTo e m a.index b.index (Total.action p.2.2.val.inv)) = m.check x.ident := by
  cases side <;> exact e.check_iso_congr d m x.ident

/-- The object check in the two-fiber has its original Boolean result. -/
theorem change_test_eq (x : Conditional (S.atSide side) a) :
    e.changeTest d m (e.changeEquiv d S side a x) =
      (m.test x.step.source.index x.step.target.index x.step.act && m.check x.ident) :=
  congrArg₂ Bool.and (e.step_test m x.step) (e.identification_check d m x)

/-- The inverse image of an arbitrary native record satisfies precisely
the two Chapter 7 conditions tested in the new coordinates. -/
theorem change_test_iff (p : e.Change d S side a) :
    let x := (e.changeEquiv d S side a).symm p
    e.changeTest d m p = true ↔
      m.Keeps x.step.source.index x.step.target.index x.step.act ∧ m.Preserves x.ident := by
  obtain ⟨x,rfl⟩ := (e.changeEquiv d S side a).surjective p
  dsimp only
  rw [Equiv.symm_apply_apply, change_test_eq, Bool.and_eq_true, m.test_iff, m.check_iff]

variable {x y : Conditional (S.atSide side) a}

/-- The fixed-value check on all four actions of an actual square in
Construction 8.8. The comparison is already over its allowed theory tuple. -/
noncomputable def changeCheck (p : e.ChangeSquare d x y) : Bool :=
  e.checkIso e m x.step.source y.step.source (Arrow.leftFunc.mapIso p.2.val.fst.iso) &&
    e.checkIso e m x.step.target y.step.target (Arrow.rightFunc.mapIso p.2.val.fst.iso)

/-- Reading the two actions and their inverses after transport gives
exactly the raw tests of Definition 8.1 at both ends of a change. -/
theorem change_check_eq (f : x ⟶ y) :
    e.changeCheck d m (e.changeSquares d x y f) =
      (m.check f.val.val.2.1 && m.check f.val.val.2.2) := by
  have l : Arrow.leftFunc.mapIso (e.changeSquares d x y f).2.val.fst.iso =
      (e.iso x.step.source).isoCongr (e.iso y.step.source) (Node.realize f.val.val.2.1) := by
    apply Iso.ext
    rfl
  have r : Arrow.rightFunc.mapIso (e.changeSquares d x y f).2.val.fst.iso =
      (e.iso x.step.target).isoCongr (e.iso y.step.target) (Node.realize f.val.val.2.2) := by
    apply Iso.ext
    rfl
  rw [changeCheck, l, r, check_iso_congr, check_iso_congr]

/-- Every renamed square, including one given independently on the native
endpoints, is checked on both of its complete comparison isomorphisms. -/
theorem change_check_iff (p : e.ChangeSquare d x y) :
    let f := (e.changeSquares d x y).symm p
    e.changeCheck d m p = true ↔
      m.Preserves f.val.val.2.1 ∧ m.Preserves f.val.val.2.2 := by
  obtain ⟨f,rfl⟩ := (e.changeSquares d x y).surjective p
  dsimp only
  rw [Equiv.symm_apply_apply, change_check_eq, Bool.and_eq_true, m.check_iff, m.check_iff]

section Records

variable {Q : Type b} {Q' : Type c} {W : Q → Type t} {W' : Q' → Type z}
variable {H : S.Admission (Choice W)} (h : (m.restrict H).Laws)
variable (t : Procedure (Conditional (S.atSide side) a × Choice W))
variable (q : Q ≃ Q') (n : ∀ a, W a ≃ W' (q a))

/-- In the object equivalence of Theorem 23.2 only the independent admissibility
and evaluation tests need the old coordinates. The fixed data are checked
directly on the renamed native change and its chosen endpoint isomorphism. -/
theorem change_record_iff (p : e.Change d S side a × Choice W') :
    let x := (e.changeEquiv d S side a).symm p.1
    let b := (choicesEquiv (W := W) q).symm p.2
    (h.restrictions _ _ (m.condition side a t)).objects.valid (x,b) ↔
      H.extra.condition (x.step.raw,b) ∧ t.condition (x,b) ∧ e.changeTest d m p.1 = true := by
  have k := e.change_test_iff d m p.1
  dsimp only at k ⊢
  rw [k]
  exact ⟨fun h => ⟨h.1.2,h.2.2,h.1.1,h.2.1⟩,
    fun h => ⟨⟨h.2.2.1,h.1⟩,h.2.2.2,h.2.1⟩⟩

variable (i j : m.Output h side a t)

/-- The pullback of the comparison procedure on every renamed Hom tests the
original parameters and witnesses together with the four new state actions. -/
theorem change_comparison_iff (p : e.ChangeSquare d i.data.1 j.data.1 ×
    (choicesEquiv (W' := W') q i.data.2 ⟶ choicesEquiv q j.data.2)) :
    let f := (e.changeSquares d i.data.1 j.data.1).symm p.1
    let g := (witnessEquiv q n i.data.2 j.data.2).symm p.2
    ((h.restrictions _ _ (m.condition side a t)).compare i.data j.data).valid (f,g) ↔
      (H.compare (i.data.1.step.raw,i.data.2) (j.data.1.step.raw,j.data.2)).valid
        (Move.read f.val g) ∧ e.changeCheck d m p.1 = true := by
  have k := e.change_check_iff d m p.1
  dsimp only at k ⊢
  rw [k]
  exact ⟨fun h => ⟨⟨h.1.2.2,h.2⟩,h.1.1,h.1.2.1⟩,
    fun h => ⟨⟨h.2.1,h.2.2,h.1.1⟩,h.1.2⟩⟩

variable (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L)
variable (witnesses : Batch (Choice W))

/-- Theorem 23.2 for an arbitrary renamed object. The finite traversal contains
its representative precisely under the original rules and the actual
fixed-value tests on the two renamed inventories. -/
theorem change_in_run_iff (p : e.Change d S side a × Choice W') :
    let x := (e.changeEquiv d S side a).symm p.1
    let b := (choicesEquiv (W := W) q).symm p.2
    (∃ u ∈ (m.run h side a t J C eq witnesses).output.objects.values,
      (e.changeRecords d (h.restrictions _ _ (m.condition side a t)) q W' u).val = p) ↔
      H.extra.condition (x.step.raw,b) ∧ t.condition (x,b) ∧ e.changeTest d m p.1 = true := by
  refine Iff.trans ?_ (e.change_record_iff d m h t q p)
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e.changeRecords d (h.restrictions _ _ (m.condition side a t)) q W' u).property
  · intro hp
    obtain ⟨u,hu,k⟩ := e.change_represented d (h.restrictions _ _ (m.condition side a t))
      q J C eq witnesses (W' := W') ⟨p,hp⟩
    exact ⟨u,hu,congrArg Subtype.val k⟩

/-- Theorem 23.2 for the full Hom of any two representatives. The comparison
and its specified witness bijection occur together exactly when all the
primitive tests and the two renamed endpoint comparisons pass. -/
theorem change_arrow_in_run_iff (p : e.ChangeSquare d i.data.1 j.data.1 ×
    (choicesEquiv (W' := W') q i.data.2 ⟶ choicesEquiv q j.data.2)) :
    let f := (e.changeSquares d i.data.1 j.data.1).symm p.1
    let g := (witnessEquiv q n i.data.2 j.data.2).symm p.2
    (∃ u ∈ ((m.run h side a t J C eq witnesses).output.arrows i j).values,
      (e.changeHom d (h.restrictions _ _ (m.condition side a t)) q n i j u).val = p) ↔
      (H.compare (i.data.1.step.raw,i.data.2) (j.data.1.step.raw,j.data.2)).valid
        (Move.read f.val g) ∧ e.changeCheck d m p.1 = true := by
  refine Iff.trans ?_ (e.change_comparison_iff d m h t q n i j p)
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (e.changeHom d (h.restrictions _ _ (m.condition side a t)) q n i j u).property
  · intro hp
    obtain ⟨u,hu,k⟩ := e.change_arrow d (h.restrictions _ _ (m.condition side a t))
      q n i j J C eq witnesses ⟨p,hp⟩
    exact ⟨u,hu,congrArg Subtype.val k⟩

end Records

end SHIGURE.FiniteDetermination.Search.Alias.Carriers
