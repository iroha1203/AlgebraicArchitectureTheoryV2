import Formal.SHIGURE.Part7.LocalReconstruction.CoverageRelative

/-! # Reconstructing comparisons from the joined reports (§19.6)

## Implementation notes

Unpack the final Hom into the original comparison bit, both
identification equations and equality of the reported value.
The endpoints are actual solutions at the input assembled from
the partial presentations. The test makes sense even when no arrow
connects the two objects. Keep the inverse on local solutions separate
so its two graph pairs can be checked without any choice of a solution.
Use the Hom comparison of an equivalence before specializing its target
to the nested fibers. This keeps both the comparison equations and their
proofs independent of the presentation of the target category.
-/

noncomputable section

universe u v w e i j k l m n r s

namespace SHIGURE.Reconstruction.Coverage.Native

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SemanticChanges Relative Observation

variable {T} {I : Type i} {J : Type j} {t : Tests I J (ChangeGroupoid (Model T))} (q : t.Valid)
  {K : Type k} [Category.{l} K] {K' : Type m} [Category.{n} K']
  (F : ChangeGroupoid (Model T) ⥤ K) (d : K) (M : K ≌ K')

variable (p : EndpointChoice)

variable {R : Frame T.signature} {L : Type w} (P : L → Observation.Presentation R)
  (z : Names R) (h : Full (reports P z)) (g : Structural (reports P z))
  (laws : ∀ n, checks (reports P z) (T.law n))

variable {E : Type e} {A₀ : Type r} {C : Type s}
  {V : Values A₀ C (EndpointFiber (endpoint q F d p) (input P z h g laws)) E} (v : V.Valid)

local notation "A" => input P z h g laws
local notation "D" => endpoint q F d p
local notation "X" => v.Solutions D A
local notation "E₀" => solutions q F d M p P z h g laws v

/-- A candidate arrow in the original change groupoid needs a positive report,
compatibility with the specified fixed part, the input mark and the value. -/
abbrev Reported (x y : X) :=
    {f : x.fst.fst.fst.data ⟶ y.fst.fst.fst.data //
      Seen (t.arrows _ _) f True ∧
      F.map f ≫ y.fst.fst.iso.hom = x.fst.fst.iso.hom ∧
      (p.functor (Model T)).map f ≫ y.fst.iso.hom = x.fst.iso.hom ∧
      y.snd.as = x.snd.as}

/-- A comparison of conditional solutions has no further data beyond the four joined checks. -/
def comparisons (x y : X) : (x ⟶ y) ≃ Reported q F d p P z h g laws v x y where
  toFun f := ⟨f.fst.fst.fst.val,(q.comparison _).mp f.fst.fst.fst.property,
    endpointFiber_hom_condition _ _ f.fst.fst,endpointFiber_hom_condition _ _ f.fst,
    (Discrete.eq_of_hom f.snd).symm⟩
  invFun f := ⟨endpointFiberHom D A
    (endpointFiberHom _ _ ⟨f.val,(q.comparison _).mpr f.property.1⟩ f.property.2.1)
      f.property.2.2.1, Discrete.eqToHom f.property.2.2.2.symm, Subsingleton.elim _ _⟩
  left_inv _ := CategoricalPullback.hom_ext
    (CategoricalPullback.hom_ext
      (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _))
      (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The inverse from joined local solutions keeps both pairs of maps, both
positive tests and the given evaluation. -/
theorem inverse_entries (x : v.Local D A (records q F d M) (model T).reading.core) :
    let y := (E₀).inverse.obj x
    Seen t.objects y.fst.fst.fst.data True ∧
    M.functor.map y.fst.fst.iso.hom = x.fst.fst.iso.hom ∧
    M.functor.map y.fst.fst.iso.inv = x.fst.fst.iso.inv ∧
    (model T).reading.core.functor.map y.fst.iso.hom = x.fst.iso.hom ∧
    (model T).reading.core.functor.map y.fst.iso.inv = x.fst.iso.inv ∧
    V.At y.fst x.snd.as.val ∧ Seen V.membership x.snd.as.val True := by
  intro y
  have e := Marked.assemble_mark (records q F d M) (model T).reading.core D A x.fst
  have k := Marked.assemble_mark
    (q.candidates (changes T)
      (Row.exact_renaming q.criteria (model T).changes ((model T).changes_recovery (exact_model T))))
    M (q.criteria.underlying ⋙ F) d x.fst.fst
  exact ⟨(q.admitted _).mp y.fst.fst.fst.admitted,k.1,k.2,e.1,e.2,
    (v.graph_iff _ _).mpr (Discrete.eq_of_hom y.iso.hom),(v.allowed _).mp x.snd.as.property⟩

/-- At arbitrary local endpoints the same recovered raw comparisons
give all arrows, regardless of whether their Hom is empty. -/
def viaReading {Y : Type*} [Category* Y] (B : X ≌ Y) (x y : Y) :
    (x ⟶ y) ≃ Reported q F d p P z h g laws v (B.inverse.obj x) (B.inverse.obj y) :=
  B.fullyFaithfulInverse.homEquiv.trans
    (comparisons q F d p P z h g laws v (B.inverse.obj x) (B.inverse.obj y))

/-- Read off the underlying comparison before evaluating either mark. -/
theorem comparisons_val {x y : X} (f : x ⟶ y) :
    ((comparisons q F d p P z h g laws v x y).toFun f).val = f.fst.fst.fst.val := rfl

/-- The local Hom comparison evaluates exactly the assembled arrow. -/
theorem viaReading_apply {Y : Type*} [Category* Y] (B : X ≌ Y) {x y : Y} (f : x ⟶ y) :
    (viaReading q F d p P z h g laws v B x y).toFun f =
      (comparisons q F d p P z h g laws v (B.inverse.obj x) (B.inverse.obj y)).toFun
        (B.inverse.map f) := rfl

/-- Apply the Hom description to exactly the equivalence of §19.6. -/
def localComparisons (x y : v.Local D A (records q F d M) (model T).reading.core) :
    (x ⟶ y) ≃ Reported q F d p P z h g laws v ((E₀).inverse.obj x) ((E₀).inverse.obj y) :=
  viaReading q F d p P z h g laws v (E₀) x y

/-- Completion of the input and the existence test for the two solution
categories make no assumption that either category is inhabited. -/
theorem complete_fiber (references : ∀ i, h.world g z ∈ (P i).background) :
    (∃! a : World R, a.slot = z ∧ a ∈ (union P).Comp) ∧
    (∀ a : World R, a.slot = z → a ∈ (union P).Comp → a.model = (A).of.obj) ∧
    (Nonempty X ↔ Nonempty (v.Local D A (records q F d M) (model T).reading.core)) := by
  obtain ⟨_,e,k⟩ := reconstruction P z h g references laws
  exact ⟨e,k,fun a => a.map (E₀).functor.obj, fun a => a.map (E₀).inverse.obj⟩

end SHIGURE.Reconstruction.Coverage.Native
