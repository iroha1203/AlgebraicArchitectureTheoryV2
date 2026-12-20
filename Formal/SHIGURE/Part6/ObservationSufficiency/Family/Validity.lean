import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Moving
import Formal.SHIGURE.Part6.ObservationSufficiency.CommonTransport

/-! # Validity of a parameter before completing a change

Section 20.3. The parameter test takes place on raw marked records. The
further value condition is imposed in the solution family of (20.2).
For instance a candidate can specify a coefficient and leave both the
other parameters and the identification of the endpoint unspecified.

## Implementation notes

The candidate type may depend on the coefficient object and input.
The test may be relational, so parameters need not be unique and different
records over the same parameter need not be isomorphic. We retain the full
subtype of solutions and act on each of them by the actual change functor.
For an isomorphism we only compare parameter tests on the two transports
of raw records. For a general arrow we use just the forward implication.
-/

universe b h v u w m k p r

noncomputable section
namespace SHIGURE.SolutionFamily.Evaluation

open CategoryTheory

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
    (A : Evaluation.{b,h,v,u,w,m,k} R) {C : U → Type p} {C' : U → Type r}

/-- Section 20.3. Every solution whose independent record and endpoint
mark instantiate the proposed parameter is retained. -/
abbrev Completions (test : ∀ i, C i → R.Marked i → Prop) (i : U) (c : C i) :=
  {x : A.family.obj ⟨i⟩ // test i c x.fst}

/-- Validity is existence of one such completion, with no chosen witness. -/
def Valid (test : ∀ i, C i → R.Marked i → Prop) (i : U) (c : C i) : Prop :=
  Nonempty (A.Completions test i c)

/-- The condition can be checked directly on marked changes before
forming the conditional family. -/
theorem valid_iff (test : ∀ i, C i → R.Marked i → Prop) (i : U) (c : C i) :
    A.Valid test i c ↔
      ∃ x : R.Marked i, test i c x ∧ A.read i x.fst x.iso ∈ A.allowed.obj i := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x.fst, h, (A.value_eq x).symm ▸ x.snd.as.property⟩
  · rintro ⟨x, h, e⟩
    exact ⟨A.atInputObj i x.fst x.iso ⟨_, e⟩ rfl, h⟩

variable {test : ∀ i, C i → R.Marked i → Prop} {test' : ∀ i, C' i → R.Marked i → Prop}
    {i j : U} {c : C i} {d : C' j}

/-- Carry the entire record, the identification and the witness in V.
The hypothesis concerns only the part specified by the parameter. -/
def mapCompletion (τ : i ⟶ j)
    (preserves : ∀ x, test i c x → test' j d ((R.carry τ).obj x))
    (x : A.Completions test i c) : A.Completions test' j d :=
  ⟨(A.family.map τ.toLoc).toFunctor.obj x.val, preserves _ x.property⟩

/-- The underlying solution is exactly the Chapter 8 transport. -/
theorem mapCompletion_val (τ : i ⟶ j)
    (preserves : ∀ x, test i c x → test' j d ((R.carry τ).obj x))
    (x : A.Completions test i c) :
    (A.mapCompletion τ preserves x).val = (A.family.map τ.toLoc).toFunctor.obj x.val := rfl

/-- Section 20.3. No invertibility of the coefficient map is needed. -/
theorem valid_map (τ : i ⟶ j)
    (preserves : ∀ x, test i c x → test' j d ((R.carry τ).obj x)) :
    A.Valid test i c → A.Valid test' j d :=
  Nonempty.map (A.mapCompletion τ preserves)

/-- For an isomorphism, apply the forward result in both directions. -/
theorem valid_iso (τ : i ≅ j)
    (forward : ∀ x, test i c x → test' j d ((R.carry τ.hom).obj x))
    (backward : ∀ y, test' j d y → test i c ((R.carry τ.inv).obj y)) :
    A.Valid test i c ↔ A.Valid test' j d :=
  ⟨A.valid_map τ.hom forward, A.valid_map τ.inv backward⟩

variable {B : Type*} {P : B → Type p} {q : U → B} {a a' : B}

/-- Section 20.3. A bijection of observation fibers through realization
isomorphisms restricts the primitive parameter bijection to common candidates.
The two premises test raw records and do not mention solution sets. -/
def compareCommon (tests : ∀ a : B, ∀ i, P a → R.Marked i → Prop)
    (e : {i // q i = a} ≃ {j // q j = a'}) (f : P a ≃ P a')
    (τ : ∀ i, i.val ≅ (e i).val)
    (forward : ∀ i c x, tests a i.val c x →
      tests a' (e i).val (f c) ((R.carry (τ i).hom).obj x))
    (backward : ∀ i c y, tests a' (e i).val (f c) y →
      tests a i.val c ((R.carry (τ i).inv).obj y)) :
    Query.common q (fun b => A.Valid (C := fun _ => P b) (tests b)) a ≃
      Query.common q (fun b => A.Valid (C := fun _ => P b) (tests b)) a' :=
  Query.commonEquiv e f (fun i c => A.valid_iso (τ i) (forward i c) (backward i c))

/-- The underlying comparison of parameters is unchanged. -/
theorem compareCommon_val (tests : ∀ a : B, ∀ i, P a → R.Marked i → Prop)
    (e : {i // q i = a} ≃ {j // q j = a'}) (f : P a ≃ P a')
    (τ : ∀ i, i.val ≅ (e i).val)
    (forward : ∀ i c x, tests a i.val c x →
      tests a' (e i).val (f c) ((R.carry (τ i).hom).obj x))
    (backward : ∀ i c y, tests a' (e i).val (f c) y →
      tests a i.val c ((R.carry (τ i).inv).obj y))
    (c : Query.common q (fun b => A.Valid (C := fun _ => P b) (tests b)) a) :
    (A.compareCommon tests e f τ forward backward c).val = f c.val := rfl

end SHIGURE.SolutionFamily.Evaluation
