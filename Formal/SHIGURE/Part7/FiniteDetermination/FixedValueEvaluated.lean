import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueAdmission

/-! # Recovering the conditional fiber with fixed values (Theorem 23.2)

## Implementation notes

Construction 8.8 evaluates an admissible change with its chosen identification.
The input functor lives on the actual first pullback restricted to the prescribed
theory interpretations and fixed values. The membership test is required to agree
with this functor only there. Extending the functor to all identifications would
introduce a value outside its original domain. Instead we lift the existing
realization of fixed squares directly into this full subgroupoid and then into
the second pullback, keeping the original value set even for a constant functor.
-/

universe u v w r s b c n e

namespace SHIGURE.FiniteDetermination.Search.ValueNames

open CategoryTheory CategoryTheory.Limits Observation Labeling ConstrainedChanges Steps

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {S : Steps L P}
variable {B : Type b} [Groupoid.{c} B] {H : S.Admission B}
variable (d : ValueNames.{u,v,w,n} L) (h : (d.restrict H).Laws) (side : Side) (a : L.Node)
variable (t : Procedure (Conditional (S.atSide side) a × B))
variable {E : Type e} (F : (d.endpoint h side a).FullSubcategory ⥤ Discrete E) (V : Set E)
variable (ok : ∀ (x : Conditional (S.atSide side) a × B)
    (hx : (d.restrict H).extra.condition (x.1.step.raw,x.2)) (hi : d.Preserves x.1.ident),
    t.condition x ↔ (F.obj (d.marked h side a x hx hi)).as ∈ V)

/-- Realize the checked table and the witness of its given value in (8.1).
The sole correctness requirement on evaluation concerns admissible changes
with an already verified identification. -/
noncomputable def realization (ok : ∀ (x : Conditional (S.atSide side) a × B)
    (hx : (d.restrict H).extra.condition (x.1.step.raw,x.2)) (hi : d.Preserves x.1.ident),
    t.condition x ↔ (F.obj (d.marked h side a x hx hi)).as ∈ V) :
    d.Output h side a t ⥤ EvaluatedFiber (P := (d.endpoint h side a).FullSubcategory) F V :=
  let M : d.Output h side a t ⥤ (d.endpoint h side a).FullSubcategory :=
    (d.endpoint h side a).lift (h.fixed _ _ (d.condition side a t))
      (fun x => (d.endpoint_obj_iff h side a (h.mark _ _ _ x)).mpr x.valid.2.1)
  let k : ∀ x, Good (X := (d.endpoint h side a).FullSubcategory) F V (M.obj x) :=
    fun x => (ok x.data x.valid.1 x.valid.2.1).mp x.valid.2.2
  (Good (X := (d.endpoint h side a).FullSubcategory) F V).lift M k ⋙
    includeGoodEvaluation (X := (d.endpoint h side a).FullSubcategory) F V

/-- The original marked object and its value survive recovery literally,
including the actual isomorphism used to evaluate the record. -/
theorem realization_obj (x : d.Output h side a t) :
    let y := (d.realization h side a t F V ok).obj x
    y.fst = d.marked h side a x.data x.valid.1 x.valid.2.1 ∧
      y.snd.as.val = (F.obj (d.marked h side a x.data x.valid.1 x.valid.2.1)).as :=
  ⟨rfl,rfl⟩

/-- The realized comparison in the first pullback retains the two raw
bijections, the type comparison and the complete witness correspondence. -/
theorem realization_map {x y : d.Output h side a t} (f : x ⟶ y) :
    ((d.realization h side a t F V ok).map f).fst.hom.fst.hom.val =
      Move.read f.val.1.val f.val.2 := rfl

/-- The endpoints of this square are the actual source or target projection
of the change, with the entire Chapter 7 square computed by the search. -/
theorem native_square {x y : d.Output h side a t} (f : x ⟶ y) :
    h.native.map ((d.realization h side a t F V ok).map f).fst.hom.fst =
      S.native.map f.val.1.val :=
  h.fixed_map_native _ _ (d.condition side a t) x y f

/-- A value in a subset of a discrete groupoid is uniquely determined by the
original object. This gives literal equality in the second pullback. -/
private theorem evaluated_ext {X : Type*} [Groupoid X] {G : X ⥤ Discrete E}
    {U : Set E} {x y : EvaluatedFiber G U} (h : x.fst = y.fst) : x = y := by
  have t : x.snd.as = y.snd.as := Subtype.ext ((Discrete.eq_of_hom x.iso.hom).symm.trans
    ((congrArg (fun z => (G.obj z).as) h).trans (Discrete.eq_of_hom y.iso.hom)))
  rcases x with ⟨x,⟨a⟩,i⟩
  rcases y with ⟨y,⟨b⟩,j⟩
  change x = y at h
  change a = b at t
  subst y b
  have e : i = j := Iso.ext (Subsingleton.elim _ _)
  subst j
  rfl

/-- Reconstruct the fixed isomorphism from its interpretation and state
tables. Evaluating this very presentation recovers the original value witness. -/
theorem realization_surjective :
    Function.Surjective (d.realization h side a t F V ok).obj := by
  intro z
  obtain ⟨q,hq,eq⟩ := (d.endpoint_iff h side a _).mp z.fst.property
  let p : Conditional (S.atSide side) a × B := (⟨h.step q.step,q.ident⟩,q.step.obj.data.2)
  have hp : (d.restrict H).extra.condition (p.1.step.raw,p.2) := q.step.property.2
  have mark : d.marked h side a p hp hq = z.fst := ObjectProperty.FullSubcategory.ext eq
  have ht : t.condition p := by
    rw [ok p hp hq, mark, Discrete.eq_of_hom z.iso.hom]
    exact z.snd.as.property
  exact ⟨⟨p,hp,hq,ht⟩, evaluated_ext mark⟩

/-- All comparisons in the evaluated pullback are recovered by the primitive
squares and witness correspondences, including automorphisms of the choices. -/
noncomputable def allHom (x y : d.Output h side a t) :
    (x ⟶ y) ≃ ((d.realization h side a t F V ok).obj x ⟶
      (d.realization h side a t F V ok).obj y) :=
  let R := d.realization h side a t F V ok
  let m := (d.endpoint h side a).fullyFaithfulι.homEquiv
    (X := (R.obj x).fst) (Y := (R.obj y).fst)
  (h.fixedHom _ _ (d.condition side a t) x y).trans (m.symm.trans
    (evaluatedHomEquiv (X := (d.endpoint h side a).FullSubcategory) F V (R.obj x) (R.obj y)))

/-- The Hom bijection is the map of the realization functor, so it preserves
identities, inverses and composites of the entire recovered groupoid. -/
theorem all_hom_apply {x y : d.Output h side a t} (f : x ⟶ y) :
    d.allHom h side a t F V ok x y f = (d.realization h side a t F V ok).map f := rfl

/-- Fullness uses all comparisons of the original endpoint problem. Essential
surjectivity follows from literal reconstruction even with redundant type names. -/
theorem realization_is_equivalence : (d.realization h side a t F V ok).IsEquivalence where
  faithful := ⟨fun {x y} {_ _} e => (d.allHom h side a t F V ok x y).injective e⟩
  full := ⟨fun {x y} f =>
    ⟨(d.allHom h side a t F V ok x y).symm f,(d.allHom h side a t F V ok x y).apply_symm_apply f⟩⟩
  essSurj := ⟨fun z => by
    obtain ⟨x,hx⟩ := d.realization_surjective h side a t F V ok z
    exact ⟨x,⟨eqToIso hx⟩⟩⟩

/-- Theorem 23.2 for a source or target problem with the original fixed
values, identification-dependent evaluation and allowed subset. -/
noncomputable def equivalence (ok : ∀ (x : Conditional (S.atSide side) a × B)
    (hx : (d.restrict H).extra.condition (x.1.step.raw,x.2)) (hi : d.Preserves x.1.ident),
    t.condition x ↔ (F.obj (d.marked h side a x hx hi)).as ∈ V) :
    d.Output h side a t ≌ EvaluatedFiber (P := (d.endpoint h side a).FullSubcategory) F V :=
  letI := d.realization_is_equivalence h side a t F V ok
  (d.realization h side a t F V ok).asEquivalence

variable (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L) (witnesses : Batch B)

/-- Every evaluated solution, including the exact original isomorphism and
value witness, occurs in the finite output of the specified endpoint search. -/
theorem run_object (z : EvaluatedFiber (P := (d.endpoint h side a).FullSubcategory) F V) :
    ∃ x ∈ (d.run h side a t J C eq witnesses).output.objects.values,
      (d.realization h side a t F V ok).obj x = z := by
  obtain ⟨x,hx⟩ := d.realization_surjective h side a t F V ok z
  exact ⟨x,(d.run h side a t J C eq witnesses).output.objects.complete x,hx⟩

/-- The finite list at the specified ordered pair recovers every arrow of
the evaluated groupoid, with its original comparison and choice data. -/
theorem run_hom (x y : d.Output h side a t)
    (f : (d.realization h side a t F V ok).obj x ⟶ (d.realization h side a t F V ok).obj y) :
    ∃ g ∈ ((d.run h side a t J C eq witnesses).output.arrows x y).values,
      (d.realization h side a t F V ok).map g = f :=
  ⟨(d.allHom h side a t F V ok x y).symm f,
    ((d.run h side a t J C eq witnesses).output.arrows x y).complete _,
    (d.allHom h side a t F V ok x y).apply_symm_apply f⟩

/-- The finite composition table contains a row realizing any two
composable comparisons of the recovered solutions and their composite. -/
theorem run_composite (x y z : d.Output h side a t)
    (f : (d.realization h side a t F V ok).obj x ⟶ (d.realization h side a t F V ok).obj y)
    (g : (d.realization h side a t F V ok).obj y ⟶ (d.realization h side a t F V ok).obj z) :
    let R := d.realization h side a t F V ok
    ∃ p : x ⟶ y, ∃ q : y ⟶ z,
      ⟨x,y,z,p,q,p ≫ q⟩ ∈ (d.run h side a t J C eq witnesses).output.compositions ∧
      R.map p = f ∧ R.map q = g ∧ R.map (p ≫ q) = f ≫ g := by
  obtain ⟨p,_,hp⟩ := d.run_hom h side a t F V ok J C eq witnesses x y f
  obtain ⟨q,_,hq⟩ := d.run_hom h side a t F V ok J C eq witnesses y z g
  exact ⟨p,q,(d.run h side a t J C eq witnesses).output.complete p q,hp,hq,
    ((d.realization h side a t F V ok).map_comp p q).trans
      (congrArg₂ (fun m n => m ≫ n) hp hq)⟩

include ok in
/-- The positive decision of Theorem 23.2 concerns exactly the given
evaluated problem in the fixed-value endpoint groupoid. -/
theorem run_positive :
    (d.run h side a t J C eq witnesses).solve.positive = true ↔
      Nonempty (EvaluatedFiber (P := (d.endpoint h side a).FullSubcategory) F V) := by
  let e := d.equivalence h side a t F V ok
  rw [Run.solve_iff]
  exact ⟨Nonempty.map e.functor.obj,Nonempty.map e.inverse.obj⟩

include ok in
/-- The complete replay, including all early failures and the final
identification and value test, certifies absence in the original groupoid. -/
theorem run_replay (log : List Block × Block) :
    let r := d.run h side a t J C eq witnesses
    r.replay log = true ↔ log = r.certificate ∧
      IsEmpty (EvaluatedFiber (P := (d.endpoint h side a).FullSubcategory) F V) := by
  let e := d.equivalence h side a t F V ok
  dsimp only
  rw [Run.replay_iff]
  exact and_congr_right fun _ =>
    ⟨fun hx => ⟨fun z => hx.false (e.inverse.obj z)⟩,
     fun hz => ⟨fun x => hz.false (e.functor.obj x)⟩⟩

end SHIGURE.FiniteDetermination.Search.ValueNames
