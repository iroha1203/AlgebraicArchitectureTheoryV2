import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationEvaluated

/-! # Evaluations specified only on the finite type range of Theorem 23.2

## Implementation notes

A comparison in the first pullback preserves the range of feasible fixed
identifications by the theory part of its triangle. This permits extending an
evaluation by the undefined value of `Option` on the other components without
assuming that its codomain is inhabited. The extension is used only to compare
with the unrestricted notation of Construction 8.8. The executable tests are
unchanged and the final equivalence uses the original subset of the original
set of values. Picking an arbitrary element there would fail for the empty set.
-/

universe u v w r s b c e

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory CategoryTheory.Limits Labeling ConstrainedChanges

namespace Steps.Admission.Laws

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {S : Steps L P}
variable {B : Type b} [Groupoid.{c} B] {H : S.Admission B}
variable (h : H.Laws) (D : S.Solution ⥤ L.Node) (a : L.Node) {E : Type e}

/-- The theory component of the fixed triangle gives the composite name at
the source, even when the permitted projection on theory names is not faithful. -/
theorem named_of_hom {x y : h.Endpoint D a} (f : x ⟶ y) (hy : h.named D a y) :
    h.named D a x := by
  obtain ⟨g,hg⟩ := hy
  let p := (h.steps ⋙ D).map f.fst
  have e := congrArg (fun k => k.iso.hom.base) (endpointFiber_hom_condition _ _ f)
  change (Node.realize p).hom.base ≫ y.iso.hom.iso.hom.base = x.iso.hom.iso.hom.base at e
  refine ⟨p.1 ≫ g,e.symm.trans ?_⟩
  rw [Node.realize_base,hg]
  exact (L.word_comp p.1 g).symm

/-- A permitted endpoint with its original record and actual identification.
The label used to recognize the interpretation is not extra semantic data. -/
noncomputable def inRange (x : Conditional (h.steps ⋙ D) a) : (h.named D a).FullSubcategory :=
  ⟨x.obj,(h.named_iff D a _).mpr ⟨x,rfl⟩⟩

/-- A representative exists by the fixed comparison reconstruction of
Theorem 23.2. It will only be used in the semantic comparison proof. -/
private noncomputable def representative (x : (h.named D a).FullSubcategory) :
    Conditional (h.steps ⋙ D) a :=
  Classical.choose ((h.named_iff D a x.obj).mp x.property)

/-- The representative has precisely the original identification. -/
private theorem representative_obj (x : (h.named D a).FullSubcategory) :
    (h.representative D a x).obj = x.obj :=
  Classical.choose_spec ((h.named_iff D a x.obj).mp x.property)

variable (v : Conditional (h.steps ⋙ D) a → E)
    (hv : ∀ {x y}, (x ⟶ y) → v x = v y)

/-- Give the value only on the permitted finite tables. Comparison invariance
makes it a functor on the actual first pullback within the type range. -/
noncomputable def fromTables (hv : ∀ {x y}, (x ⟶ y) → v x = v y) :
    (h.named D a).FullSubcategory ⥤ Discrete E where
  obj x := ⟨v (h.representative D a x)⟩
  map {x y} f := eqToHom (Discrete.ext (hv ((Conditional.homEquiv _ _).symm
    (eqToHom (h.representative_obj D a x) ≫ f.hom ≫
      eqToHom (h.representative_obj D a y).symm))))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The value on every table is recovered even if a different name was
chosen for its theory interpretation. -/
theorem from_tables_apply (x : Conditional (h.steps ⋙ D) a) :
    ((h.fromTables D a v hv).obj (h.inRange D a x)).as = v x :=
  hv ((Conditional.homEquiv (h.representative D a (h.inRange D a x)) x).symm
    (eqToHom (h.representative_obj D a (h.inRange D a x))))

variable (F : (h.named D a).FullSubcategory ⥤ Discrete E)
variable (V : Set E) (t : Procedure (Conditional D a × B))

/-- Partial semantic value on the unrestricted first pullback. This
extension is independent of the computational test on finite entries. -/
noncomputable def extendValue (z : h.Endpoint D a) : Option E := by
  classical
  exact if hz : h.named D a z then some (F.obj ⟨z,hz⟩).as else none

/-- The original subset membership problem is unchanged on a named object. -/
theorem extend_value (z : (h.named D a).FullSubcategory) :
    h.extendValue D a F z.obj = some (F.obj z).as := by
  classical
  exact dif_pos z.property

/-- No element of the original value set needs to be invented elsewhere. -/
theorem extend_value_of_not_named (z : h.Endpoint D a) (hz : ¬ h.named D a z) :
    h.extendValue D a F z = none := by
  classical
  exact dif_neg hz

/-- The extension is invariant along *every* comparison of the first
pullback. The inverse triangle excludes comparisons across the two cases. -/
theorem extend_invariant {x y : h.Endpoint D a} (f : x ⟶ y) :
    h.extendValue D a F x = h.extendValue D a F y := by
  by_cases hy : h.named D a y
  · let z : (h.named D a).FullSubcategory := ⟨x,h.named_of_hom D a f hy⟩
    let w : (h.named D a).FullSubcategory := ⟨y,hy⟩
    exact (h.extend_value D a F z).trans
      ((congrArg some (Discrete.eq_of_hom (F.map (ObjectProperty.homMk (X := z) (Y := w) f)))).trans
        (h.extend_value D a F w).symm)
  · have hx := mt (h.named_of_hom D a (Groupoid.inv f)) hy
    exact (h.extend_value_of_not_named D a F x hx).trans
      (h.extend_value_of_not_named D a F y hy).symm

/-- Construction 8.8 on the entire endpoint fiber, using exactly the
test supplied on the finite range and allowing only original values. -/
noncomputable def extension : h.Evaluation D a (Option E) where
  value := h.extendValue D a F
  values := some '' V
  procedure := t

/-- The extension introduces neither new accepted objects nor new conditions
on any object in range. -/
theorem extension_mem (x : (h.named D a).FullSubcategory) :
    (h.extension D a F V t).value x.obj ∈ (h.extension D a F V t).values ↔ (F.obj x).as ∈ V := by
  change h.extendValue D a F x.obj ∈ some '' V ↔ _
  rw [h.extend_value D a F x]
  constructor
  · rintro ⟨d,hd,e⟩
    exact Option.some.inj e ▸ hd
  · exact fun hd => ⟨_,hd,rfl⟩

variable (ok : ∀ x (hx : H.extra.condition (x.1.step.raw,x.2)), t.condition x ↔
  (F.obj (h.inRange D a (h.marked D a x hx))).as ∈ V)

/-- Only correctness at the original named endpoint is required to
apply the general reconstruction of (8.1). -/
theorem extension_sound (ok : ∀ x (hx : H.extra.condition (x.1.step.raw,x.2)),
    t.condition x ↔ (F.obj (h.inRange D a (h.marked D a x hx))).as ∈ V) :
    (h.extension D a F V t).Sound where
  invariant := h.extend_invariant D a F
  correct x hx := (ok x hx).trans
    (h.extension_mem D a F V t (h.inRange D a (h.marked D a x hx))).symm

/-- Remove the undefined value from the extended evaluated groupoid,
retaining the same admissible record, fixed triangle and every comparison. -/
private noncomputable def narrow :
    (h.extension_sound D a F V t ok).permitted.FullSubcategory ⥤
      EvaluatedFiber (P := (h.named D a).FullSubcategory) F V :=
  let j := h.extension_sound D a F V t ok
  let R : j.permitted.FullSubcategory ⥤ (h.named D a).FullSubcategory :=
    { obj := fun x => ⟨x.obj.fst,x.property⟩
      map := fun f => ObjectProperty.homMk f.hom.fst
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let val := fun x => (h.extension_mem D a F V t (R.obj x)).mp
    ((forgetEvaluationWitness j.evaluator _).obj x.obj).property
  let G : j.permitted.FullSubcategory ⥤
      (Good (X := (h.named D a).FullSubcategory) F V).FullSubcategory :=
    { obj := fun x => ⟨R.obj x,val x⟩
      map := fun f => ObjectProperty.homMk (R.map f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  G ⋙ includeGoodEvaluation (X := (h.named D a).FullSubcategory) F V

/-- Every original value witness can be restored via the injection into
`Option E`. Both comparisons of value witnesses are uniquely determined. -/
private theorem narrow_is_equivalence : (h.narrow D a F V t ok).IsEquivalence where
  faithful := ⟨fun {_ _} {_ _} e => ObjectProperty.hom_ext _
    (CategoricalPullback.hom_ext (congrArg (fun f => f.fst.hom) e) (Subsingleton.elim _ _))⟩
  full := ⟨fun {x y} f => by
    let j := h.extension_sound D a F V t ok
    exact ⟨ObjectProperty.homMk (evaluatedHomEquiv j.evaluator _ x.obj y.obj f.fst.hom),
      CategoricalPullback.hom_ext (ObjectProperty.hom_ext _ rfl) (Subsingleton.elim _ _)⟩⟩
  essSurj := ⟨fun z => by
    let j := h.extension_sound D a F V t ok
    have hz := (h.extension_mem D a F V t z.fst).mpr (by
      rw [Discrete.eq_of_hom z.iso.hom]
      exact z.snd.as.property)
    let x : j.permitted.FullSubcategory :=
      ⟨(includeGoodEvaluation j.evaluator _).obj ⟨z.fst.obj,hz⟩,z.fst.property⟩
    let f := evaluatedHomEquiv (X := (h.named D a).FullSubcategory) F V
      ((h.narrow D a F V t ok).obj x) z (𝟙 z.fst)
    exact ⟨x,⟨asIso f⟩⟩⟩

/-- Theorem 23.2 when Construction 8.8 is given on the specified theory
range alone. The output presents the groupoid with its original values. -/
noncomputable def rangeEquivalence :
    (h.restrictions D a t).Record ≌ EvaluatedFiber (P := (h.named D a).FullSubcategory) F V :=
  letI := h.narrow_is_equivalence D a F V t ok
  (h.extension_sound D a F V t ok).equivalence.trans (h.narrow D a F V t ok).asEquivalence

/-- The record and the fixed isomorphism are unchanged in the comparison
with the original evaluation on the permitted type range. -/
theorem range_object (x : (h.restrictions D a t).Record) :
    ((h.rangeEquivalence D a F V t ok).functor.obj x).fst.obj = (h.mark D a t x).obj := rfl

/-- In particular the entire original Hom is recovered by precisely the
computed type comparison, bijections and witness correspondence. -/
theorem range_map {x y : (h.restrictions D a t).Record} (f : x ⟶ y) :
    ((h.rangeEquivalence D a F V t ok).functor.map f).fst.hom.fst.hom.val =
      Move.read f.val.1.val f.val.2 := rfl

/-- It suffices to specify the value on finite table presentations of
the admissible records and their allowed identifications. -/
noncomputable def tableEquivalence
    (check : ∀ x (hx : H.extra.condition (x.1.step.raw,x.2)),
      t.condition x ↔ v (h.marked D a x hx) ∈ V) :
    (h.restrictions D a t).Record ≌
      EvaluatedFiber (P := (h.named D a).FullSubcategory) (h.fromTables D a v hv) V :=
  h.rangeEquivalence D a (h.fromTables D a v hv) V t (fun x hx => by
    rw [h.from_tables_apply]
    exact check x hx)

/-- The original finite procedure and every failure block are independent
of the semantic extension. The replay criterion uses the original value set. -/
theorem range_replay (side : Side) (F : (h.named (S.atSide side) a).FullSubcategory ⥤ Discrete E)
    (t : Procedure (Conditional (S.atSide side) a × B))
    (ok : ∀ x (hx : H.extra.condition (x.1.step.raw,x.2)), t.condition x ↔
      (F.obj (h.inRange (S.atSide side) a (h.marked (S.atSide side) a x hx))).as ∈ V)
    (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L) (witnesses : Batch B)
    (log : List Block × Block) :
    let r := conditional S side a J C eq witnesses (h.restrictions (S.atSide side) a t)
    r.replay log = true ↔ log = r.certificate ∧
      IsEmpty (EvaluatedFiber (P := (h.named (S.atSide side) a).FullSubcategory) F V) := by
  let e := h.rangeEquivalence (S.atSide side) a F V t ok
  dsimp only
  rw [Run.replay_iff]
  exact and_congr_right fun _ =>
    ⟨fun hx => ⟨fun z => hx.false (e.inverse.obj z)⟩,
     fun hz => ⟨fun x => hz.false (e.functor.obj x)⟩⟩

end Steps.Admission.Laws

end SHIGURE.FiniteDetermination.Search
