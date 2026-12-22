import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationCompletion
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationSteps

/-! # Presenting comparisons by actual theory isomorphisms (Theorem 23.2)

The algorithms keep each allowed name, even for presentations with more
than one name for the same component. When type comparisons are given
directly as tuples of actual theory isomorphisms, equality of all their
components already determines the tuple. The following comparisons remove
redundant bookkeeping in exactly this case. The semantic Hom sets then
have only the condition of lying over a permitted tuple.

## Implementation notes

The finite procedure uses named comparisons so that its composition table is
executable. The final comparison with the ambient category forgets a name only after
proving uniqueness. Forgetting arbitrary duplicate names at the start could change Hom
cardinalities.
-/

universe u v w r s t z k l

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Labeling Presentation ConstrainedChanges

/-- The uniqueness of the tag over each semantic arrow allows its replacement by an existence
proof. -/
private noncomputable def forgetTags {G : Type u} {A : Type v} (P : G → A → Prop)
    (unique : ∀ g h a, P g a → P h a → g = h) :
    (Σ g, {a // P g a}) ≃ {a // ∃ g, P g a} := by
  refine Equiv.ofBijective (fun x => ⟨x.2.val,x.1,x.2.property⟩) ⟨?_,?_⟩
  · rintro ⟨g,a,hg⟩ ⟨h,b,hh⟩ e
    have e' : a = b := congrArg Subtype.val e
    subst b
    have he := unique g h a hg hh
    subst h
    rfl
  · rintro ⟨a,⟨g,hg⟩⟩
    exact ⟨⟨g,a,hg⟩,rfl⟩

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P]

namespace Steps

variable (S : Steps L P)

/-- A comparison of types is represented by its two actual theory components. -/
def tuples {x y : P} (f : x ⟶ y) :=
  (Theory.ofInterpretation (L.word (S.src.map f)),
   Theory.ofInterpretation (L.word (S.tgt.map f)))

namespace Solution

variable {S} (x y : S.Solution)

/-- The permitted endpoint components of an isomorphism of actual arrows. -/
def covers (g : x.raw.tag ⟶ y.raw.tag) (q : Arrow.mk x.hom ≅ Arrow.mk y.hom) : Prop :=
  q.hom.left.base = (L.theoryIso (S.src.map g)).hom ∧
    q.hom.right.base = (L.theoryIso (S.tgt.map g)).hom

/-- An actual comparison square is equivalently a pair of actual endpoint isomorphisms
with the original theory components and the commuting equation. -/
noncomputable def actualSquareEquiv :
    x.NativeSquare y ≃ Σ g, {q // x.covers y g q} where
  toFun p := by
    let q := Arrow.isoMk' x.hom y.hom p.val.2.1.2.val p.val.2.2.2.val p.property.2
    refine ⟨p.val.1,q,?_,?_⟩
    · exact p.val.2.1.2.property.trans
        (congrArg (fun f => (L.theoryIso f).hom) p.property.1.1)
    · exact p.val.2.2.2.property.trans
        (congrArg (fun f => (L.theoryIso f).hom) p.property.1.2)
  invFun p :=
    ⟨⟨p.1,
      ⟨S.src.map p.1,Arrow.leftFunc.mapIso p.2.val,p.2.property.1⟩,
      ⟨S.tgt.map p.1,Arrow.rightFunc.mapIso p.2.val,p.2.property.2⟩⟩,
      ⟨rfl,rfl⟩,p.2.val.hom.w⟩
  left_inv p := by
    rcases p with ⟨⟨g,⟨i,a,ha⟩,⟨j,b,hb⟩⟩,⟨hi,hj⟩,h⟩
    change i = S.src.map g at hi
    change j = S.tgt.map g at hj
    subst i j
    rfl
  right_inv p := by
    apply congrArg (Sigma.mk p.1)
    apply Subtype.ext
    apply Iso.ext
    apply Arrow.hom_ext <;> rfl

/-- When the catalogue elements are the actual tuples, the original change-groupoid
Hom is recovered exactly, restricted only by the permitted theory comparisons. -/
noncomputable def actualHom
    (faithful : Function.Injective (S.tuples (x := x.raw.tag) (y := y.raw.tag))) :
    (x ⟶ y) ≃ {q : Arrow.mk x.hom ≅ Arrow.mk y.hom // ∃ g, x.covers y g q} :=
  ((x.squareEquiv y).trans (x.actualSquareEquiv y)).trans
    (forgetTags (x.covers y) fun _ _ _ h k =>
      faithful (Prod.ext (h.1.symm.trans k.1) (h.2.symm.trans k.2)))

/-- The semantic Hom comparison is exactly the map of the native realization functor. -/
theorem actualHom_val
    (faithful : Function.Injective (S.tuples (x := x.raw.tag) (y := y.raw.tag))) (f : x ⟶ y) :
    (x.actualHom y faithful f).val = (S.native.map f).iso := rfl

end Solution
end Steps

namespace Conditional

open CategoryTheory.Limits SemanticChanges

variable {S : Steps L P} {D : S.Solution ⥤ L.Node} {a : L.Node}
variable (G : ChangeGroupoid TotalModel.{u} ⥤ ModelGroupoid TotalModel.{u})
variable (e : D ⋙ Node.native L = S.native ⋙ G) (x y : Conditional D a)

/-- Evaluation directly in the original change groupoid. Use `S.source_eq`
or `S.target_eq` to choose the designated endpoint. -/
noncomputable def actual : EndpointFiber G (Core.mk a.obj) :=
  endpointFiberObj G _ (S.native.obj x.step) ((eqToIso e.symm).app x.step ≪≫ x.obj.iso)

/-- The fixed comparison equation agrees with the equation for the
two-fiber on the full change groupoid. -/
theorem actual_iff (f : x.step ⟶ y.step) :
    G.map (S.native.map f) ≫ (actual G e y).iso.hom = (actual G e x).iso.hom ↔
      x.fixed y f := by
  let i := eqToIso e.symm
  change (S.native ⋙ G).map f ≫ i.hom.app y.step ≫ y.obj.iso.hom =
    i.hom.app x.step ≫ x.obj.iso.hom ↔ _
  rw [← Category.assoc, i.hom.naturality, Category.assoc]
  exact cancel_epi (i.hom.app x.step)

/-- Actual fixed comparisons, including the permitted theory tuple. -/
noncomputable abbrev ActualSquare :=
  Σ g, {f : actual G e x ⟶ actual G e y // x.step.covers y.step g f.fst.iso}

/-- The unrestricted part of an actual fixed comparison. -/
noncomputable def original (p : ActualSquare G e x y) : x.step ⟶ y.step :=
  ((x.step.squareEquiv y.step).trans (x.step.actualSquareEquiv y.step)).symm
    ⟨p.1,p.2.val.fst.iso,p.2.property⟩

/-- Recover both components as the same arrow of the original change groupoid. -/
theorem original_eq (p : ActualSquare G e x y) :
    S.native.map (original G e x y p) = p.2.val.fst := by
  apply Core.hom_ext
  exact congrArg (fun q => q.2.val.hom)
    (((x.step.squareEquiv y.step).trans (x.step.actualSquareEquiv y.step)).apply_symm_apply
      ⟨p.1,p.2.val.fst.iso,p.2.property⟩)

/-- Recover the original comparison and verify its actual fixed equation. -/
noncomputable def recoverActual (p : ActualSquare G e x y) : x ⟶ y := by
  refine ⟨original G e x y p, ?_⟩
  rw [← actual_iff G e, original_eq]
  exact endpointFiber_hom_condition _ _ p.2.val

/-- All fixed comparisons in the actual change two-fiber with a permitted type name,
including when the presentation allows duplicate names. -/
noncomputable def actualSquares : (x ⟶ y) ≃ ActualSquare G e x y where
  toFun f :=
    let p := ((x.step.squareEquiv y.step).trans (x.step.actualSquareEquiv y.step)) f.val
    ⟨p.1,endpointFiberHom G _ (S.native.map f.val)
      ((actual_iff G e x y f.val).mpr f.property),p.2.property⟩
  invFun := recoverActual G e x y
  left_inv f := Subtype.ext
    (((x.step.squareEquiv y.step).trans (x.step.actualSquareEquiv y.step)).symm_apply_apply f.val)
  right_inv p := by
    apply congrArg (Sigma.mk p.1)
    apply Subtype.ext
    exact CategoricalPullback.hom_ext (original_eq G e x y p) (Subsingleton.elim _ _)

/-- With actual theory tuples as names the only remaining condition on an
original fixed comparison is that its underlying theory tuple is allowed. -/
noncomputable def actualHom
    (faithful : Function.Injective
      (S.tuples (x := x.step.raw.tag) (y := y.step.raw.tag))) :
    (x ⟶ y) ≃ {q : actual G e x ⟶ actual G e y // ∃ g, x.step.covers y.step g q.fst.iso} :=
  (actualSquares G e x y).trans
    (forgetTags (fun g (q : actual G e x ⟶ actual G e y) => x.step.covers y.step g q.fst.iso)
      fun _ _ _ h k => faithful (Prod.ext (h.1.symm.trans k.1) (h.2.symm.trans k.2)))

/-- Realization in the original endpoint groupoid preserves identities and composition. -/
noncomputable def actualFunctor (a : L.Node) : Conditional D a ⥤ EndpointFiber G (Core.mk a.obj) where
  obj x := actual G e x
  map {x y} f := (actualSquares G e x y f).2.val
  map_id x := CategoricalPullback.hom_ext (S.native.map_id x.step) (Subsingleton.elim _ _)
  map_comp f g := CategoricalPullback.hom_ext
    (S.native.map_comp f.val g.val) (Subsingleton.elim _ _)

/-- Dropping a unique theory label leaves exactly the actual fixed comparison. -/
theorem actualHom_val
    (faithful : Function.Injective
      (S.tuples (x := x.step.raw.tag) (y := y.step.raw.tag))) (f : x ⟶ y) :
    (actualHom G e x y faithful f).val = (actualFunctor G e a).map f := rfl

/-- Realization in Construction 8.8 on the Chapter 7 source functor itself. -/
noncomputable def sourceFiber (S : Steps L P) (a : L.Node) :
    Conditional S.sourceFunctor a ⥤ EndpointFiber (SemanticChanges.source TotalModel.{u}) (Core.mk a.obj) :=
  actualFunctor (S := S) (D := S.sourceFunctor) (SemanticChanges.source _) S.source_eq a

/-- The corresponding realization when the target is fixed. -/
noncomputable def targetFiber (S : Steps L P) (a : L.Node) :
    Conditional S.targetFunctor a ⥤ EndpointFiber (SemanticChanges.target TotalModel.{u}) (Core.mk a.obj) :=
  actualFunctor (S := S) (D := S.targetFunctor) (SemanticChanges.target _) S.target_eq a

end Conditional

variable {V : Type t} [Quiver.{z} V] {R : HomRel (Paths V)}

namespace Diagram

variable (D : Diagram L P V)

/-- The actual comparison tuple specified by the diagram type. -/
def tuples {x y : P} (f : x ⟶ y) (a : V) :=
  Theory.ofInterpretation (L.word ((D.index a).map f))

namespace Solution

variable {D} (x y : D.Solution R)

/-- At the level of actual diagram comparisons the allowed range is just
the range of the specified theory-component tuples. -/
noncomputable def actualHom
    (faithful : Function.Injective (D.tuples (x := x.raw.tag) (y := y.raw.tag))) :
    (x ⟶ y) ≃ {i : x.diagram ≅ y.diagram //
      ∃ g : x.raw.tag ⟶ y.raw.tag, ∀ a, (i.app (vertex R a)).hom.base =
        (L.theoryIso ((D.index a).map g)).hom} :=
  (squareEquiv x y).trans
    (forgetTags (fun g (i : x.diagram ≅ y.diagram) =>
      ∀ a, (i.app (vertex R a)).hom.base = (L.theoryIso ((D.index a).map g)).hom)
      fun _ _ _ h k => faithful (funext fun a => (h a).symm.trans (k a)))

/-- The underlying natural isomorphism is the output of the realization functor. -/
theorem actualHom_val
    (faithful : Function.Injective (D.tuples (x := x.raw.tag) (y := y.raw.tag))) (f : x ⟶ y) :
    (x.actualHom y faithful f).val = ((native D R).map f).iso := rfl

end Solution

variable {D} {W : Type k} [Quiver.{l} W] {K : HomRel (Paths W)}
variable {ι : Shape K ⥤ Shape R} {F : D.Fixed ι}

namespace Fixed.Solution

variable (x y : F.Solution)

/-- Equality of all the permitted theory components identifies the original
Hom of the completion groupoid without any additional type witness. -/
noncomputable def actualHom
    (faithful : Function.Injective
      (D.tuples (x := x.raw.ambient.raw.tag) (y := y.raw.ambient.raw.tag))) :
    (x ⟶ y) ≃ {i : x.obj ⟶ y.obj //
      ∃ g : x.raw.ambient.raw.tag ⟶ y.raw.ambient.raw.tag,
        ∀ a : V, (i.fst.iso.app (vertex R a)).hom.base =
          (L.theoryIso ((D.index a).map g)).hom} :=
  (homEquiv x y).trans
    (forgetTags (fun g (i : x.obj ⟶ y.obj) =>
      ∀ a : V, (i.fst.iso.app (vertex R a)).hom.base =
        (L.theoryIso ((D.index a).map g)).hom)
      fun _ _ _ h k => faithful (funext fun a => (h a).symm.trans (k a)))

/-- The equivalence preserves the comparison as an actual two-fiber morphism. -/
theorem actualHom_val
    (faithful : Function.Injective
      (D.tuples (x := x.raw.ambient.raw.tag) (y := y.raw.ambient.raw.tag))) (f : x ⟶ y) :
    (x.actualHom y faithful f).val = (native F).map f := rfl

end Fixed.Solution
end Diagram

end SHIGURE.FiniteDetermination.Search
