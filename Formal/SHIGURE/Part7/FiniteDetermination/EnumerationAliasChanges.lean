import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasRecords

/-! # Renamed conditional changes with selected witnesses (Theorem 23.2)

## Implementation notes

First move the two actual models and the arbitrary semantic arrow over the
given word translation. Then move the chosen endpoint identification over its
own permitted type comparison. Keeping the fixed inventory independent permits
different names for the change and the designated endpoint.

Use Construction 8.8 on the original change groupoid to describe the Hom sets.
A condition on the state square alone would omit the comparison of the actual
theory arrows. The dependent sums retain the permitted names, including any
coincident interpretations. Parameter values and witness names are transported
separately, so the comparison tests can inspect either component.
-/

universe u v w r s b c t z

namespace SHIGURE.FiniteDetermination.Search.Alias.Carriers

open CategoryTheory Observation Labeling ConstrainedChanges SemanticChanges

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P]
variable (e d : Carriers L) (S : Steps L P) (side : Side) (a : L.Node)

/-- The same change types and theory square on the alternate inventories of §23.1. -/
def steps : Steps e.labels P := ⟨S.src,S.tgt,S.word,S.square⟩

/-- Transport all native changes, without requiring the state maps to be invertible.
The inverse recovers both models and the entire original state map. -/
noncomputable def stepEquiv : S.Solution ≃ (e.steps S).Native :=
  S.nativeEquiv.trans (Equiv.sigmaCongrRight fun p =>
    Equiv.sigmaCongr (e.models (S.src.obj p)) fun x =>
      Equiv.sigmaCongr (e.models (S.tgt.obj p)) fun y =>
        Inventory.renamedOver (e.rename _) (e.rename _) x y (S.word p))

/-- A fixed isomorphism over any specified type comparison, between the newly
named candidate endpoint and the independently renamed fixed model. -/
noncomputable abbrev Identification (x : e.labels.Node) :=
  Σ g : x.index ⟶ a.index, {i : x.obj ≅ (d.node a).obj // i.hom.base = (L.theoryIso g).hom}

/-- The named theory comparison is retained while its actual isomorphism is conjugated. -/
noncomputable def identifications (x : L.Node) :
    (Σ g : x.index ⟶ a.index, L.NativeIsos g x.value a.value) ≃
      e.Identification d a (e.node x) :=
  Equiv.sigmaCongrRight fun g =>
    Equiv.subtypeEquiv ((e.iso x).isoCongr (d.iso a)) fun f => by
      change f.hom.base = (L.theoryIso g).hom ↔
        ((e.iso x).homCongr (d.iso a) f.hom).base = (L.theoryIso g).hom
      rw [e.base]

/-- Independent native data on the alternate carriers. Every semantic change
over its prescribed word may be paired with every permitted identification. -/
noncomputable abbrev Change :=
  Σ x : (e.steps S).Native, e.Identification d a
    (((e.steps S).atSide side).obj ((e.steps S).nativeEquiv.symm x))

/-- Theorem 23.2 for changes before applying the parameter and witness tests.
An arbitrary object on the new carriers has an inverse image in the search. -/
noncomputable def changeEquiv :
    Conditional (S.atSide side) a ≃ e.Change d S side a :=
  (Conditional.allEquiv (S.atSide side) a).trans
    (Equiv.sigmaCongr (e.stepEquiv S) fun x => by
      cases side
      · exact e.identifications d a x.source
      · exact e.identifications d a x.target)

/-- Both settings of the endpoint condition use the actual Chapter 7 projection. -/
noncomputable def projection : Side →
    (ChangeGroupoid TotalModel.{u} ⥤ ModelGroupoid TotalModel.{u})
  | .source => source _
  | .target => target _

/-- Evaluate the designated endpoint either before or after native realization. -/
theorem projection_eq : S.atSide side ⋙ Node.native L = S.native ⋙ projection side := by
  cases side
  · exact S.source_eq
  · exact S.target_eq

/-- Direct realization of a renamed native object in Construction 8.8. -/
noncomputable def changeObject (p : e.Change d S side a) :
    EndpointFiber (projection side) (Core.mk (d.node a).obj) :=
  endpointFiberObj _ _ (change _ p.1.2.2.2.val) (by cases side <;> exact Core.isoMk p.2.2.val)

variable {S side a}
variable (x y : Conditional (S.atSide side) a)

/-- The isomorphism of actual changes comes from the two sortwise aliases. -/
noncomputable def stepIso :
    S.native.obj x.step ≅ change TotalModel (e.stepEquiv S x.step).2.2.2.val :=
  changeIso x.step.hom (e.iso x.step.source) (e.iso x.step.target)

/-- The original actual fiber object at the chosen endpoint, with the full fixed
identification transported by Construction 8.8. -/
noncomputable def movedChange :
    EndpointFiber (projection side) (Core.mk (d.node a).obj) :=
  endpoint _ (Core.isoMk (d.iso a))
    (Conditional.actual (projection side) (projection_eq S side) x) (e.stepIso x)

/-- The object equivalence and the two-fiber transport agree on the actual change,
including its specified endpoint comparison. -/
theorem moved_change_eq :
    e.movedChange d x = e.changeObject d S side a (e.changeEquiv d S side a x) := by
  have h : (Conditional.actual (projection side) (projection_eq S side) x).iso =
      (eqToIso (projection_eq S side).symm).app x.step ≪≫ x.obj.iso := rfl
  change endpointFiberObj _ _ _ (((projection side).mapIso (e.stepIso x)).isoCongr
    (Core.isoMk (d.iso a)) (Conditional.actual (projection side) (projection_eq S side) x).iso) = _
  rw [h]
  cases side
  · rw [show (eqToIso (projection_eq S .source).symm).app x.step = Iso.refl _ from rfl,
      Iso.refl_trans]
    apply congrArg (endpointFiberObj (projection .source) (Core.mk (d.node a).obj)
      (change _ (e.stepEquiv S x.step).2.2.2.val))
    apply Iso.ext
    apply Core.hom_ext
    rfl
  · rw [show (eqToIso (projection_eq S .target).symm).app x.step = Iso.refl _ from rfl,
      Iso.refl_trans]
    apply congrArg (endpointFiberObj (projection .target) (Core.mk (d.node a).obj)
      (change _ (e.stepEquiv S x.step).2.2.2.val))
    apply Iso.ext
    apply Core.hom_ext
    rfl

/-- All arrows in the actual fixed fiber are transported before imposing the
type, parameter and witness restrictions of Theorem 23.2. -/
noncomputable def changeFiberHom :
    (Conditional.actual (projection side) (projection_eq S side) x ⟶
      Conditional.actual (projection side) (projection_eq S side) y) ≃
      (e.movedChange d x ⟶ e.movedChange d y) :=
  endpointHom (projection side) (Core.isoMk (d.iso a))
    (Conditional.actual (projection side) (projection_eq S side) x)
    (Conditional.actual (projection side) (projection_eq S side) y) (e.stepIso x) (e.stepIso y)

/-- Both theory components of the renamed comparison must cover the same allowed tuple. -/
noncomputable abbrev ChangeSquare :=
  Σ g : x.step.raw.tag ⟶ y.step.raw.tag, {f : e.movedChange d x ⟶ e.movedChange d y //
    f.fst.iso.hom.left.base = (L.theoryIso (S.src.map g)).hom ∧
    f.fst.iso.hom.right.base = (L.theoryIso (S.tgt.map g)).hom}

/-- The actual comparison tuple is unchanged by carrier renaming at both ends.
This proves recovery for every permitted type name in Theorem 23.2. -/
noncomputable def changeSquares : (x ⟶ y) ≃ e.ChangeSquare d x y :=
  (Conditional.actualSquares (projection side) (projection_eq S side) x y).trans
    (Equiv.sigmaCongrRight fun g =>
      Equiv.subtypeEquiv (e.changeFiberHom d x y) fun f => by
        change (f.fst.iso.hom.left.base = (L.theoryIso (S.src.map g)).hom ∧
          f.fst.iso.hom.right.base = (L.theoryIso (S.tgt.map g)).hom) ↔
          ((e.iso x.step.source).homCongr (e.iso y.step.source) f.fst.iso.hom.left).base =
            (L.theoryIso (S.src.map g)).hom ∧
          ((e.iso x.step.target).homCongr (e.iso y.step.target) f.fst.iso.hom.right).base =
            (L.theoryIso (S.tgt.map g)).hom
        rw [e.base, e.base])

/-- The renamed comparison is functorial in the actual conditional change groupoid,
so identities, inverses and compositions all act on the same recovered objects. -/
noncomputable def changeFunctor (S : Steps L P) (side : Side) (a : L.Node) :
    Conditional (S.atSide side) a ⥤ EndpointFiber (projection side) (Core.mk (d.node a).obj) where
  obj := e.movedChange d
  map {x y} f := (e.changeSquares d x y f).2.val
  map_id x := by
    let G := Conditional.actualFunctor (projection side) (projection_eq S side) a
    change e.changeFiberHom d x x (G.map (𝟙 x)) = _
    rw [G.map_id]
    exact endpoint_id (projection side) (Core.isoMk (d.iso a)) (G.obj x) (e.stepIso x)
  map_comp {x y z} f g := by
    let G := Conditional.actualFunctor (projection side) (projection_eq S side) a
    change e.changeFiberHom d x z (G.map (f ≫ g)) = _
    rw [G.map_comp]
    exact endpoint_comp (projection side) (Core.isoMk (d.iso a)) (G.obj x) (G.obj y)
      (e.stepIso x) (e.stepIso y) (G.obj z) (e.stepIso z) (G.map f) (G.map g)

section Records

variable {Q : Type b} {Q' : Type c} {W : Q → Type t}
variable (H : Restrictions (Conditional (S.atSide side) a) (Choice W))
variable (q : Q ≃ Q') (W' : Q' → Type z)

/-- A native conditional change with its renamed parameter and chosen witness.
The original procedures are run after reading back these coordinates. -/
noncomputable abbrev ChangeRecord :=
  {p : e.Change d S side a × Choice W' //
    H.objects.valid ((e.changeEquiv d S side a).symm p.1,(choicesEquiv q).symm p.2)}

/-- Theorem 23.2 identifies the entire output type with renamed native solutions
including the selected parameters, witnesses and prescribed endpoint isomorphisms. -/
noncomputable def changeRecords : H.Record ≃ e.ChangeRecord d H q W' :=
  records H (e.changeEquiv d S side a) (choicesEquiv q)

variable {W'} (n : ∀ a, W a ≃ W' (q a)) (i j k : H.Record)

/-- A permitted actual comparison between renamed representatives carries its theory
tag and the chosen correspondence of renamed witnesses. All three tests are retained. -/
noncomputable abbrev ChangeComparison :=
  {p : e.ChangeSquare d i.data.1 j.data.1 ×
      (choicesEquiv (W' := W') q i.data.2 ⟶ choicesEquiv q j.data.2) //
    (H.compare i.data j.data).valid
      ((e.changeSquares d i.data.1 j.data.1).symm p.1,(witnessEquiv q n _ _).symm p.2)}

/-- Theorem 23.2 recovers precisely the full Hom sets between the named representatives
in the allowed types, with no identification of different witness correspondences. -/
noncomputable def changeHom : (i ⟶ j) ≃ e.ChangeComparison d H q n i j :=
  comparisons H i j (e.changeSquares d _ _) (witnessEquiv q n _ _)

/-- The admissible comparison retains each component used to compute composition. -/
theorem change_hom_val (f : i ⟶ j) :
    (e.changeHom d H q n i j f).val.1.1 = f.val.1.val.val.1 ∧
    (e.changeHom d H q n i j f).val.1.2.val = (e.changeFunctor d S side a).map f.val.1 ∧
    (e.changeHom d H q n i j f).val.2 = witnessEquiv q n _ _ f.val.2 := ⟨rfl,rfl,rfl⟩

variable (J : Catalogue I) (C : Catalogue P) (t : TheoryEquality L) (w : Batch (Choice W))

/-- Every renamed native conditional solution with its chosen data occurs through
a representative in the actual finite run of Theorem 23.2. -/
theorem change_represented (p : e.ChangeRecord d H q W') :
    ∃ i ∈ (conditional S side a J C t w H).output.objects.values,
      e.changeRecords d H q W' i = p :=
  represented _ (e.changeRecords d H q W') p

/-- Every admissible fixed comparison with its witness correspondence occurs in
the comparison traversal of that same conditional run. -/
theorem change_arrow (p : e.ChangeComparison d H q n i j) :
    ∃ f ∈ ((conditional S side a J C t w H).output.arrows i j).values,
      e.changeHom d H q n i j f = p :=
  arrow_mem _ (e.changeHom d H q n i j) p

/-- Composing two rows acts on the theory tuple, the actual fixed comparison
and the witness bijection by their respective composition operations. -/
theorem change_comp (f : i ⟶ j) (g : j ⟶ k) :
    let p := (e.changeHom d H q n i j f).val
    let r := (e.changeHom d H q n j k g).val
    let h := (e.changeHom d H q n i k (f ≫ g)).val
    h.1.1 = p.1.1 ≫ r.1.1 ∧ h.1.2.val = p.1.2.val ≫ r.1.2.val ∧ h.2 = p.2 ≫ r.2 :=
  ⟨rfl, (e.changeFunctor d S side a).map_comp f.val.1 g.val.1,
    witness_comp q n f.val.2 g.val.2⟩

/-- Every composable pair of renamed comparisons has its computed composite in
the original output table, with the components determined by `change_comp`. -/
theorem change_row (p : e.ChangeComparison d H q n i j) (r : e.ChangeComparison d H q n j k) :
    let f := (e.changeHom d H q n i j).symm p
    let g := (e.changeHom d H q n j k).symm r
    ⟨i,j,k,f,g,f ≫ g⟩ ∈ (conditional S side a J C t w H).output.compositions :=
  row_mem _ (e.changeHom d H q n i j) (e.changeHom d H q n j k) p r

end Records

end SHIGURE.FiniteDetermination.Search.Alias.Carriers
