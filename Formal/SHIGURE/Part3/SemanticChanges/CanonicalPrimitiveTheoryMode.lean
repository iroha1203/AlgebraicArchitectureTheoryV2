import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveProgramDescent
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedTransport
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveDirectRestriction

/-!
# Theory-indexed changes in independent primitive reference coordinates

Setting 7.1 supplies a chosen representative for every admissible theory
arrow. Its actual pullback on all maps, including the common fixed model,
is displayed by the natural comparison of the realization categories.

## Implementation notes

The displayed fibers may change coordinates by an equivalence. They always
consist of models referenced over the same whole fixed-signature structure.
Only the diagram of endpoint categories and pullback functors is compared
with the original semantics. The six equations on variable maps and their
classification are constructed from the fixed-interpretation calculation.
-/

open CategoryTheory
open CategoryTheory.Bicategory

universe j jh c u v w t a d k hp dp

noncomputable section

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open SharedPullback

variable {J : Type j} [Category.{jh} J]

/-- Chosen realization of an entire presentation family over an actual model
of its common fixed signature. Every index uses the declared shared names. -/
structure TheoryModels (D : TheoryPresentationData.{u,j,jh} J) where
  carrier : Cat.{v,w}
  fixedModels : Type k
  fixedRule : StructureRule.{u,v,w,k,a,d} D.fixedSignature carrier fixedModels
  reference : fixedRule.Category
  models : J → Type t
  rule (i : J) : StructureRule.{u,v,w,t,a,d} (D.presentation i).signature carrier (models i)
  /-- Structural interpretation of variable positions in this realization at
  the given target model, shared by all incoming theory arrows. -/
  structural (i : J) (B : models i) : Intrinsic.Structure.{u,v,w,t,a,d,hp,dp} (rule i) B
  inputs (i : J) : SupportedInputComparison fixedRule (rule i) (D.fixedNames i).val.onSort
  reduct (i : J) : NamedPrimitiveReduct.Realization (rule i) fixedRule (D.fixedNames i).val (inputs i)

namespace TheoryModels

variable {D : TheoryPresentationData.{u,j,jh} J}
variable (V : TheoryModels.{j,jh,u,v,w,t,a,d,k,hp,dp} D)

/-- The actual model category for a theory after choosing its common reference. -/
abbrev Models (i : J) := ReferencedPrimitiveModel (V.reduct i).reduct V.reference

/-- The given interpretation and the actual model functor for each theory arrow,
together with its pointwise display on the genuine referenced endpoint categories.
The selected programs carry their own intrinsic meanings at each target model. -/
structure Action (F : TheorySemantics.{j,jh,c,max u v} J) where
  display (i : J) : theoryFiber F i ≌ V.Models i
  pull {i k : J} (f : i ⟶ k) : (V.rule k).Category ⥤ (V.rule i).Category
  interpreted {i k : J} (f : i ⟶ k) : RealizedInterpretationData.{u,v,w,t,t,a,d,hp,dp,k} (sh := D.sharedNames i k)
    (V.reduct i) (V.reduct k) (pull f) (D.representative f)
  /-- Every incoming interpretation uses the specified structural data of
  its target model. This also applies to the identity and composite representatives. -/
  interpretedStructure {i k : J} (f : i ⟶ k) (B : V.models k) :
    ((interpreted f).programs B).structural = V.structural k B
  restrict {i k : J} (f : i ⟶ k) :
    theoryRestriction F f ⋙ (display i).functor ≅
      (display k).functor ⋙ ReferencedPrimitiveModel.lift (pull f) (interpreted f).reference.comparison V.reference

namespace Action

variable {V} {F : TheorySemantics.{j,jh,c,max u v} J} (E : V.Action F)

/-- Each of the five selected program values admits its formation at the
one structural interpretation fixed by the target model. Both the domain
and the partial value refer to the original represented mono. -/
theorem programFormation {i k : J} (f : i ⟶ k) (B : V.models k) :
    let p := (E.interpreted f).programs B
    let tr := (D.representative f).translation
    let F := V.structural k B
    (∀ a, Intrinsic.Total F (tr.operation (.total a)) (p.total a).val) ∧
    (∀ s, Intrinsic.Predicate F (tr.relation s) (p.relation s).val) ∧
    (∀ a, Intrinsic.Predicate F (tr.partialDomain a) (p.domain a).val) ∧
    (∀ a, Intrinsic.Guarded F (tr.operation (.partialOp a)) (p.domain a).val (p.partialValue a).val) ∧
    (∀ a, Intrinsic.Total F (tr.operation (.quantity a)) (p.quantity a).val) := by
  dsimp only
  rw [← E.interpretedStructure f B]
  let p := (E.interpreted f).programs B
  exact ⟨fun a => (p.total a).property, fun s => (p.relation s).property,
    fun a => (p.domain a).property, fun a => (p.partialValue a).property, fun a => (p.quantity a).property⟩

/-- Display the actual semantic state map and identify the target with the
literal referenced pullback using the model-level natural comparison. -/
def displayHomEquiv {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k) :
    (A ⟶ (theoryRestriction F f).obj B) ≃
      ((E.display i).functor.obj A ⟶ (ReferencedPrimitiveModel.lift (E.pull f)
        (E.interpreted f).reference.comparison V.reference).obj ((E.display k).functor.obj B)) :=
  (E.display i).fullyFaithfulFunctor.homEquiv.trans ((E.restrict f).app B).homToEquiv

/-- All independent variables and equations of the chosen theory arrow at the
two displayed endpoints. No derivation selection is an additional object field. -/
abbrev Symbols {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k) :=
  {H // SixEquations (E.interpreted f).reference (E.interpreted f).target
    ((E.display i).functor.obj A) ((E.display k).functor.obj B) H}

/-- The strict readout for this index, formed from the actual primitive
diagram and the display of the chosen pullback functor at this target. -/
def homEquiv {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k) :
    E.Symbols f A B ≃ (A ⟶ (theoryRestriction F f).obj B) :=
  ((E.interpreted f).allHomEquiv ((E.display i).functor.obj A) ((E.display k).functor.obj B)).trans
    (E.displayHomEquiv f A B).symm

/-- Genuine primitive strict fibers over every arrow of the given theory
semantics yield the mixed theory-changing mode of Theorem 7.6. -/
def primitiveMode : PrimitiveTheoryMode F where
  Symbols := E.Symbols
  evaluate f A B := E.homEquiv f A B
  recover f A B := (E.homEquiv f A B).symm
  evaluate_recover f A B := (E.homEquiv f A B).apply_symm_apply
  recover_evaluate f A B := (E.homEquiv f A B).symm_apply_apply

/-- The primitive theory-indexed changes recover the whole change groupoid,
with the actual theory square and both composition comparisons. -/
def equivalence : E.primitiveMode.Comparisons ≌ ChangeGroupoid (TotalCategory F) :=
  E.primitiveMode.equivalence

/-- The target-side reference comparison converts the actual displayed map
back to the raw values of the selected variable symbols. -/
theorem evaluate_variable {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) (s : (D.sharedNames i k).VariableSort) :
    ((E.displayHomEquiv f A B) (E.primitiveMode.evaluate f A B H)).val.val s.val ≫
      eqToHom ((E.interpreted f).carrier ((E.display k).functor.obj B).endpoint s.val) = H.val s := by
  let e := E.displayHomEquiv f A B
  let I := E.interpreted f
  let A' := (E.display i).functor.obj A
  let B' := (E.display k).functor.obj B
  change (e (e.symm (I.allHomEquiv A' B' H))).val.val s.val ≫ eqToHom _ = _
  rw [e.apply_symm_apply]
  exact I.reference.evaluate_variable I.target I.agreement A' B' H s

/-- Read the actual carrier family of a displayed referenced theory model. -/
def carriers (i : J) : theoryFiber F i ⥤ ((D.presentation i).signature.SortType → V.carrier) :=
  (E.display i).functor ⋙ ReferencedPrimitiveModel.forget (V.reduct i).reduct V.reference ⋙
    PrimitiveDirectRestriction.ruleCarriers (V.rule i)

/-- At a displayed pullback's fixed object the component of the theory
chart is the actual endpoint map followed by its mandated carrier identification. -/
def carrierIso {i k : J} (f : i ⟶ k) (B : theoryFiber F k)
    (s : (D.presentation i).signature.SortType) :
    (E.carriers i).obj ((theoryRestriction F f).obj B) s ≅
      (E.carriers k).obj B ((D.representative f).onSort s) :=
  PrimitiveComparisonSquares.carrierIso
    ((ReferencedPrimitiveModel.forget (V.reduct i).reduct V.reference).mapIso ((E.restrict f).app B)) s ≪≫
    eqToIso ((E.interpreted f).carrier ((E.display k).functor.obj B).endpoint s)

/-- The action on an arbitrary map commutes with the chosen carrier
identifications. Both the chart's naturality and the actual pullback map law enter. -/
theorem carrierIso_naturality {i k : J} (f : i ⟶ k) {A B : theoryFiber F k} (g : A ⟶ B)
    (s : (D.presentation i).signature.SortType) :
    (E.carriers i).map ((theoryRestriction F f).map g) s ≫ (E.carrierIso f B s).hom =
      (E.carrierIso f A s).hom ≫ (E.carriers k).map g ((D.representative f).onSort s) := by
  let I := E.interpreted f
  let a := (E.restrict f).hom
  have nat := congrArg (fun z : (E.display i).functor.obj ((theoryRestriction F f).obj A) ⟶
      (ReferencedPrimitiveModel.lift (E.pull f) I.reference.comparison V.reference).obj
        ((E.display k).functor.obj B) => z.val.val s) (a.naturality g)
  change ((E.display i).functor.map ((theoryRestriction F f).map g)).val.val s ≫ (a.app B).val.val s =
    (a.app A).val.val s ≫ ((E.pull f).map ((E.display k).functor.map g).val).val s at nat
  change ((E.display i).functor.map ((theoryRestriction F f).map g)).val.val s ≫
    (a.app B).val.val s ≫ eqToHom (I.carrier ((E.display k).functor.obj B).endpoint s) =
    ((a.app A).val.val s ≫ eqToHom (I.carrier ((E.display k).functor.obj A).endpoint s)) ≫
      ((E.display k).functor.map g).val.val ((D.representative f).onSort s)
  rw [← Category.assoc, nat, Category.assoc, I.pull_map ((E.display k).functor.map g).val s, Category.assoc]

/-- The all-sort natural identification required for coefficient and
declaration restrictions. It is formed from the true fiber chart and model map law. -/
def pullCarriers {i k : J} (f : i ⟶ k) :
    theoryRestriction F f ⋙ E.carriers i ≅
      E.carriers k ⋙ PrimitiveDirectRestriction.select V.carrier (D.representative f).onSort :=
  NatIso.ofComponents (fun B => {
    hom := fun s => (E.carrierIso f B s).hom
    inv := fun s => (E.carrierIso f B s).inv
    hom_inv_id := funext (fun s => (E.carrierIso f B s).hom_inv_id)
    inv_hom_id := funext (fun s => (E.carrierIso f B s).inv_hom_id) })
    (fun g => funext (fun s => E.carrierIso_naturality f g s))

/-- Equality of the independent endpoint-carrier components detects
equality of actual morphisms in the original theory fiber. -/
theorem carriers_map_injective (i : J) {A B : theoryFiber F i} {f g : A ⟶ B}
    (h : (E.carriers i).map f = (E.carriers i).map g) : f = g := by
  apply (E.display i).functor.map_injective
  apply Subtype.ext
  exact Subtype.ext h

/-- The underlying family of each theory-changing semantic map, using
the pullback's actual carrier action to return to the target coordinates. -/
def component {i k : J} (f : i ⟶ k) {A : theoryFiber F i} {B : theoryFiber F k}
    (g : A ⟶ (theoryRestriction F f).obj B) (s : (D.presentation i).signature.SortType) :
    (E.carriers i).obj A s ⟶ (E.carriers k).obj B ((D.representative f).onSort s) :=
  (E.carriers i).map g s ≫ (E.carrierIso f B s).hom

/-- Reading the actual chart on every sort of an evaluated change produces
the independent raw family, including both fixed reference coordinates. -/
theorem component_evaluate {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : E.Symbols f A B) (s : (D.presentation i).signature.SortType) :
    E.component f (E.primitiveMode.evaluate f A B H) s =
      (E.interpreted f).reference.components ((E.display i).functor.obj A) ((E.display k).functor.obj B) H.val s := by
  let e := E.displayHomEquiv f A B
  let I := E.interpreted f
  let A' := (E.display i).functor.obj A
  let B' := (E.display k).functor.obj B
  have h := I.reference.evaluate_components I.target I.agreement A' B' H s
  have eq : e (E.primitiveMode.evaluate f A B H) = I.allHomEquiv A' B' H := e.apply_symm_apply _
  have val := congrArg (fun g : A' ⟶ (ReferencedPrimitiveModel.lift _ I.reference.comparison V.reference).obj B' =>
    g.val.val s ≫ eqToHom (I.carrier B'.endpoint s)) eq
  change (_ ≫ _) ≫ eqToHom _ = _ at val
  change _ ≫ _ ≫ eqToHom (I.carrier B'.endpoint s) = _
  rw [← Category.assoc]
  exact val.trans h

/-- Setting 7.1's unit and composition isomorphisms act on carriers by the
specified changes of sort indices in the chosen representative family. They
refer only to the semantic functors and their charts. -/
structure CarrierCoherence : Prop where
  unit (i : J) (A : theoryFiber F i) (s : (D.presentation i).signature.SortType) :
    (E.carriers i).map ((F.mapId (.mk (Opposite.op i))).inv.toNatTrans.app A) s ≫
      (E.carrierIso (𝟙 i) A s).hom =
        eqToHom (congrArg ((E.carriers i).obj A) (congrFun (D.identityWitness i).sortEq s).symm)
  composition {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (A : theoryFiber F k)
      (s : (D.presentation i).signature.SortType) :
    (E.carriers i).map ((F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app A) s ≫
      (E.carrierIso (f ≫ g) A s).hom =
        (E.carrierIso f ((theoryRestriction F g).obj A) s).hom ≫
        (E.carrierIso g A ((D.representative f).onSort s)).hom ≫
        eqToHom (congrArg ((E.carriers k).obj A) (congrFun (D.compositionWitness f g).sortEq s).symm)

variable (coh : E.CarrierCoherence)

/-- Compose two independent raw map families on the written intermediate
sort and apply the sort equality of the original composition witness. -/
def composeRaw {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    {A : theoryFiber F i} {B : theoryFiber F j} {N : theoryFiber F k}
    (H : ∀ s, (E.carriers i).obj A s ⟶ (E.carriers j).obj B ((D.representative f).onSort s))
    (K : ∀ s, (E.carriers j).obj B s ⟶ (E.carriers k).obj N ((D.representative g).onSort s))
    (s : (D.presentation i).signature.SortType) :
    (E.carriers i).obj A s ⟶ (E.carriers k).obj N ((D.representative (f ≫ g)).onSort s) :=
  H s ≫ K ((D.representative f).onSort s) ≫
    eqToHom (congrArg ((E.carriers k).obj N) (congrFun (D.compositionWitness f g).sortEq s).symm)

include coh in
/-- The actual semantic composite with its κ component reads as the
composition of the two raw families, for every sort and every arrow. -/
theorem component_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    {A : theoryFiber F i} {B : theoryFiber F j} {N : theoryFiber F k}
    (a : A ⟶ (theoryRestriction F f).obj B) (b : B ⟶ (theoryRestriction F g).obj N)
    (s : (D.presentation i).signature.SortType) :
    E.component (f ≫ g) (a ≫ (theoryRestriction F f).map b ≫
      (F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app N) s =
      E.composeRaw f g (E.component f a) (E.component g b) s := by
  unfold component composeRaw
  simp only [Functor.map_comp, Pi.comp_apply, Category.assoc, coh.composition]
  rw [← Category.assoc ((E.carriers i).map ((theoryRestriction F f).map b) s),
    E.carrierIso_naturality]
  simp only [Category.assoc]

/-- In a fixed theory index the actual chart jointly detects all state-map
components. When the base changes by equality its sort cast is explicit. -/
private theorem state_iff_components {i k : J} {u v : i ⟶ k} {A : theoryFiber F i}
    {B : theoryFiber F k} (e : u = v)
    (f : A ⟶ (theoryRestriction F u).obj B) (g : A ⟶ (theoryRestriction F v).obj B) :
    f = g ≫ eqToHom (congrArg (fun q => (theoryRestriction F q).obj B) e.symm) ↔
      ∀ s, E.component u f s = E.component v g s ≫
        eqToHom (congrArg ((E.carriers k).obj B) (congrArg (fun q => (D.representative q).onSort s) e.symm)) := by
  subst v
  simp only [eqToHom_refl, Category.comp_id]
  constructor
  · rintro rfl s
    rfl
  · intro h
    apply E.carriers_map_injective i
    exact funext (fun s => (cancel_mono (E.carrierIso u B s).hom).mp (h s))

include coh in
/-- The raw carrier comparison over four changing theory indices. The two
written paths use independent primitive assignments, and their sort cast
comes from the equality of the two theory composites. Each κ is computed
by its actual carrier coherence in the proof. -/
theorem indexedSquare_iff {A B A' B' : TotalCategory F}
    (u : A.base ⟶ B.base) (v : A'.base ⟶ B'.base)
    (α : A.base ⟶ A'.base) (β : B.base ⟶ B'.base)
    (H : E.Symbols u A.fiber B.fiber) (K : E.Symbols v A'.fiber B'.fiber)
    (a : E.Symbols α A.fiber A'.fiber) (b : E.Symbols β B.fiber B'.fiber) :
    E.primitiveMode.arrow ⟨A,B,u,H⟩ ≫ E.primitiveMode.arrow ⟨B,B',β,b⟩ =
      E.primitiveMode.arrow ⟨A,A',α,a⟩ ≫ E.primitiveMode.arrow ⟨A',B',v,K⟩ ↔
    ∃ same : u ≫ β = α ≫ v, ∀ s,
      E.composeRaw u β ((E.interpreted u).reference.components _ _ H.val)
        ((E.interpreted β).reference.components _ _ b.val) s =
      E.composeRaw α v ((E.interpreted α).reference.components _ _ a.val)
        ((E.interpreted v).reference.components _ _ K.val) s ≫
        eqToHom (congrArg ((E.carriers B'.base).obj B'.fiber)
          (congrArg (fun q => (D.representative q).onSort s) same.symm)) := by
  rw [Pseudofunctor.CoGrothendieck.Hom.ext_iff]
  apply exists_congr
  intro same
  rw [E.state_iff_components same]
  change (∀ s, E.component (u ≫ β) (E.primitiveMode.evaluate u A.fiber B.fiber H ≫
      (theoryRestriction F u).map (E.primitiveMode.evaluate β B.fiber B'.fiber b) ≫
      (F.mapComp β.op.toLoc u.op.toLoc).inv.toNatTrans.app B'.fiber) s =
    E.component (α ≫ v) (E.primitiveMode.evaluate α A.fiber A'.fiber a ≫
      (theoryRestriction F α).map (E.primitiveMode.evaluate v A'.fiber B'.fiber K) ≫
      (F.mapComp v.op.toLoc α.op.toLoc).inv.toNatTrans.app B'.fiber) s ≫ _) ↔ _
  simp only [E.component_comp coh, composeRaw, E.component_evaluate]


include coh in
/-- Reading the semantic unit of the theory action gives the identity
at every carrier after the original representative's identity sort equation. -/
theorem component_unit (i : J) (A : theoryFiber F i) (s : (D.presentation i).signature.SortType) :
    E.component (𝟙 i) ((F.mapId (.mk (Opposite.op i))).inv.toNatTrans.app A) s =
      eqToHom (congrArg ((E.carriers i).obj A) (congrFun (D.identityWitness i).sortEq s).symm) :=
  coh.unit i A s

/-- Independent raw coordinates of two primitive endpoint comparisons
over varying theory indices. The state equation uses only the original
variable assignments, the named fixed maps and the sort witnesses. -/
def RawComparison {x y : E.primitiveMode.Object}
    (a : E.primitiveMode.EndpointComparison x.source y.source)
    (b : E.primitiveMode.EndpointComparison x.target y.target) : Prop :=
  ∃ same : x.interpretation ≫ b.theory.hom = a.theory.hom ≫ y.interpretation, ∀ s,
    E.composeRaw x.interpretation b.theory.hom
      ((E.interpreted x.interpretation).reference.components _ _ x.symbols.val)
      ((E.interpreted b.theory.hom).reference.components _ _ b.forward.val) s =
    E.composeRaw a.theory.hom y.interpretation
      ((E.interpreted a.theory.hom).reference.components _ _ a.forward.val)
      ((E.interpreted y.interpretation).reference.components _ _ y.symbols.val) s ≫
      eqToHom (congrArg ((E.carriers y.target.base).obj y.target.fiber)
        (congrArg (fun q => (D.representative q).onSort s) same.symm))

/-- Changing-theory comparisons can be recovered using their raw components.
The two endpoint isomorphisms, the base square and each actual κ are retained. -/
def rawComparisonEquiv (x y : E.primitiveMode.Comparisons) :
    {p : E.primitiveMode.EndpointComparison x.source y.source ×
      E.primitiveMode.EndpointComparison x.target y.target // E.RawComparison (x := x) (y := y) p.1 p.2} ≃
      (x ⟶ y) := by
  refine Equiv.trans ?_ (E.primitiveMode.squareEquiv x y)
  let valid (a : E.primitiveMode.EndpointComparison x.source y.source)
      (b : E.primitiveMode.EndpointComparison x.target y.target) :
      E.primitiveMode.arrow x ≫ (E.primitiveMode.endpointIso b).hom =
        (E.primitiveMode.endpointIso a).hom ≫ E.primitiveMode.arrow y ↔
        E.RawComparison (x := x) (y := y) a b :=
    E.indexedSquare_iff coh x.interpretation y.interpretation a.theory.hom b.theory.hom
      x.symbols y.symbols a.forward b.forward
  refine {
    toFun := fun p => ?_
    invFun := fun r => ?_
    left_inv := ?_
    right_inv := ?_ }
  · have square := (E.primitiveMode.comparison_iff x y _ _).mp ((valid _ _).mpr p.property)
    exact ⟨p.val.1, p.val.2, square.choose, square.choose_spec⟩
  · exact ⟨(r.left, r.right), (valid _ _).mp ((E.primitiveMode.comparison_iff x y _ _).mpr
      ⟨r.theory, r.state⟩)⟩
  · intro p
    exact Subtype.ext rfl
  · rintro ⟨a, b, e, h⟩
    rfl

end Action
end TheoryModels
end SHIGURE.SemanticChanges.CanonicalPrimitive
