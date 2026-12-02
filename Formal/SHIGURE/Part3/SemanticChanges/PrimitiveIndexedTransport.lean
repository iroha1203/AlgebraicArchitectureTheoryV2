import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedChanges
import Formal.SHIGURE.Part3.SemanticChanges.ComparisonFamily
import Formal.SHIGURE.Part3.SemanticChanges.FixedDeclarationContexts
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! # Primitive composition, coefficients and declaration restriction

The coefficient or context transformation acts by its specified endpoint
functors followed by its interchange component. The Grothendieck construction
keeps both theory indices unchanged and acts on every theory-isomorphism
comparison. The semantic action determines the symbol action by reconstruction.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j jh c ch b bh u v w t a d

noncomputable section

namespace SHIGURE.SemanticChanges
/-- The selected representative of a composite quotient arrow has the
composite sort function, by equivalence of interpretation representatives. -/
theorem representative_composite_sort {S T U : Theory.{u}} (f : S ⟶ T) (g : T ⟶ U)
    (s : S.signature.SortType) : (f ≫ g).out.onSort s = g.out.onSort (f.out.onSort s) := by
  refine congrFun (f := (f ≫ g).out.onSort) (g := (g.out.comp f.out).onSort) ?_ s
  apply Interpretation.Equivalent.onSort_eq
  apply (Theory.ofInterpretation_eq_iff _ _).mp
  exact (Quotient.out_eq (f ≫ g)).trans
    ((congrArg₂ (fun (a : S ⟶ T) (b : T ⟶ U) => a ≫ b)
        (show Theory.ofInterpretation f.out = f from Quotient.out_eq f)
        (show Theory.ofInterpretation g.out = g from Quotient.out_eq g)).symm.trans
      (Theory.ofInterpretation_comp f.out g.out))

/-- In actual native semantics, the primitive symbol of the composite over
the quotient theory index is the composite of the two original symbols. -/
theorem nativePrimitive_comp {S T U : Theory.{u}} (f : S ⟶ T) (g : T ⟶ U)
    (A : Model S) (B : Model T) (C : Model U)
    (H : SetMixedInterpretation f.out A B) (K : SetMixedInterpretation g.out B C)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    let L := nativePrimitiveMode.comp
      (A := (⟨S,A⟩ : TotalCategory setTheorySemantics)) (B := ⟨T,B⟩) (C := ⟨U,C⟩) f g H K
    cast (congrArg C.obj.carrier (representative_composite_sort f g s)) (L.val s x) =
      K.val (f.out.onSort s) (H.val s x) := by
  let h := setMixedReadout f.out A B H
  let k := setMixedReadout g.out B C K
  let e := fun {X Y : Theory.{u}} (a : X ⟶ Y) (N : Model Y) =>
    Functor.congr_obj (representative_pullback a) N
  let compare : (Theory.modelPullback f).obj ((Theory.modelPullback g).obj C) ⟶
      (Theory.modelPullback (f ≫ g)).obj C := (setTheorySemantics.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C
  have cmp : compare = eqToHom (Functor.congr_obj (Theory.modelPullback_comp f g).symm C) := by
    exact Cat.eqToHom_app (C := Cat.of (Model U)) (D := Cat.of (Model S))
      (Theory.modelPullback g ⋙ Theory.modelPullback f).toCatHom (Theory.modelPullback (f ≫ g)).toCatHom
      (congrArg Functor.toCatHom (Theory.modelPullback_comp f g).symm) C
  change cast _ ((((h ≫ eqToHom (e f B)) ≫ (Theory.modelPullback f).map
    (k ≫ eqToHom (e g C)) ≫ compare) ≫ eqToHom (e (f ≫ g) C).symm).hom.onSort s x) = _
  rw [Functor.congr_hom (representative_pullback f).symm]
  simp only [cmp, Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
    cast_cast, cast_eq, h, k, setMixedReadout_onSort]

namespace TheoryCarrierRules

variable {J : Type j} [Category.{jh} J] {F : TheorySemantics.{j,jh,t,max u v} J}
variable (D : TheoryCarrierRules.{j,jh,u,v,w,t,a,d} F)

section

variable (R : D.CarrierReindexing)

/-- The actual pullback carrier, compared with the carrier of the translated sort. -/
def actualCarrier {i k : J} (f : i ⟶ k) (B : theoryFiber F k) (s : (D.signature i).SortType) :
    (D.rule i).carrier ((D.display i).obj ((theoryRestriction F f).obj B)) s =
    (D.rule k).carrier ((D.display k).obj B) (D.onSort f s) :=
  (congrArg (fun X => (D.rule i).carrier X s) (D.pull_display f B).symm).trans
    (R.carrierEq f ((D.display k).obj B) s)

/-- The map of actual endpoint carriers, for a state map over f. -/
def component {i k : J} (f : i ⟶ k) {A : theoryFiber F i} {B : theoryFiber F k}
    (h : A ⟶ (theoryRestriction F f).obj B) (s : (D.signature i).SortType) :
    (D.rule i).carrier ((D.display i).obj A) s ⟶
    (D.rule k).carrier ((D.display k).obj B) (D.onSort f s) :=
  ((D.display i).map h).val s ≫ eqToHom (D.actualCarrier R f B s)

/-- Transporting a rule object transports the identity at each of its carrier sorts. -/
private theorem carrier_transport (i : J) {X Y : (D.rule i).Category} (e : X = Y)
    (s : (D.signature i).SortType) :
    (eqToHom e).val s = eqToHom (congrArg (fun N => (D.rule i).carrier N s) e) := by
  subst Y
  rfl

/-- Composition of displayed model maps composes the corresponding carrier maps. -/
private theorem carrier_comp (i : J) {X Y Z : (D.rule i).Category} (h : X ⟶ Y) (k : Y ⟶ Z)
    (s : (D.signature i).SortType) : (h ≫ k).val s = h.val s ≫ k.val s := rfl

/-- The original carrier conditions on the realization action from
Setting 7.1: pullback reindexes maps, and the two theoretical
comparison isomorphisms are identities on carriers. -/
structure CarrierAction : Prop where
  sort_id (i : J) (s : (D.signature i).SortType) : D.onSort (𝟙 i) s = s
  sort_comp {i k l : J} (f : i ⟶ k) (g : k ⟶ l) (s : (D.signature i).SortType) :
    D.onSort (f ≫ g) s = D.onSort g (D.onSort f s)
  pull_map {i k : J} (f : i ⟶ k) {A B : theoryFiber F k} (h : A ⟶ B)
      (s : (D.signature i).SortType) :
    ((D.display i).map ((theoryRestriction F f).map h)).val s ≫ eqToHom (D.actualCarrier R f B s) =
      eqToHom (D.actualCarrier R f A s) ≫ ((D.display k).map h).val (D.onSort f s)
  unit (i : J) (A : theoryFiber F i) (s : (D.signature i).SortType) :
    ∃ e, ((D.display i).map ((F.mapId (.mk (Opposite.op i))).inv.toNatTrans.app A)).val s =
      eqToHom e
  composition {i k l : J} (f : i ⟶ k) (g : k ⟶ l) (A : theoryFiber F l)
      (s : (D.signature i).SortType) :
    ∃ e, ((D.display i).map ((F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app A)).val s =
      eqToHom e

end

variable (R : D.Reindexing)

/-- The computed component at every variable sort is the value of the
primitive symbol interpreted in the independent target endpoint. -/
theorem evaluate_component {i k : J} (f : i ⟶ k) (A : theoryFiber F i) (B : theoryFiber F k)
    (H : D.Symbols R f A B) (s : (D.shared i k).VariableSort) :
    D.component R.toCarrierReindexing f ((D.primitiveMode R).evaluate f A B H) s.val = H.val s := by
  let h := (D.primitiveMode R).evaluate f A B H
  have read := congrArg (fun K : D.Symbols R f A B => K.val s)
    ((D.primitiveMode R).recover_evaluate f A B H)
  change (D.displayMap f h).val s.val ≫ eqToHom (R.carrierEq f ((D.display k).obj B) s.val) = _ at read
  simpa only [component, displayMap, D.carrier_comp, D.carrier_transport, Category.assoc,
    eqToHom_trans, h, actualCarrier] using read

variable (action : D.CarrierAction R.toCarrierReindexing)

/-- For *arbitrary* admitted state changes, evaluation reads the symbol
of the total composite as K at the translated sort after H, with fixed
components included. -/
theorem component_comp {A B C : TotalCategory F} (f : A.base ⟶ B.base) (g : B.base ⟶ C.base)
    (H : D.Symbols R f A.fiber B.fiber) (K : D.Symbols R g B.fiber C.fiber)
    (s : (D.signature A.base).SortType) :
    let P := D.primitiveMode R
    D.component R.toCarrierReindexing (f ≫ g)
      (P.evaluate (f ≫ g) _ _ (P.comp (A := A) (B := B) (C := C) f g H K)) s =
      D.component R.toCarrierReindexing f (P.evaluate f _ _ H) s ≫
      D.component R.toCarrierReindexing g (P.evaluate g _ _ K) (D.onSort f s) ≫
      eqToHom (congrArg ((D.rule C.base).carrier ((D.display C.base).obj C.fiber))
        (action.sort_comp f g s).symm) := by
  let P := D.primitiveMode R
  let h := P.evaluate f _ _ H
  let k := P.evaluate g _ _ K
  let κ := (F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C.fiber
  obtain ⟨e, he⟩ := action.composition f g C.fiber s
  have hp := action.pull_map f k s
  dsimp only
  rw [PrimitiveTheoryMode.comp, PrimitiveTheoryMode.evaluate_recover]
  unfold component
  simp only [Functor.map_comp, D.carrier_comp, Category.assoc, he, eqToHom_trans]
  change ((D.display A.base).map h).val s ≫ _ = ((D.display A.base).map h).val s ≫ _
  apply congrArg (fun z => ((D.display A.base).map h).val s ≫ z)
  have tail := congrArg (fun z => z ≫ eqToHom (D.actualCarrier R.toCarrierReindexing g C.fiber (D.onSort f s)) ≫
    eqToHom (congrArg ((D.rule C.base).carrier ((D.display C.base).obj C.fiber))
      (action.sort_comp f g s).symm)) hp
  simpa only [Category.assoc, eqToHom_trans] using tail

end TheoryCarrierRules

namespace PrimitiveTheoryMode
variable {J : Type j} [Category.{jh} J] {F G : TheorySemantics.{j,jh,c,ch} J}
variable (D : PrimitiveTheoryMode F) (E : PrimitiveTheoryMode G)

/-- The two functors of the total equivalence are explicit symbol evaluation
and explicit symbol recovery, including their action on squares. -/
def equivalence : D.Comparisons ≌ ChangeGroupoid (TotalCategory F) where
  functor := D.readout
  inverse := D.inverse
  unitIso := NatIso.ofComponents (fun x => eqToIso (D.ofArrow_arrow x).symm) (by
    intro x y h
    apply InducedCategory.hom_ext
    simp [readout, inverse, InducedCategory.eqToHom_hom])
  counitIso := NatIso.ofComponents (fun x => eqToIso (D.change_ofArrow x)) (by
    intro x y h
    simp [readout, inverse, Category.assoc])
  functor_unitIso_comp := by
    intro x
    simp [readout, InducedCategory.eqToHom_hom]

/-- Every strong transformation uses L on the source, R on the target,
and χ for the translated state map. This includes context restriction. -/
def transport (α : F ⟶ G) : D.Comparisons ⥤ E.Comparisons :=
  D.readout ⋙ mapChanges (Pseudofunctor.CoGrothendieck.map α) ⋙ E.inverse

/-- The transported symbol family, prior to reading any comparison square. -/
def transportSymbols (α : F ⟶ G) {i k : J} (f : i ⟶ k) (A : theoryFiber F i)
    (B : theoryFiber F k) (H : D.Symbols f A B) :
    E.Symbols f ((α.app (.mk (Opposite.op i))).toFunctor.obj A)
      ((α.app (.mk (Opposite.op k))).toFunctor.obj B) :=
  E.recover f _ _ ((α.app (.mk (Opposite.op i))).toFunctor.map (D.evaluate f A B H) ≫
    (α.naturality f.op.toLoc).hom.toNatTrans.app B)

/-- The total transport's interpretation uses the original index and
exactly these reconstructed symbols. -/
theorem transport_obj (α : F ⟶ G) (x : D.Object) :
    (D.transport E α).obj x =
      ⟨(Pseudofunctor.CoGrothendieck.map α).obj x.source,
       (Pseudofunctor.CoGrothendieck.map α).obj x.target, x.interpretation,
       D.transportSymbols E α x.interpretation _ _ x.symbols⟩ := rfl

/-- Actual primitive transport evaluates to L(h) followed by χ. -/
theorem evaluate_transport (α : F ⟶ G) {i k : J} (f : i ⟶ k) (A : theoryFiber F i)
    (B : theoryFiber F k) (H : D.Symbols f A B) :
    E.evaluate f _ _ (D.transportSymbols E α f A B H) =
      (α.app (.mk (Opposite.op i))).toFunctor.map (D.evaluate f A B H) ≫
        (α.naturality f.op.toLoc).hom.toNatTrans.app B :=
  E.evaluate_recover _ _ _ _

/-- Evaluation commutes with transport on both objects and comparison arrows. -/
def transportReadout (α : F ⟶ G) :
    D.transport E α ⋙ E.readout ≅ D.readout ⋙ mapChanges (Pseudofunctor.CoGrothendieck.map α) :=
  NatIso.ofComponents (fun x => eqToIso (E.change_ofArrow
    ((mapChanges (Pseudofunctor.CoGrothendieck.map α)).obj (D.readout.obj x)))) (by
      intro x y h
      simp [transport, readout, inverse, Category.assoc])

end PrimitiveTheoryMode

namespace CoefficientTheoryFamily

variable {B : Type b} [Category.{bh} B] {J : Type j} [Category.{jh} J]

open Pseudofunctor.CoGrothendieck

/-- Composing with a vertical source arrow precomposes the state component. -/
private theorem vertical_source {F : TheorySemantics J} {i : J} {X Y : theoryFiber F i}
    {Z : TotalCategory F} (u : X ⟶ Y) (k : (⟨i,Y⟩ : TotalCategory F) ⟶ Z) :
    (ι F i).map u ≫ k = ⟨k.base, u ≫ k.fiber⟩ := by
  obtain ⟨p, hp⟩ := (Hom.ext_iff _ _).mp (Category.id_comp k)
  refine Hom.ext _ _ ?_ ?_
  · exact p
  simpa only [categoryStruct_comp_fiber, categoryStruct_id_fiber, ι_map_fiber, Category.assoc] using
    congrArg (fun z => u ≫ z) hp

/-- Composing with a vertical target arrow pulls its state map back before composition. -/
private theorem vertical_target {F : TheorySemantics J} {i : J} {Y Z : theoryFiber F i}
    {X : TotalCategory F} (k : X ⟶ (⟨i,Y⟩ : TotalCategory F)) (v : Y ⟶ Z) :
    k ≫ (ι F i).map v = ⟨k.base, k.fiber ≫ (theoryRestriction F k.base).map v⟩ := by
  let t : X ⟶ (⟨i,Z⟩ : TotalCategory F) := ⟨k.base, k.fiber ≫ (theoryRestriction F k.base).map v⟩
  obtain ⟨p, hp⟩ := (Hom.ext_iff _ _).mp (Category.comp_id t)
  refine Hom.ext _ _ ?_ ?_
  · exact p
  simpa only [t, categoryStruct_comp_fiber, categoryStruct_id_fiber, ι_map_fiber,
    Functor.map_comp, Category.assoc, theoryRestriction] using hp

/-- A total strong transformation carries vertical maps by its actual fiber functor. -/
private theorem map_vertical {F G : TheorySemantics J} (α : F ⟶ G) (i : J)
    {X Y : theoryFiber F i} (u : X ⟶ Y) :
    (map α).map ((ι F i).map u) = (ι G i).map ((α.app (.mk (Opposite.op i))).toFunctor.map u) := by
  obtain ⟨_, hp⟩ := (Hom.ext_iff _ _).mp ((map α).map_id (⟨i,Y⟩ : TotalCategory F))
  refine Hom.ext _ _ ?_ ?_
  · rfl
  simpa only [map_map_fiber, ι_map_fiber, categoryStruct_id_fiber, categoryStruct_id_base, ι_map_base,
    Functor.map_comp, Category.assoc, eqToHom_refl, Category.comp_id] using
    congrArg (fun z => (α.app (.mk (Opposite.op i))).toFunctor.map u ≫ z) hp

/-- Equality of strong transformations induces equality transport in every theory fiber. -/
theorem mod_transport {F G : TheorySemantics J} {α β : F ⟶ G} (p : α = β) (i : LocallyDiscrete Jᵒᵖ) :
    (eqToHom p).as.app i = eqToHom (congrArg (fun t : F ⟶ G => t.app i) p) := by
  cases p
  rfl

/-- A modification acts on the total category by the actual vertical
component at the endpoint theory. -/
def totalModification {F G : TheorySemantics J} {α β : F ⟶ G} (e : α ≅ β) :
    Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β :=
  NatIso.ofComponents (fun x => (Pseudofunctor.CoGrothendieck.ι G x.base).mapIso
    ((Cat.Hom.toNatIso (modificationAt e x.base)).app x.fiber)) (by
      intro x y f
      change (map α).map f ≫ (ι G y.base).map _ = (ι G x.base).map _ ≫ (map β).map f
      rw [vertical_target, vertical_source]
      refine Hom.ext _ _ ?_ ?_
      · rfl
      simp only [eqToHom_refl, Category.comp_id]
      let θ := (e.hom.as.app (.mk (Opposite.op x.base))).toNatTrans
      let v := (e.hom.as.app (.mk (Opposite.op y.base))).toNatTrans.app y.fiber
      have commute := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans
        (e.hom.as.naturality f.base.op.toLoc)) y.fiber
      change θ.app _ ≫ (β.naturality f.base.op.toLoc).hom.toNatTrans.app _ =
        (α.naturality f.base.op.toLoc).hom.toNatTrans.app _ ≫ (G.map f.base.op.toLoc).toFunctor.map v at commute
      change (_ ≫ _) ≫ (G.map f.base.op.toLoc).toFunctor.map v = θ.app _ ≫ _ ≫ _
      rw [Category.assoc, ← commute, ← Category.assoc, θ.naturality f.fiber, Category.assoc])

/-- The vertical total arrow of a modification at an individual model. -/
private def liftedCell {F G : TheorySemantics J} {α β : F ⟶ G}
    (η : α ⟶ β) (x : TotalCategory F) : (map α).obj x ⟶ (map β).obj x :=
  (ι G x.base).map ((η.as.app (.mk (Opposite.op x.base))).toNatTrans.app x.fiber)

/-- Vertical composition of modifications becomes composition of their vertical total arrows. -/
private theorem lifted_comp {F G : TheorySemantics J} {α β γ : F ⟶ G}
    (η : α ⟶ β) (θ : β ⟶ γ) (x : TotalCategory F) :
    liftedCell (η ≫ θ) x = liftedCell η x ≫ liftedCell θ x := (ι G x.base).map_comp _ _

/-- Whiskering on the left evaluates the vertical arrow at the translated model. -/
private theorem lifted_left {F G H : TheorySemantics J} (α : F ⟶ G) {β γ : G ⟶ H}
    (η : β ⟶ γ) (x : TotalCategory F) :
    liftedCell (α ◁ η) x = liftedCell η ((map α).obj x) := rfl

/-- Whiskering on the right applies the total functor to the vertical arrow. -/
private theorem lifted_right {F G H : TheorySemantics J} {α β : F ⟶ G}
    (η : α ⟶ β) (γ : G ⟶ H) (x : TotalCategory F) :
    liftedCell (η ▷ γ) x = (map γ).map (liftedCell η x) := (map_vertical γ x.base _).symm

/-- Equality transport of transformations gives equality transport of their total images. -/
private theorem lifted_transport {F G : TheorySemantics J} {α β : F ⟶ G}
    (p : α = β) (x : TotalCategory F) : liftedCell (eqToHom p) x =
      eqToHom (congrArg (fun t => (map t).obj x) p) := by
  cases p
  exact (ι G x.base).map_id _

/-- The associator of strong transformations is an identity on model objects. -/
private theorem lifted_assoc {F G H K : TheorySemantics J} (a : F ⟶ G) (b : G ⟶ H)
    (c : H ⟶ K) (x : TotalCategory F) : liftedCell (α_ a b c).hom x = 𝟙 _ :=
  (ι K x.base).map_id _

/-- The left unitor of a strong transformation is an identity on model objects. -/
private theorem lifted_leftUnit {F G : TheorySemantics J} (a : F ⟶ G) (x : TotalCategory F) :
    liftedCell (λ_ a).hom x = 𝟙 _ := (ι G x.base).map_id _

/-- The right unitor of a strong transformation is an identity on model objects. -/
private theorem lifted_rightUnit {F G : TheorySemantics J} (a : F ⟶ G) (x : TotalCategory F) :
    liftedCell (ρ_ a).hom x = 𝟙 _ := (ι G x.base).map_id _

variable (P : CoefficientTheoryFamily B J)

/-- Total unit comparison supplied by the given coefficient modification. -/
private def totalUnitCell (b : B) :=
  Cat.Hom.isoMk (totalModification (P.mapId (.mk b)) ≪≫ mapIdIso _)

/-- Total compositor supplied by the given coefficient modification. -/
private def totalCompCell {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :=
  Cat.Hom.isoMk (totalModification (P.mapComp f.toLoc g.toLoc) ≪≫ mapCompIso _ _)

/-- The total unit is the given vertical map over the identity of each model's theory. -/
private theorem totalUnit_hom (b : B) (x : TotalCategory (P.obj (.mk b))) :
    (totalUnitCell P b).hom.toNatTrans.app x = liftedCell (P.mapId (.mk b)).hom x :=
  Category.comp_id _

/-- The forward total compositor reads the given forward coefficient modification. -/
private theorem totalComp_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : TotalCategory (P.obj (.mk a))) :
    (totalCompCell P f g).hom.toNatTrans.app x = liftedCell (P.mapComp f.toLoc g.toLoc).hom x :=
  Category.comp_id _

/-- The inverse total compositor reads the given inverse coefficient modification. -/
private theorem totalComp_inv {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : TotalCategory (P.obj (.mk a))) :
    (totalCompCell P f g).inv.toNatTrans.app x = liftedCell (P.mapComp f.toLoc g.toLoc).inv x :=
  Category.id_comp _

/-- Every mapped comparison between coefficient arrows is transport along their equality. -/
private theorem lifted_map₂ {a b : LocallyDiscrete B} {f g : a ⟶ b} (t : f ⟶ g)
    (x : TotalCategory (P.obj a)) : liftedCell (P.map₂ t) x =
      eqToHom (congrArg (fun k => (map (P.map k)).obj x) (LocallyDiscrete.eq_of_hom t)) := by
  rw [show t = eqToHom (LocallyDiscrete.eq_of_hom t) from Subsingleton.elim _ _,
    P.toPrelaxFunctor.map₂_eqToHom, lifted_transport]

/-- The actual total semantic pseudofunctor, built from endpoint coefficient
changes, their interchange squares, and unit/composition modifications. -/
def totalFamily : Pseudofunctor (LocallyDiscrete B) Cat := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (TotalCategory (P.obj (.mk b))))
    (fun f => (map (P.map f.toLoc)).toCatHom)
    (totalUnitCell P) (totalCompCell P) ?_ ?_ ?_
  · intro b₀ b₁ b₂ b₃ f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have hc := congrArg (fun η => liftedCell η x) (P.map₂_associator f.toLoc g.toLoc h.toLoc).symm
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
      Cat.eqToHom_app, totalComp_hom, totalComp_inv, totalUnit_hom, lifted_comp, lifted_left,
      lifted_right, lifted_assoc, lifted_map₂, eqToHom_refl, Category.comp_id, Category.id_comp] using hc
  · intro b₀ b₁ f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have hc := congrArg (fun η => liftedCell η x) (P.map₂_left_unitor f.toLoc).symm
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app,
      Cat.eqToHom_app, totalComp_hom, totalComp_inv, totalUnit_hom, lifted_comp, lifted_left,
      lifted_right, lifted_leftUnit, lifted_map₂, eqToHom_refl, Category.comp_id, Category.id_comp] using hc
  · intro b₀ b₁ f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have hc := congrArg (fun η => liftedCell η x) (P.map₂_right_unitor f.toLoc).symm
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.rightUnitor_hom_app,
      Cat.eqToHom_app, totalComp_hom, totalComp_inv, totalUnit_hom, lifted_comp, lifted_left,
      lifted_right, lifted_rightUnit, lifted_map₂, eqToHom_refl, Category.comp_id, Category.id_comp] using hc

variable (D : ∀ b : B, PrimitiveTheoryMode (P.obj (.mk b)))

/-- The primitive presentation over all coefficients or supported contexts.
The semantic transport is built above from the *specified* action of P. -/
noncomputable def primitiveFamily : Pseudofunctor (LocallyDiscrete B) Cat :=
  comparisonFamily (changeFamily P.totalFamily) (fun b => (D b).Comparisons)
    (fun b => (D b).equivalence)

/-- The fiberwise evaluations constitute one strong transformation, so its
unit, composition, and naturality hold for the same primitive evaluations. -/
noncomputable def primitiveEvaluation : P.primitiveFamily D ⟶ changeFamily P.totalFamily :=
  comparisonEvaluation (changeFamily P.totalFamily) (fun b => (D b).Comparisons)
    (fun b => (D b).equivalence)

/-- The actual action is the transport of the given endpoint functors and χ. -/
theorem primitiveFamily_map {b b' : B} (f : b ⟶ b') :
    ((P.primitiveFamily D).map f.toLoc).toFunctor =
      (D b).transport (D b') (P.map f.toLoc) := rfl

/-- The component of the strong transformation is the generated total readout. -/
theorem primitiveEvaluation_app (b : B) :
    ((P.primitiveEvaluation D).app (.mk b)).toFunctor = (D b).readout := rfl

/-- The ordinary natural isomorphism underlying a coefficient unit. -/
private def familyUnitCell (F : Pseudofunctor (LocallyDiscrete B) Cat) (b : B) :
    (F.map (𝟙 b).toLoc).toFunctor ≅ 𝟭 (F.obj (.mk b)) :=
  Cat.Hom.toNatIso (F.mapId (.mk b))

/-- The ordinary natural isomorphism underlying coefficient composition. -/
private def familyCompCell (F : Pseudofunctor (LocallyDiscrete B) Cat)
    {b b' b'' : B} (f : b ⟶ b') (g : b' ⟶ b'') :
    (F.map (f ≫ g).toLoc).toFunctor ≅ (F.map f.toLoc).toFunctor ⋙ (F.map g.toLoc).toFunctor :=
  Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)

/-- The unit comparison of the primitive family applies the original
unit on the total category and recovers the interpreted symbols. -/
def primitiveUnit (b : B) :
    (D b).transport (D b) (P.map (𝟙 b).toLoc) ≅ 𝟭 (D b).Comparisons :=
  eqToIso (P.primitiveFamily_map D (𝟙 b)).symm ≪≫ familyUnitCell (P.primitiveFamily D) b

/-- The composition comparison uses the original coefficient/context
composition modification at both endpoints and the intermediate readout. -/
def primitiveComposition {b b' b'' : B} (f : b ⟶ b') (g : b' ⟶ b'') :
    (D b).transport (D b'') (P.map (f ≫ g).toLoc) ≅
      (D b).transport (D b') (P.map f.toLoc) ⋙ (D b').transport (D b'') (P.map g.toLoc) :=
  eqToIso (P.primitiveFamily_map D (f ≫ g)).symm ≪≫ familyCompCell (P.primitiveFamily D) f g ≪≫
    eqToIso (congrArg₂ (fun L R => L ⋙ R) (P.primitiveFamily_map D f) (P.primitiveFamily_map D g))

/-- Direct strong evaluation for the original realization data. Its input
consists of endpoint structure rules and Setting 7.1 carrier identifications.
The strict-fiber and total-readout equivalences are both constructed. -/
noncomputable def ruleEvaluation
    {P : CoefficientTheoryFamily.{b,j,bh,jh,max u v,t} B J}
    (rules : ∀ b : B, TheoryCarrierRules.{j,jh,u,v,w,t,a,d} (P.obj (.mk b)))
    (reindex : ∀ b, (rules b).Reindexing) :=
  P.primitiveEvaluation (fun b => (rules b).primitiveMode (reindex b))

/-- The transported state in this realization uses precisely its coefficient
change at the source and its original interchange component at the target. -/
theorem coefficient_state {b b' : B} (l : b ⟶ b') {i k : J} (f : i ⟶ k)
    (A : P.fiber b i) (Z : P.fiber b k) (H : (D b).Symbols f A Z) :
    (D b').evaluate f _ _ ((D b).transportSymbols (D b') (P.map l.toLoc) f A Z H) =
      (P.coefficientChange l i).map ((D b).evaluate f A Z H) ≫
        (P.interchange l f).hom.app Z :=
  (D b).evaluate_transport _ _ f A Z H

end CoefficientTheoryFamily
namespace TheoryPresentationData

variable {J : Type j} [Category.{jh} J] (D : TheoryPresentationData J)
variable (permitted : D.FixedRepresentatives) (M : Structure D.fixedSignature)

/-- The actual restricted representatives have the composite sort map,
by their original retained composition witnesses. -/
theorem selectedRepresentative_comp_sort (U : D.Ctx) {i k l : J} (f : i ⟶ k) (g : k ⟶ l)
    (s : (DeclarationContext.Selected.signature (U.val i)).SortType) :
    (D.selectedRepresentative U (f ≫ g)).onSort s =
      (D.selectedRepresentative U g).onSort ((D.selectedRepresentative U f).onSort s) := by
  exact Subtype.ext (congrFun (D.compositionWitness f g).sortEq s.val)

/-- Fixed-set composition reads every component, including a variable
source sort whose image in the middle theory is fixed. -/
theorem fixedPrimitive_comp (U : D.Ctx) {i k l : J} (f : i ⟶ k) (g : k ⟶ l)
    (A : D.SelectedFixedModels U i M) (B : D.SelectedFixedModels U k M)
    (C : D.SelectedFixedModels U l M) (H : D.SelectedSymbols permitted U M f A B)
    (K : D.SelectedSymbols permitted U M g B C)
    (s : (DeclarationContext.Selected.signature (U.val i)).SortType) (x : A.model.obj.carrier s) :
    let mode := D.fixedPrimitiveMode permitted U M
    let L := mode.comp (A := (⟨i,A⟩ : TotalCategory (D.fixedSemantics permitted U M)))
      (B := ⟨k,B⟩) (C := ⟨l,C⟩) f g H K
    cast (congrArg C.model.obj.carrier (D.selectedRepresentative_comp_sort U f g s))
      (D.selectedStateValues permitted U M (f ≫ g) A C L.val s x) =
      D.selectedStateValues permitted U M g B C K.val ((D.selectedRepresentative U f).onSort s)
        (D.selectedStateValues permitted U M f A B H.val s x) := by
  let P := D.fixedPrimitiveMode permitted U M
  let L := P.comp (A := (⟨i,A⟩ : TotalCategory (D.fixedSemantics permitted U M)))
    (B := ⟨k,B⟩) (C := ⟨l,C⟩) f g H K
  let h := P.evaluate f A B H
  let k' := P.evaluate g B C K
  have read := P.evaluate_recover (f ≫ g) A C
    (h ≫ (D.selectedFixedPullback permitted U M f).map k' ≫
      ((D.fixedSemantics permitted U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C)
  have values := congrArg (fun a : A ⟶ (D.selectedFixedPullback permitted U M (f ≫ g)).obj C =>
    (FixedModel.Hom.modelHom a).hom.onSort s x) read
  change D.selectedStateValues permitted U M (f ≫ g) A C L.val s x = _ at values
  change cast _ (D.selectedStateValues permitted U M (f ≫ g) A C L.val s x) = _
  rw [values]
  change cast _ ((FixedModel.forget.map (h ≫ (D.selectedFixedPullback permitted U M f).map k' ≫
    ((D.fixedSemantics permitted U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app C)).hom.onSort s x) = _
  simp only [D.fixedSemantics_mapComp_inv_app, Functor.map_comp, eqToHom_map, Model.comp_apply,
    Model.eqToHom_apply, cast_cast, cast_eq]
  rfl

/-- Identity declaration restriction fixes the selected fixed-model category. -/
theorem fixedRestriction_id (U : D.Ctx) (i : J) :
    D.fixedRestriction (le_refl U) i M = 𝟭 _ := by
  apply fixed_functor_ext
  exact congrArg (fun F => FixedModel.forget ⋙ F) (D.restriction_id U i)

/-- Successive declaration restrictions compose on all selected fixed maps. -/
theorem fixedRestriction_comp {U V W : D.Ctx} (inside : U ≤ V) (larger : V ≤ W) (i : J) :
    D.fixedRestriction (inside.trans larger) i M =
      D.fixedRestriction larger i M ⋙ D.fixedRestriction inside i M := by
  apply fixed_functor_ext
  exact congrArg (fun F => FixedModel.forget ⋙ F) (D.restriction_comp inside larger i)

/-- The actual context restriction square is induced by equality of the two pullback functors. -/
private theorem fixed_square {U V : D.Ctx} (h : U ≤ V) {x y : LocallyDiscrete Jᵒᵖ} (f : x ⟶ y) :
    ((D.fixedContextRestriction permitted h M).naturality f).hom =
      eqToHom (congrArg Functor.toCatHom (D.fixedRestriction_pullback_eq permitted h M f.as.unop)) :=
  congrArg Iso.hom (fixed_iso_of_eq _)

/-- The unit modification of restriction comes from the identity on selected models. -/
private def fixedUnitMod (U : D.Ctxᵒᵖ) :
    D.fixedContextRestriction permitted (le_refl U.unop) M ≅ 𝟙 (D.fixedSemantics permitted U.unop M) :=
  Pseudofunctor.StrongTrans.isoMk (fun i => Cat.Hom.isoMk
    (eqToIso (D.fixedRestriction_id M U.unop i.as.unop))) (by
      intro x y f
      simp only [fixed_iso_of_eq, D.fixed_square, Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
        Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- The compositor of two restrictions comes from their exact composition on selected models. -/
private def fixedCompMod {X Y Z : D.Ctxᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.fixedContextRestriction permitted (leOfHom (f ≫ g).unop) M ≅
      D.fixedContextRestriction permitted (leOfHom f.unop) M ≫
      D.fixedContextRestriction permitted (leOfHom g.unop) M :=
  Pseudofunctor.StrongTrans.isoMk (fun i => Cat.Hom.isoMk
    (eqToIso (D.fixedRestriction_comp (U := Z.unop) (V := Y.unop) (W := X.unop)
      M (leOfHom g.unop) (leOfHom f.unop) i.as.unop))) (by
        intro x y u
        simp only [fixed_iso_of_eq, Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
          D.fixed_square, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
          whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- Actual contravariant declaration action, using the restricted named
interpretations and fixed-model restriction on objects and every map. -/
noncomputable def fixedContextFamily : CoefficientTheoryFamily D.Ctxᵒᵖ J := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun U => D.fixedSemantics permitted U.unop M)
    (fun f => D.fixedContextRestriction permitted (leOfHom f.unop) M)
    (D.fixedUnitMod permitted M) (D.fixedCompMod permitted M) ?_ ?_ ?_
  all_goals
    intros
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro i
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.leftUnitor_hom_as_app, Pseudofunctor.StrongTrans.rightUnitor_hom_as_app,
      fixedCompMod, fixedUnitMod, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      Pseudofunctor.StrongTrans.isoMk_inv_as_app, fixed_iso_of_eq, CoefficientTheoryFamily.mod_transport,
      Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Specialization of the coherent primitive evaluation to the actual
restriction of fixed declarations and their interpreted operations. -/
noncomputable def fixedContextEvaluation :=
  (D.fixedContextFamily permitted M).primitiveEvaluation
    (fun U => D.fixedPrimitiveMode permitted U.unop M)

/-- The source and target of the restricted state map retain the original
interpretation index. The map uses the specified restriction/pullback square. -/
theorem fixedContext_state {U V : D.Ctx} (inside : U ≤ V)
    {i k : J} (f : i ⟶ k) (A : D.SelectedFixedModels V i M) (B : D.SelectedFixedModels V k M)
    (H : D.SelectedSymbols permitted V M f A B) :
    let P := D.fixedPrimitiveMode permitted V M
    let Q := D.fixedPrimitiveMode permitted U M
    Q.evaluate f _ _ (P.transportSymbols Q (D.fixedContextRestriction permitted inside M) f A B H) =
      (D.fixedRestriction inside i M).map (P.evaluate f A B H) ≫
      (eqToIso (D.fixedRestriction_pullback_eq permitted inside M f)).hom.app B :=
  (D.fixedPrimitiveMode permitted V M).evaluate_transport _ _ f A B H

end TheoryPresentationData

end SHIGURE.SemanticChanges

end
