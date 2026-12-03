import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIIReferencedReadout

/-!
# Strict native pullback on referenced Part II models

The theory functor comes from strict pullback equalities of actual
Law-model functors. The references are transported along their commuting
triangles. The unit and compositor therefore act by equality transport on
models, and their carrier components can be calculated.
-/

open CategoryTheory

universe j jh m h q qh s v vh

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

section ReferenceLifts

variable {X Y Z K : Type*} [Category* X] [Category* Y] [Category* Z] [Category* K]
variable {L : X ⥤ K} {R : Y ⥤ K} {S : Z ⥤ K} {M : K}

/-- Transport references along a commuting triangle of functors. At the
reflexive equality the reference itself is used unchanged. -/
private def strictLift (P : Y ⥤ X) (e : P ⋙ L = R) :
    ReferencedPrimitiveModel R M ⥤ ReferencedPrimitiveModel L M := by
  subst R
  exact {
    obj B := ⟨P.obj B.endpoint, B.reference⟩
    map f := ⟨P.map f.val, f.property⟩
    map_id _ := Subtype.ext (P.map_id _)
    map_comp f g := Subtype.ext (P.map_comp f.val g.val) }

/-- Equality transport of a referenced map agrees with transport of its
underlying Law-model map. -/
theorem reference_eqToHom_val {A B : ReferencedPrimitiveModel L M} (e : A = B) :
    (eqToHom e).val = eqToHom (congrArg ReferencedPrimitiveModel.endpoint e) := by
  cases e
  rfl

private theorem strictLift_eq (P : Y ⥤ X) (e : P ⋙ L = R) :
    strictLift (M := M) P e = ReferencedPrimitiveModel.lift P (eqToIso e) M := by
  subst R
  have same (B : ReferencedPrimitiveModel (P ⋙ L) M) :
      (strictLift (M := M) P rfl).obj B =
        (ReferencedPrimitiveModel.lift P (Iso.refl _) M).obj B := by
    apply congrArg (fun ref => ReferencedPrimitiveModel.mk (P.obj B.endpoint) ref)
    exact (Iso.refl_trans B.reference).symm
  refine CategoryTheory.Functor.ext same ?_
  intro A B f
  apply Subtype.ext
  change P.map f.val = (eqToHom (same A)).val ≫ P.map f.val ≫ (eqToHom (same B).symm).val
  simp only [reference_eqToHom_val]
  have hA : congrArg ReferencedPrimitiveModel.endpoint (same A) = rfl := Subsingleton.elim _ _
  have hB : congrArg ReferencedPrimitiveModel.endpoint (same B).symm = rfl := Subsingleton.elim _ _
  rw [hA, hB]
  change P.map f.val = 𝟙 (P.obj A.endpoint) ≫ P.map f.val ≫ 𝟙 (P.obj B.endpoint)
  simp only [Category.comp_id, Category.id_comp]

private theorem strictLift_id (P : X ⥤ X) (p : P = 𝟭 X) (e : P ⋙ L = L) :
    strictLift (M := M) P e = 𝟭 _ := by
  subst P
  rfl

private theorem strictLift_comp (P : Y ⥤ X) (Q : Z ⥤ Y) (G : Z ⥤ X)
    (p : Q ⋙ P = G) (e : P ⋙ L = R) (d : Q ⋙ R = S) (c : G ⋙ L = S) :
    strictLift (M := M) Q d ⋙ strictLift P e = strictLift G c := by
  subst G
  subst R
  subst S
  rfl

end ReferenceLifts

/-- The native contravariant Law-model functors at fixed coefficients and
the commuting triangles to their common retained Law-model category. -/
structure NativeTheoryPullbacks (J : Type j) [Category.{jh} J] (K : Type q) [Category.{qh} K] where
  fiber : J → Cat.{h,m}
  pull {a b : J} (f : a ⟶ b) : fiber b ⥤ fiber a
  pull_id (a : J) : pull (𝟙 a) = 𝟭 _
  pull_comp {a b c : J} (f : a ⟶ b) (g : b ⟶ c) : pull g ⋙ pull f = pull (f ≫ g)
  reduct (a : J) : fiber a ⥤ K
  triangle {a b : J} (f : a ⟶ b) : pull f ⋙ reduct a = reduct b

namespace NativeTheoryPullbacks

variable {J : Type j} [Category.{jh} J] {K : Type q} [Category.{qh} K]
variable (D : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K) (M : K)

/-- The actual referenced models, each carrying its own reference to the fixed model. -/
abbrev Models (a : J) := ReferencedPrimitiveModel (D.reduct a) M

/-- The native Law-model pullback with the reference identified by the
commuting triangle. -/
abbrev refPull {a b : J} (f : a ⟶ b) : D.Models M b ⥤ D.Models M a :=
  referencedPullback (eqToIso (D.triangle f)) M

/-- The strict theory functor on the actual referenced model categories. -/
def theoryFunctor : Jᵒᵖ ⥤ Cat.{h,max m qh} where
  obj a := Cat.of (D.Models M a.unop)
  map f := (D.refPull M f.unop).toCatHom
  map_id a := by
    apply congrArg Functor.toCatHom
    change ReferencedPrimitiveModel.lift (D.pull (𝟙 a.unop)) (eqToIso (D.triangle (𝟙 a.unop))) M = 𝟭 _
    rw [← strictLift_eq]
    exact strictLift_id _ (D.pull_id a.unop) _
  map_comp f g := by
    apply congrArg Functor.toCatHom
    change D.refPull M (g.unop ≫ f.unop) = D.refPull M f.unop ⋙ D.refPull M g.unop
    unfold refPull referencedPullback
    rw [← strictLift_eq, ← strictLift_eq, ← strictLift_eq]
    exact (strictLift_comp _ _ _ (D.pull_comp g.unop f.unop) _ _ _).symm

/-- The coherent theory action is obtained from the strict actual pullback functor. -/
def semantics : TheorySemantics.{j,jh,max m qh,h} J :=
  (D.theoryFunctor M).toPseudoFunctor'

/-- The actual unit on a model is the inverse of identity-functor equality transport. -/
theorem unit_app (a : J) (A : D.Models M a) :
    ((D.semantics M).mapId (.mk (Opposite.op a))).inv.toNatTrans.app A =
      eqToHom (congrArg (fun P : Cat.of (D.Models M a) ⟶ Cat.of (D.Models M a) => P.toFunctor.obj A)
        ((D.theoryFunctor M).map_id (Opposite.op a)).symm) := by
  simp only [semantics, Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]

/-- The actual composition comparison on models is the inverse of
composition-functor equality transport. -/
theorem compositor_app {a b c : J} (f : a ⟶ b) (g : b ⟶ c) (B : D.Models M c) :
    ((D.semantics M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app B =
      eqToHom (congrArg (fun P : Cat.of (D.Models M c) ⟶ Cat.of (D.Models M a) => P.toFunctor.obj B)
        ((D.theoryFunctor M).map_comp g.op f.op).symm) := by
  simp only [semantics, Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]

/-- The actual carrier action of the native representatives. The properties
on dependent sorts are derived from the quotient interpretation in each mode. -/
structure CarrierAction (C : Type v) [Category.{vh} C] where
  SortType (a : J) : Type s
  carriers (a : J) : D.fiber a ⥤ (SortType a → C)
  faithful (a : J) : (carriers a).Faithful
  onSort {a b : J} (f : a ⟶ b) : SortType a → SortType b
  retains {a b : J} (f : a ⟶ b) :
    PrimitiveDirectRestriction.Retains (carriers b) (carriers a) (D.pull f) (onSort f)
  unitSort (a : J) (s : SortType a) : onSort (𝟙 a) s = s
  compSort {a b c : J} (f : a ⟶ b) (g : b ⟶ c) (s : SortType a) :
    onSort (f ≫ g) s = onSort g (onSort f s)

namespace CarrierAction

variable {D M} {C : Type v} [Category.{vh} C] (V : D.CarrierAction C)

/-- The complete raw family has the written target carrier at each source sort. -/
abbrev Raw {a b : J} (f : a ⟶ b) (A : D.Models M a) (B : D.Models M b) :=
  ∀ s, (V.carriers a).obj A.endpoint s ⟶ (V.carriers b).obj B.endpoint (V.onSort f s)

/-- Read the model map directly on the reindexed carriers of the target. -/
def component {a b : J} (f : a ⟶ b) {A : D.Models M a} {B : D.Models M b}
    (k : A ⟶ (D.refPull M f).obj B) : V.Raw f A B :=
  fun s => (V.carriers a).map k.val s ≫ eqToHom ((V.retains f).carrier B.endpoint s)

private theorem carried_eqToHom {a : J} {A B : D.Models M a} (e : A = B) (s : V.SortType a) :
    (V.carriers a).map (eqToHom e).val s =
      eqToHom (congrArg (fun X : D.Models M a => (V.carriers a).obj X.endpoint s) e) := by
  cases e
  change (V.carriers a).map (𝟙 A.endpoint) s = 𝟙 ((V.carriers a).obj A.endpoint s)
  exact congrFun ((V.carriers a).map_id A.endpoint) s

/-- The raw original identity is the identity map with the sort transport
forced by equivalence with the written identity interpretation. -/
theorem unit_component (a : J) (A : D.Models M a) (s : V.SortType a) :
    V.component (𝟙 a) (B := A) (((D.semantics M).mapId (.mk (Opposite.op a))).inv.toNatTrans.app A) s =
      eqToHom (congrArg ((V.carriers a).obj A.endpoint) (V.unitSort a s).symm) := by
  unfold component
  rw [D.unit_app, V.carried_eqToHom, eqToHom_trans]

/-- The raw composite evaluates the first original carrier map, the second
at the reindexed sort, and the sort transport of the written composite. -/
def composeRaw {a b c : J} (f : a ⟶ b) (g : b ⟶ c)
    {A : D.Models M a} {B : D.Models M b} {E : D.Models M c}
    (x : V.Raw f A B) (y : V.Raw g B E) : V.Raw (f ≫ g) A E :=
  fun s => x s ≫ y (V.onSort f s) ≫
    eqToHom (congrArg ((V.carriers c).obj E.endpoint) (V.compSort f g s).symm)

/-- Composition in the native action reads as raw composition on all source
carriers, with the genuine compositor acting by the forced transport. -/
theorem component_comp {a b c : J} (f : a ⟶ b) (g : b ⟶ c)
    {A : D.Models M a} {B : D.Models M b} {E : D.Models M c}
    (x : A ⟶ (D.refPull M f).obj B) (y : B ⟶ (D.refPull M g).obj E)
    (s : V.SortType a) :
    V.component (f ≫ g) (B := E)
      (x ≫ (D.refPull M f).map y ≫
        ((D.semantics M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app E) s =
      V.composeRaw f g (V.component f x) (V.component g y) s := by
  let κ := ((D.semantics M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app E
  let Y := (D.refPull M g).obj E
  let after := congrArg ((V.carriers c).obj E.endpoint) (V.compSort f g s).symm
  have tail :
      (V.carriers a).map κ.val s ≫ eqToHom ((V.retains (f ≫ g)).carrier E.endpoint s) =
        eqToHom ((V.retains f).carrier Y.endpoint s) ≫
          eqToHom ((V.retains g).carrier E.endpoint (V.onSort f s)) ≫ eqToHom after := by
    dsimp only [κ]
    rw [D.compositor_app, V.carried_eqToHom]
    simp only [eqToHom_trans]
  unfold component composeRaw
  change (V.carriers a).map (x.val ≫ (D.pull f).map y.val ≫ κ.val) s ≫ _ = _
  rw [Functor.map_comp, Functor.map_comp]
  change ((V.carriers a).map x.val s ≫ (V.carriers a).map ((D.pull f).map y.val) s ≫
    (V.carriers a).map κ.val s) ≫ _ = _
  simp only [Category.assoc]
  rw [tail, ← Category.assoc ((V.carriers a).map ((D.pull f).map y.val) s),
    (V.retains f).map_carrier y.val s]
  simp only [Category.assoc]

/-- Equality of reindexed state maps after a theory equality is detected on
every original carrier. -/
theorem state_iff {a b : J} {f g : a ⟶ b} (same : f = g)
    {A : D.Models M a} {B : D.Models M b}
    (x : A ⟶ (D.refPull M f).obj B) (y : A ⟶ (D.refPull M g).obj B) :
    x = y ≫ eqToHom (congrArg (fun p => (D.refPull M p).obj B) same.symm) ↔
      ∀ s, V.component f x s = V.component g y s ≫
        eqToHom (congrArg (fun p => (V.carriers b).obj B.endpoint (V.onSort p s)) same.symm) := by
  subst g
  simp only [eqToHom_refl, Category.comp_id]
  constructor
  · rintro rfl s
    rfl
  · intro all
    apply Subtype.ext
    letI := V.faithful a
    apply (V.carriers a).map_injective
    funext s
    exact (cancel_mono (eqToHom ((V.retains f).carrier B.endpoint s))).mp (all s)

/-- A total commuting square is precisely its theory equation together with
the two raw carrier composites, after transport along that theory equation. -/
theorem square_iff {A B A' B' : TotalCategory (D.semantics M)}
    (x : A ⟶ B) (y : A' ⟶ B') (l : A ⟶ A') (r : B ⟶ B') :
    x ≫ r = l ≫ y ↔
      ∃ same : x.base ≫ r.base = l.base ≫ y.base, ∀ s,
        V.composeRaw x.base r.base (V.component x.base x.fiber) (V.component r.base r.fiber) s =
          V.composeRaw l.base y.base (V.component l.base l.fiber) (V.component y.base y.fiber) s ≫
            eqToHom (congrArg (fun p => (V.carriers B'.base).obj B'.fiber.endpoint
              (V.onSort p s)) same.symm) := by
  rw [Pseudofunctor.CoGrothendieck.Hom.ext_iff]
  apply exists_congr
  intro same
  rw [V.state_iff same]
  change (∀ s, V.component (x.base ≫ r.base) (B := B'.fiber)
    (x.fiber ≫ (D.refPull M x.base).map r.fiber ≫
      ((D.semantics M).mapComp r.base.op.toLoc x.base.op.toLoc).inv.toNatTrans.app B'.fiber) s =
    V.component (l.base ≫ y.base) (B := B'.fiber)
      (l.fiber ≫ (D.refPull M l.base).map y.fiber ≫
        ((D.semantics M).mapComp y.base.op.toLoc l.base.op.toLoc).inv.toNatTrans.app B'.fiber) s ≫
      eqToHom _) ↔ _
  simp only [V.component_comp]

end CarrierAction
end NativeTheoryPullbacks
end SHIGURE.SemanticChanges.OriginalPartII
