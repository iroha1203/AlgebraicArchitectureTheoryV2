import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory

/-! # Typed data readouts for the existing total-state composition law

The category and semantics stay variable while these lemmas normalize native
Hom data, constructor projections and compositor components. The completed
total-state composition theorem supplies the equation used by the native examples.
-/

universe u v w z
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.MixedExamples
open CategoryTheory

/-- Give the unchanged native morphism the bundled native Hom type before any concrete application. -/
def bundledHom {D : Type 1} [Category.{0} D] {A B : D} (f : A ⟶ B) :
    @Quiver.Hom ((Cat.of D) : Type 1) (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B := f

/-- Normalize three bundled native factors while the underlying category is still a variable. -/
theorem bundled_comp_three {D : Type 1} [Category.{0} D] {A B X Y : D}
    (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ Y) :
    @Eq (A ⟶ Y)
      (@CategoryStruct.comp ((Cat.of D) : Type 1) (Cat.str (Cat.of D)).toCategoryStruct A B Y
        (bundledHom f)
        (@CategoryStruct.comp ((Cat.of D) : Type 1) (Cat.str (Cat.of D)).toCategoryStruct
          B X Y (bundledHom g) (bundledHom h)))
      (f ≫ g ≫ h) := rfl

/-- Retain the native Hom data identity as a proof before supplying concrete models. -/
theorem bundledHom_eq {D : Type 1} [Category.{0} D] {A B : D} (f : A ⟶ B) :
    bundledHom f = f := rfl

/-- Return bundled native Hom data to its original category while that category is variable. -/
def unbundledHom {D : Type 1} [Category.{0} D] {A B : D}
    (f : @Quiver.Hom ((Cat.of D) : Type 1)
      (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B) : A ⟶ B := f

/-- Apply the original-Hom data function to an equality while the native category is still a variable. -/
theorem unbundled_eq {D : Type 1} [Category.{0} D] {A B : D}
    {f g : @Quiver.Hom ((Cat.of D) : Type 1)
      (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B} (same : f = g) :
    @Eq (A ⟶ B) f g :=
  congrArg (fun h : @Quiver.Hom ((Cat.of D) : Type 1)
      (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B =>
    unbundledHom (D := D) (A := A) (B := B) h) same

/-- Return the bundled-Hom data identity as an opaque equality in the original category. -/
theorem unbundledHom_eq {D : Type 1} [Category.{0} D] {A B : D}
    (f : @Quiver.Hom ((Cat.of D) : Type 1)
      (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B) :
    @Eq (A ⟶ B) (unbundledHom (D := D) (A := A) (B := B) f) f := rfl

/-- Normalize the constructed composite-state Hom before any concrete semantics is supplied. -/
def constructedState {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (A : F.obj ⟨Opposite.op i⟩) (B : F.obj ⟨Opposite.op j⟩) (C : F.obj ⟨Opposite.op k⟩)
    (H : A ⟶ (F.map uMap.op.toLoc).toFunctor.obj B)
    (K : B ⟶ (F.map vMap.op.toLoc).toFunctor.obj C) :
    @Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
      (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
      A ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C) :=
  ((@CategoryStruct.comp (TotalCategory F)
    (Pseudofunctor.CoGrothendieck.categoryStruct (F := F))
    (⟨i, A⟩ : TotalCategory F) (⟨j, B⟩ : TotalCategory F) (⟨k, C⟩ : TotalCategory F)
    (⟨uMap, H⟩ : (⟨i, A⟩ : TotalCategory F) ⟶ (⟨j, B⟩ : TotalCategory F))
    (⟨vMap, K⟩ : (⟨j, B⟩ : TotalCategory F) ⟶ (⟨k, C⟩ : TotalCategory F))).fiber)

/-- Fix the raw actual compositor at nested source endpoints while the semantics is still a variable. -/
def rawCompositorState {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (C : F.obj ⟨Opposite.op k⟩) :
    @Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
      (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
      ((F.map uMap.op.toLoc).toFunctor.obj ((F.map vMap.op.toLoc).toFunctor.obj C))
      ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C) :=
  (@Cat.Hom₂.toNatTrans (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op i⟩)
    (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op j⟩) (F.obj ⟨Opposite.op i⟩)
      (F.map vMap.op.toLoc) (F.map uMap.op.toLoc))
    (F.map (uMap ≫ vMap).op.toLoc)
    (F.mapComp vMap.op.toLoc uMap.op.toLoc).inv).app C

/-- Retag a map and its value at the bundled native category while all category data is variable. -/
theorem bundledHom_heq {T : Type} {D : Type 1} [Category.{0} D]
    {x : T} {A B : D} {f : A ⟶ B} (same : HEq x f) :
    @HEq T x
      (@Quiver.Hom ((Cat.of D) : Type 1) (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B)
      (bundledHom f) := same

/-- Equal bundled categories transport a three-factor composite without reducing the category data. -/
theorem comp_three_heq {C D : Cat.{0,1}} (same : C = D)
    {A B X Y : C} {A' B' X' Y' : D}
    {f : A ⟶ B} {g : B ⟶ X} {h : X ⟶ Y}
    {f' : A' ⟶ B'} {g' : B' ⟶ X'} {h' : X' ⟶ Y'}
    (hA : HEq A A') (hB : HEq B B') (hX : HEq X X') (hY : HEq Y Y')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') :
    HEq (f ≫ g ≫ h) (f' ≫ g' ≫ h') := by
  cases same
  cases hA
  cases hB
  cases hX
  cases hY
  cases hf
  cases hg
  cases hh
  exact HEq.rfl

/-- Retain a native object HEq while exposing the exact bundled native carrier head. -/
theorem bundledObject_heq {T : Sort _} {D : Type 1} [Category.{0} D]
    {x : T} {y : D} (whole : HEq x y) : @HEq T x ((Cat.of D) : Type 1) y := whole

/-- Read a whole Cat 2-cell HEq at corresponding objects while keeping all data equalities opaque. -/
theorem cell_app_heq {C D C' D' : Cat.{0,1}}
    (sameC : C = C') (sameD : D = D')
    {L M : C ⟶ D} {L' M' : C' ⟶ D'}
    (sameL : HEq L L') (sameM : HEq M M')
    {a : L ⟶ M} {b : L' ⟶ M'} (sameCell : HEq a b)
    {X : C} {Y : C'} (sameX : HEq X Y) :
    HEq (a.toNatTrans.app X) (b.toNatTrans.app Y) := by
  cases sameC
  cases sameD
  cases sameL
  cases sameM
  cases sameCell
  cases sameX
  exact HEq.rfl

/-- Preserve the native-category data return as an opaque HEq before supplying concrete models. -/
theorem unbundledHom_heq {D : Type 1} [Category.{0} D] {A B : D}
    (f : @Quiver.Hom ((Cat.of D) : Type 1)
      (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B) :
    @HEq (@Quiver.Hom ((Cat.of D) : Type 1)
      (Cat.str (Cat.of D)).toCategoryStruct.toQuiver A B) f
      (A ⟶ B) (unbundledHom f) := HEq.rfl

/-- Retain the generic endpoint normalization as an opaque whole-map HEq. -/
theorem rawCompositorState_heq {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (C : F.obj ⟨Opposite.op k⟩) :
    @HEq (@Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
      (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
      ((F.map uMap.op.toLoc).toFunctor.obj ((F.map vMap.op.toLoc).toFunctor.obj C))
      ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C))
      (rawCompositorState F uMap vMap C)
      (@Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
        (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
        ((@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
          (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op j⟩) (F.obj ⟨Opposite.op i⟩)
          (F.map vMap.op.toLoc) (F.map uMap.op.toLoc)).toFunctor.obj C)
        ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C))
      ((@Cat.Hom₂.toNatTrans (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op i⟩)
        (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
          (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op j⟩) (F.obj ⟨Opposite.op i⟩)
          (F.map vMap.op.toLoc) (F.map uMap.op.toLoc))
        (F.map (uMap ≫ vMap).op.toLoc)
        (F.mapComp vMap.op.toLoc uMap.op.toLoc).inv).app C) := HEq.rfl

/-- Read the completed general composition theorem at original arrow and object data,
with constructor projections eliminated and the raw composite target fixed before specialization. -/
theorem constructed_totalState_comp {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (A : F.obj ⟨Opposite.op i⟩) (B : F.obj ⟨Opposite.op j⟩) (C : F.obj ⟨Opposite.op k⟩)
    (H : A ⟶ (F.map uMap.op.toLoc).toFunctor.obj B)
    (K : B ⟶ (F.map vMap.op.toLoc).toFunctor.obj C) :
    @Eq (@Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
      (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
      A ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C))
      ((@CategoryStruct.comp (TotalCategory F)
        (Pseudofunctor.CoGrothendieck.categoryStruct (F := F))
        (⟨i, A⟩ : TotalCategory F) (⟨j, B⟩ : TotalCategory F) (⟨k, C⟩ : TotalCategory F)
        (⟨uMap, H⟩ : (⟨i, A⟩ : TotalCategory F) ⟶ (⟨j, B⟩ : TotalCategory F))
        (⟨vMap, K⟩ : (⟨j, B⟩ : TotalCategory F) ⟶ (⟨k, C⟩ : TotalCategory F))).fiber)
      (@CategoryStruct.comp ((F.obj ⟨Opposite.op i⟩) : Type w)
        (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct
        A ((F.map uMap.op.toLoc).toFunctor.obj B)
        ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C) H
        (@CategoryStruct.comp ((F.obj ⟨Opposite.op i⟩) : Type w)
          (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct
          ((F.map uMap.op.toLoc).toFunctor.obj B)
          ((F.map uMap.op.toLoc).toFunctor.obj ((F.map vMap.op.toLoc).toFunctor.obj C))
          ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C)
          ((F.map uMap.op.toLoc).toFunctor.map K)
          ((@Cat.Hom₂.toNatTrans (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op i⟩)
          (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      (F.obj ⟨Opposite.op k⟩) (F.obj ⟨Opposite.op j⟩) (F.obj ⟨Opposite.op i⟩)
      (F.map vMap.op.toLoc) (F.map uMap.op.toLoc)) (F.map (uMap ≫ vMap).op.toLoc)
          (F.mapComp vMap.op.toLoc uMap.op.toLoc).inv).app C))) := by
  simpa only [totalState] using
    totalState_comp F
      (A := (⟨i, A⟩ : TotalCategory F)) (B := (⟨j, B⟩ : TotalCategory F))
      (E := (⟨k, C⟩ : TotalCategory F))
      (⟨uMap, H⟩ : (⟨i, A⟩ : TotalCategory F) ⟶ (⟨j, B⟩ : TotalCategory F))
      (⟨vMap, K⟩ : (⟨j, B⟩ : TotalCategory F) ⟶ (⟨k, C⟩ : TotalCategory F))

/-- Consume the completed composition theorem with all endpoint metadata normalized generically. -/
theorem constructedState_comp {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (A : F.obj ⟨Opposite.op i⟩) (B : F.obj ⟨Opposite.op j⟩) (C : F.obj ⟨Opposite.op k⟩)
    (H : A ⟶ (F.map uMap.op.toLoc).toFunctor.obj B)
    (K : B ⟶ (F.map vMap.op.toLoc).toFunctor.obj C) :
    @Eq (@Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
      (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
      A ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C))
      (constructedState F uMap vMap A B C H K)
      (@CategoryStruct.comp ((F.obj ⟨Opposite.op i⟩) : Type w)
        (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct
        A ((F.map uMap.op.toLoc).toFunctor.obj B)
        ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C) H
        (@CategoryStruct.comp ((F.obj ⟨Opposite.op i⟩) : Type w)
          (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct
          ((F.map uMap.op.toLoc).toFunctor.obj B)
          ((F.map uMap.op.toLoc).toFunctor.obj ((F.map vMap.op.toLoc).toFunctor.obj C))
          ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C)
          ((F.map uMap.op.toLoc).toFunctor.map K)
          (rawCompositorState F uMap vMap C))) :=
  constructed_totalState_comp F uMap vMap A B C H K

/-- Transport an equality across two HEqs while both carrier sorts are variables. -/
theorem eq_of_three_heq {α β : Sort u} {a a' : α} {b b' : β}
    (bridge : HEq a b) (whole : a = a') (factors : HEq a' b') : b = b' :=
  eq_of_heq (bridge.symm.trans ((heq_of_eq whole).trans factors))

/-- Keep the data-to-raw-field identity opaque while the whole semantics is a variable. -/
theorem constructedState_eq {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (A : F.obj ⟨Opposite.op i⟩) (B : F.obj ⟨Opposite.op j⟩) (C : F.obj ⟨Opposite.op k⟩)
    (H : A ⟶ (F.map uMap.op.toLoc).toFunctor.obj B)
    (K : B ⟶ (F.map vMap.op.toLoc).toFunctor.obj C) :
    @Eq (@Quiver.Hom ((F.obj ⟨Opposite.op i⟩) : Type w)
      (Cat.str (F.obj ⟨Opposite.op i⟩)).toCategoryStruct.toQuiver
      A ((F.map (uMap ≫ vMap).op.toLoc).toFunctor.obj C))
      (constructedState F uMap vMap A B C H K)
      ((@CategoryStruct.comp (TotalCategory F)
    (Pseudofunctor.CoGrothendieck.categoryStruct (F := F))
    (⟨i, A⟩ : TotalCategory F) (⟨j, B⟩ : TotalCategory F) (⟨k, C⟩ : TotalCategory F)
    (⟨uMap, H⟩ : (⟨i, A⟩ : TotalCategory F) ⟶ (⟨j, B⟩ : TotalCategory F))
    (⟨vMap, K⟩ : (⟨j, B⟩ : TotalCategory F) ⟶ (⟨k, C⟩ : TotalCategory F))).fiber) := rfl

/-- Change the two original input values before specialization, retaining their proof arguments. -/
theorem constructedState_congr {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {i j k : J} (uMap : i ⟶ j) (vMap : j ⟶ k)
    (A : F.obj ⟨Opposite.op i⟩) (B : F.obj ⟨Opposite.op j⟩) (C : F.obj ⟨Opposite.op k⟩)
    (H H' : A ⟶ (F.map uMap.op.toLoc).toFunctor.obj B)
    (K K' : B ⟶ (F.map vMap.op.toLoc).toFunctor.obj C)
    (first : H = H') (second : K = K') :
    constructedState F uMap vMap A B C H K =
      constructedState F uMap vMap A B C H' K' :=
  congrArg₂ (fun h k => constructedState F uMap vMap A B C h k) first second

/-- Read equality transport in Cat before supplying any concrete model category. -/
theorem eqToHom_functor_app {C D : Type 1}
    [Category.{0} C] [Category.{0} D] (F G : C ⥤ D) (same : F = G) (X : C) :
    (eqToHom (Cat.ext same) : F.toCatHom ⟶ G.toCatHom).toNatTrans.app X =
      eqToHom (Functor.congr_obj same X) := by
  cases same
  rfl

end SHIGURE.SemanticChanges.TensorTheory.MixedExamples
