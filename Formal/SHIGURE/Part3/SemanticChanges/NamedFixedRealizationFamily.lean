import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Realization families with a specified common primitive reduct

The permitted theories form a diagram under the common fixed theory K.
The reference is an object of its actual realization category, including
all primitive values and domains. Objects carry isomorphisms from their
reducts to the reference, and morphisms must preserve those identifications.

## Implementation notes

Definition 2.2 fixes a structure on a closed subsignature and requires state maps
to act by the identity on its sorts. At each coefficient of Setting 7.1 the reference
here interprets the common theory, including its operations and domains. The chosen
isomorphism from each endpoint reduct to the reference gives coordinates in which
its restricted state map must be the identity. Two different identifications can
therefore impose different conditions on a state map. Pullback composes the identification with the
theory compositor, and scalar extension uses the interchange and the reference's
coefficient comparison. Literal equality of the reduct and the reference would
require choices of representatives for which these transports are strict.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe b bh j jh i ih c ch
noncomputable section
namespace SHIGURE.SemanticChanges.NamedFixed

variable {B : Type b} [Category.{bh} B] {J : Type j} [Category.{jh} J]
variable (P : CoefficientTheoryFamily.{b,j,bh,jh,ch,c} B J) (K : J)

/-- The specified reference at every coefficient, with its actual scalar
identifications, including the unit and tower comparisons of the realization. -/
structure Reference where
  obj (b : B) : P.fiber b K
  change {b c : B} (f : b ⟶ c) : (P.coefficientChange f K).obj (obj b) ≅ obj c
  unit (b : B) : (change (𝟙 b)).hom = (P.coefficientUnit b K).hom.app (obj b)
  comp {b c d : B} (f : b ⟶ c) (g : c ⟶ d) :
    (P.coefficientChange g K).map (change f).hom ≫ (change g).hom =
      (P.coefficientComposition f g K).hom.app (obj b) ≫ (change (f ≫ g)).hom

/-- Evaluation of an equality of coefficient transformations at a theory. -/
private theorem modification_transport {F G : TheorySemantics J} {a b : F ⟶ G}
    (h : a = b) (x : LocallyDiscrete Jᵒᵖ) :
    (eqToHom h).as.app x = eqToHom (congrArg (fun k : F ⟶ G => k.app x) h) := by
  cases h
  rfl

/-- An equality between coefficient arrows induces ordinary equality transport in each fiber. -/
private theorem coefficient_cell {b c : B} {f g : (.mk b : LocallyDiscrete B) ⟶ .mk c}
    (t : f ⟶ g) (A : P.fiber b K) :
    ((P.map₂ t).as.app (.mk (Opposite.op K))).toNatTrans.app A =
      eqToHom (congrArg (fun h => ((P.map h).app (.mk (Opposite.op K))).toFunctor.obj A)
        (LocallyDiscrete.eq_of_hom t)) := by
  rw [show t = eqToHom (LocallyDiscrete.eq_of_hom t) from Subsingleton.elim _ _,
    P.toPrelaxFunctor.map₂_eqToHom, modification_transport, Cat.eqToHom_app]

/-- Evaluating the coefficient associativity law yields the tower identity on models. -/
private theorem coefficient_tower {a b c d : B} (e : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d)
    (A : P.fiber a K) :
    (P.coefficientChange g K).map ((P.coefficientComposition e f K).hom.app A) ≫
      (P.coefficientComposition (e ≫ f) g K).hom.app A =
    (P.coefficientComposition f g K).hom.app ((P.coefficientChange e K).obj A) ≫
      (P.coefficientComposition e (f ≫ g) K).hom.app A ≫
      eqToHom (congrArg (fun t => (P.coefficientChange t K).obj A) (Category.assoc e f g).symm) := by
  simpa [CoefficientTheoryFamily.coefficientChange, CoefficientTheoryFamily.coefficientComposition,
    CoefficientTheoryFamily.modificationAt, coefficient_cell, Category.assoc] using
    congrArg (fun t => (t.as.app (.mk (Opposite.op K))).toNatTrans.app A)
      (P.mapComp_assoc_left_inv e.toLoc f.toLoc g.toLoc)

/-- Replacing the middle leg of the coefficient cone respects the tower comparison. -/
private theorem coefficient_tower_cone {a b c d : B} (e : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d)
    (k : a ⟶ c) (l : a ⟶ d) (p : e ≫ f = k) (q : k ≫ g = l) (r : e ≫ (f ≫ g) = l)
    (A : P.fiber a K) :
    (P.coefficientChange g K).map ((P.coefficientComposition e f K).hom.app A ≫
      eqToHom (congrArg (fun t => (P.coefficientChange t K).obj A) p)) ≫
      (P.coefficientComposition k g K).hom.app A ≫
      eqToHom (congrArg (fun t => (P.coefficientChange t K).obj A) q) =
    (P.coefficientComposition f g K).hom.app ((P.coefficientChange e K).obj A) ≫
      (P.coefficientComposition e (f ≫ g) K).hom.app A ≫
      eqToHom (congrArg (fun t => (P.coefficientChange t K).obj A) r) := by
  subst k
  subst l
  simpa [Category.assoc] using congrArg
    (fun k => k ≫ eqToHom (congrArg (fun t => (P.coefficientChange t K).obj A)
      (Category.assoc e f g))) (coefficient_tower P K e f g A)

/-- Scalar extension of a single specified reference along a chosen base
cone, as for algebras over their ground ring. -/
def referenceFromBase (b₀ : B) (A : P.fiber b₀ K)
    (base : (Functor.const B).obj b₀ ⟶ 𝟭 B) : Reference P K where
  obj b := (P.coefficientChange (base.app b) K).obj A
  change {b c} f := (P.coefficientComposition (base.app b) f K).app A ≪≫ eqToIso (by
    have triangle : base.app b ≫ f = base.app c := by simpa using (base.naturality f).symm
    exact congrArg (fun h => (P.coefficientChange h K).obj A) triangle)
  unit b := by
    simp [CoefficientTheoryFamily.coefficientComposition, CoefficientTheoryFamily.modificationAt,
      Pseudofunctor.mapComp_id_right_inv, coefficient_cell, CoefficientTheoryFamily.coefficientUnit,
      CoefficientTheoryFamily.coefficientChange, Category.assoc]
  comp {b c d} f g := coefficient_tower_cone P K (base.app b) f g (base.app c) (base.app d)
    (by simpa using (base.naturality f).symm) (by simpa using (base.naturality g).symm)
    (by simpa using (base.naturality (f ≫ g)).symm) A

variable {I : Type i} [Category.{ih} I] {K : J} (T : I ⥤ Under K) (V : Reference P K)

/-- The target theory named at an interpretation index. -/
abbrev label (x : I) := (T.obj x).right
/-- The chosen inclusion of the common theory at an index. -/
abbrev inclusion (x : I) := (T.obj x).hom
/-- The theory arrow underlying an indexed interpretation. -/
abbrev translation {x y : I} (f : x ⟶ y) := (T.map f).right

/-- The named interpretations commute with the common inclusions. -/
theorem triangle {x y : I} (f : x ⟶ y) : inclusion T x ≫ translation T f = inclusion T y :=
  Under.w (T.map f)

/-- The original interpretation index acts on the common reduct by the
specified composition comparison followed by the named-theory triangle. -/
def compareReduct (b : B) {x y : I} (f : x ⟶ y) :
    P.theoryPullback b (translation T f) ⋙ P.theoryPullback b (inclusion T x) ≅
      P.theoryPullback b (inclusion T y) :=
  P.theoryComposition b (inclusion T x) (translation T f) ≪≫
    eqToIso (congrArg (P.theoryPullback b) (triangle T f))

/-- A realization equipped with its identification on the full common reduct. -/
structure Model (b : B) (x : I) where
  model : P.fiber b (label T x)
  fixed : (P.theoryPullback b (inclusion T x)).obj model ≅ V.obj b

/-- The comparison must preserve the actual reference identification. -/
def Fixes {b : B} {x : I} (A C : Model P T V b x) (h : A.model ⟶ C.model) : Prop :=
  (P.theoryPullback b (inclusion T x)).map h ≫ C.fixed.hom = A.fixed.hom

/-- Composition in the fixed family retains every reference-preserving state map. -/
instance modelCategory (b : B) (x : I) : Category (Model P T V b x) where
  Hom A C := {h : A.model ⟶ C.model // Fixes P T V A C h}
  id A := ⟨𝟙 A.model, by simp [Fixes]⟩
  comp f g := ⟨f.val ≫ g.val, by
    unfold Fixes
    rw [Functor.map_comp, Category.assoc, g.property]
    exact f.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Lift a semantic isomorphism whose forward map preserves the chosen identification. -/
def modelIso {b : B} {x : I} {A C : Model P T V b x}
    (e : A.model ≅ C.model) (h : Fixes P T V A C e.hom) : A ≅ C where
  hom := ⟨e.hom,h⟩
  inv := ⟨e.inv, by
    change _ ≫ A.fixed.hom = C.fixed.hom
    rw [← h, ← Category.assoc, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- All preserving arrows pull back. The fixed identification is composed
with κ on the common theory and the under-category equation. -/
def pullback (b : B) {x y : I} (f : x ⟶ y) : Model P T V b y ⥤ Model P T V b x where
  obj A := ⟨(P.theoryPullback b (translation T f)).obj A.model,
    (compareReduct P T b f).app A.model ≪≫ A.fixed⟩
  map {A C} h := ⟨(P.theoryPullback b (translation T f)).map h.val, by
    change _ ≫ (compareReduct P T b f).hom.app C.model ≫ C.fixed.hom = _
    rw [← Category.assoc, ← Functor.comp_map, (compareReduct P T b f).hom.naturality,
      Category.assoc, h.property]
    rfl⟩
  map_id A := Subtype.ext (CategoryTheory.Functor.map_id _ _)
  map_comp h k := Subtype.ext (Functor.map_comp _ _ _)

/-- The named interpretation at an identity index is the identity theory arrow. -/
theorem translation_id (x : I) : translation T (𝟙 x) = 𝟙 (label T x) := congrArg (fun h => h.right) (T.map_id x)
/-- Composition of indices acts by composition of the named theory interpretations. -/
theorem translation_comp {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    translation T (f ≫ g) = translation T f ≫ translation T g := congrArg (fun h => h.right) (T.map_comp f g)

/-- Restrict the underlying theory pseudofunctor along the named diagram. -/
private def underlying (b : B) : TheorySemantics I :=
  (T ⋙ Under.forget K).op.toPseudoFunctor.comp (P.obj (.mk b))

/-- Equality of objects in a fixed fiber induces equality transport on their models. -/
@[simp] private theorem model_transport {b : B} {x : I} {A C : Model P T V b x}
    (h : A = C) : (eqToHom h : A ⟶ C).val = eqToHom (congrArg Model.model h) := by
  cases h
  rfl

/-- On models the reindexed unitor first identifies the translated identity. -/
private theorem underlying_unit (b : B) (x : I) (A : P.fiber b (label T x)) :
    ((underlying P T b).mapId (.mk (Opposite.op x))).hom.toNatTrans.app A =
      eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A) (translation_id T x)) ≫
        (P.theoryUnit b (label T x)).inv.app A := by
  simp [underlying, Pseudofunctor.comp, CoefficientTheoryFamily.theoryUnit]

/-- The reindexed unitor evaluated at any object of the locally discrete index. -/
private theorem underlying_unit_at (b : B) (x : LocallyDiscrete Iᵒᵖ)
    (A : P.fiber b (label T x.as.unop)) :
    ((underlying P T b).mapId x).hom.toNatTrans.app A =
      eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A) (translation_id T x.as.unop)) ≫
        (P.theoryUnit b (label T x.as.unop)).inv.app A :=
  underlying_unit P T b x.as.unop A

/-- On models the reindexed compositor first identifies the composite translation. -/
private theorem underlying_comp (b : B) {x y z : I} (f : x ⟶ y) (g : y ⟶ z)
    (A : P.fiber b (label T z)) :
    ((underlying P T b).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app A =
      eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A) (translation_comp T f g)) ≫
        (P.theoryComposition b (translation T f) (translation T g)).inv.app A := by
  simp [underlying, Pseudofunctor.comp, CoefficientTheoryFamily.theoryComposition]

/-- The reindexed compositor evaluated on arbitrary arrows of the opposite index. -/
private theorem underlying_comp_op (b : B) {x y z : Iᵒᵖ} (u : x ⟶ y) (v : y ⟶ z)
    (A : P.fiber b (label T x.unop)) :
    ((underlying P T b).mapComp u.toLoc v.toLoc).hom.toNatTrans.app A =
      eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A)
        (translation_comp T v.unop u.unop)) ≫
      (P.theoryComposition b (translation T v.unop) (translation T u.unop)).inv.app A :=
  underlying_comp P T b v.unop u.unop A

/-- The right unit triangle preserves the chosen identification of the common theory. -/
private theorem fixes_unit_core (b : B) {k x : J} (i : k ⟶ x) (t : x ⟶ x)
    (h : t = 𝟙 x) (w : i ≫ t = i) (A : P.fiber b x) :
    (P.theoryPullback b i).map
      (eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) h) ≫
        (P.theoryUnit b x).inv.app A) =
      (P.theoryComposition b i t).hom.app A ≫
        eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) w) := by
  subst t
  simp only [eqToHom_refl, Category.id_comp]
  apply (cancel_epi ((P.theoryPullback b i).map ((P.theoryUnit b x).hom.app A))).mp
  rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, P.theoryUnit_right]

/-- The pentagon identifies the two restrictions of a model to the common theory. -/
private theorem fixes_comp_core (b : B) {k x y z : J} (i : k ⟶ x) (f : x ⟶ y) (g : y ⟶ z)
    (j : k ⟶ y) (l : k ⟶ z) (t : x ⟶ z)
    (p : i ≫ f = j) (q : j ≫ g = l) (r : t = f ≫ g) (u : i ≫ t = l)
    (A : P.fiber b z) :
    (P.theoryPullback b i).map
      (eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) r) ≫
        (P.theoryComposition b f g).inv.app A) ≫
      (P.theoryComposition b i f).hom.app ((P.theoryPullback b g).obj A) ≫
      eqToHom (congrArg (fun a => (P.theoryPullback b a).obj ((P.theoryPullback b g).obj A)) p) ≫
      (P.theoryComposition b j g).hom.app A ≫
      eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) q) =
      (P.theoryComposition b i t).hom.app A ≫
        eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) u) := by
  subst j
  subst l
  subst t
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (cancel_epi ((P.theoryPullback b i).map ((P.theoryComposition b f g).hom.app A))).mp
  rw [← (P.theoryPullback b i).map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact (P.theoryComposition_pentagon b i f g A).symm

/-- The theory unit in each reference-identified category. -/
def pullbackUnit (b : B) (x : I) : pullback P T V b (𝟙 x) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => modelIso P T V
    ((Cat.Hom.toNatIso ((underlying P T b).mapId (.mk (Opposite.op x)))).app A.model) (by
      have h := fixes_unit_core P b _ _ (translation_id T x) (triangle T (𝟙 x)) A.model
      simpa [Fixes, pullback, compareReduct, underlying_unit, Category.assoc] using
        congrArg (fun k => k ≫ A.fixed.hom) h))
    (fun h => Subtype.ext (((underlying P T b).mapId (.mk (Opposite.op x))).hom.toNatTrans.naturality h.val))

/-- Theory composition for independent models with a shared reduct. -/
def pullbackComposition (b : B) {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    pullback P T V b (f ≫ g) ≅ pullback P T V b g ⋙ pullback P T V b f :=
  NatIso.ofComponents (fun A => modelIso P T V
    ((Cat.Hom.toNatIso ((underlying P T b).mapComp g.op.toLoc f.op.toLoc)).app A.model) (by
      have h := fixes_comp_core P b _ _ _ _ _ _ (triangle T f) (triangle T g)
        (translation_comp T f g) (triangle T (f ≫ g)) A.model
      change (P.theoryPullback b _).map _ ≫ _ = _
      simpa [pullback, compareReduct, underlying_comp, Category.assoc] using
        congrArg (fun k => k ≫ A.fixed.hom) h))
    (fun h => Subtype.ext
      (((underlying P T b).mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.naturality h.val))

/-- Composition of identified-model arrows projects to composition of semantic maps. -/
@[simp] private theorem model_comp {b : B} {x : I} {A C D : Model P T V b x}
    (h : A ⟶ C) (k : C ⟶ D) : (h ≫ k).val = h.val ≫ k.val := rfl

/-- Identity of an identified model projects to the identity semantic map. -/
@[simp] private theorem model_id {b : B} {x : I} (A : Model P T V b x) :
    Subtype.val (𝟙 A : A ⟶ A) = 𝟙 A.model := rfl

/-- A locally discrete comparison acts by equality transport on each object. -/
private theorem row_cell {C : Type*} [Category* C] (F : Pseudofunctor (LocallyDiscrete C) Cat.{ch,c})
    {x y : LocallyDiscrete C} {f g : x ⟶ y} (t : f ⟶ g) (A : F.obj x) :
    (F.map₂ t).toNatTrans.app A =
      eqToHom (congrArg (fun h => (F.map h).toFunctor.obj A) (LocallyDiscrete.eq_of_hom t)) := by
  rw [show t = eqToHom (LocallyDiscrete.eq_of_hom t) from Subsingleton.elim _ _,
    F.toPrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]

/-- The contravariant action of the named interpretation category at one coefficient. -/
def theorySemantics (b : B) : TheorySemantics I := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun x => Cat.of (Model P T V b x.unop))
    (fun f => (pullback P T V b f.unop).toCatHom)
    (fun x => Cat.Hom.isoMk (pullbackUnit P T V b x.unop))
    (fun f g => Cat.Hom.isoMk (pullbackComposition P T V b g.unop f.unop)) ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.eqToHom_app]
    refine Eq.trans ?_ (model_transport P T V (b := b) (x := Z.unop) _).symm
    simpa [-Pseudofunctor.map₂_associator, pullbackUnit, pullbackComposition, modelIso, pullback, row_cell] using
      congrArg (fun t => t.toNatTrans.app A.model) ((underlying P T b).map₂_associator f.toLoc g.toLoc h.toLoc).symm
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.eqToHom_app]
    refine Eq.trans ?_ (model_transport P T V (b := b) (x := Y.unop) _).symm
    simpa [-Pseudofunctor.map₂_left_unitor, pullbackUnit, pullbackComposition, modelIso, pullback, row_cell] using
      congrArg (fun t => t.toNatTrans.app A.model) ((underlying P T b).map₂_left_unitor f.toLoc).symm
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.eqToHom_app]
    refine Eq.trans ?_ (model_transport P T V (b := b) (x := Y.unop) _).symm
    simpa [-Pseudofunctor.map₂_right_unitor, pullbackUnit, pullbackComposition, modelIso, pullback, row_cell] using
      congrArg (fun t => t.toNatTrans.app A.model) ((underlying P T b).map₂_right_unitor f.toLoc).symm

/-- χ transports the entire fixed reduct, and the chosen scalar comparison
of the reference then identifies it with the specified object at c. -/
def scalar {b c : B} (f : b ⟶ c) (x : I) : Model P T V b x ⥤ Model P T V c x where
  obj A := ⟨(P.coefficientChange f (label T x)).obj A.model,
    (P.interchange f (inclusion T x)).symm.app A.model ≪≫
      (P.coefficientChange f K).mapIso A.fixed ≪≫ V.change f⟩
  map {A C} h := ⟨(P.coefficientChange f (label T x)).map h.val, by
    change _ ≫ (P.interchange f (inclusion T x)).inv.app C.model ≫ _ ≫ _ = _
    have hn := (P.interchange f (inclusion T x)).inv.naturality h.val
    change (P.theoryPullback c (inclusion T x)).map ((P.coefficientChange f (label T x)).map h.val) ≫
      (P.interchange f (inclusion T x)).inv.app C.model = _ at hn
    rw [← Category.assoc, hn, Category.assoc]
    change _ ≫ (P.coefficientChange f K).map _ ≫ (P.coefficientChange f K).map _ ≫ _ = _
    rw [← Functor.map_comp_assoc, h.property]
    rfl⟩
  map_id A := Subtype.ext (CategoryTheory.Functor.map_id _ _)
  map_comp h k := Subtype.ext (Functor.map_comp _ _ _)

/-- The interchange-compositor law on the named inclusion, evaluated before the reference iso. -/
private theorem fixes_interchange_core {b c : B} (f : b ⟶ c) {k x y : J}
    (i : k ⟶ x) (v : x ⟶ y) (j : k ⟶ y) (p : i ≫ v = j) (A : P.fiber b y) :
    (P.theoryPullback c i).map ((P.interchange f v).hom.app A) ≫
      (P.theoryComposition c i v).hom.app ((P.coefficientChange f y).obj A) ≫
      eqToHom (congrArg (fun a => (P.theoryPullback c a).obj ((P.coefficientChange f y).obj A)) p) ≫
      (P.interchange f j).inv.app A =
    (P.interchange f i).inv.app ((P.theoryPullback b v).obj A) ≫
      (P.coefficientChange f k).map ((P.theoryComposition b i v).hom.app A ≫
        eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) p)) := by
  subst j
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (cancel_epi ((P.interchange f i).hom.app _)).mp
  simp only [Iso.hom_inv_id_app_assoc]
  simpa [Category.assoc] using congrArg
    (fun h => h ≫ (P.interchange f (i ≫ v)).inv.app A)
    (P.interchange_theoryComposition f i v A).symm

/-- Scalar extension commutes with interpretation on reference-identified models. -/
def interchange {b c : B} (f : b ⟶ c) {x y : I} (g : x ⟶ y) :
    pullback P T V b g ⋙ scalar P T V f x ≅ scalar P T V f y ⋙ pullback P T V c g :=
  NatIso.ofComponents (fun A => modelIso P T V ((P.interchange f (translation T g)).app A.model)
    (by
      have h := fixes_interchange_core P f _ _ _ (triangle T g) A.model
      simpa [Fixes, pullback, scalar, compareReduct, Category.assoc] using
        congrArg (fun k => k ≫ (P.coefficientChange f K).map A.fixed.hom ≫ (V.change f).hom) h))
    (fun h => Subtype.ext ((P.interchange f (translation T g)).hom.naturality h.val))

/-- Scalar interchange preserves the theory unit after transporting the named identity. -/
private theorem scalar_index_unit {b c : B} (f : b ⟶ c) (x : J) (t : x ⟶ x) (h : t = 𝟙 x)
    (A : P.fiber b x) :
    (P.interchange f t).hom.app A ≫
      eqToHom (congrArg (fun a => (P.theoryPullback c a).obj ((P.coefficientChange f x).obj A)) h) ≫
      (P.theoryUnit c x).inv.app _ =
    (P.coefficientChange f x).map (eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) h) ≫
      (P.theoryUnit b x).inv.app A) := by
  subst t
  simp only [eqToHom_refl, Category.id_comp]
  simpa [-Pseudofunctor.StrongTrans.naturality_id, CoefficientTheoryFamily.interchange,
    CoefficientTheoryFamily.theoryUnit, CoefficientTheoryFamily.coefficientChange] using congrArg (fun k => k.toNatTrans.app A)
      ((P.map f.toLoc).naturality_id (.mk (Opposite.op x)))

/-- Scalar interchange preserves the theory compositor after transporting the named composite. -/
private theorem scalar_index_comp {b c : B} (f : b ⟶ c) {x y z : J} (u : x ⟶ y) (v : y ⟶ z)
    (t : x ⟶ z) (h : t = u ≫ v) (A : P.fiber b z) :
    (P.interchange f t).hom.app A ≫
      eqToHom (congrArg (fun a => (P.theoryPullback c a).obj ((P.coefficientChange f z).obj A)) h) ≫
      (P.theoryComposition c u v).inv.app _ =
    (P.coefficientChange f x).map (eqToHom (congrArg (fun a => (P.theoryPullback b a).obj A) h) ≫
      (P.theoryComposition b u v).inv.app A) ≫
      (P.interchange f u).hom.app ((P.theoryPullback b v).obj A) ≫
      (P.theoryPullback c u).map ((P.interchange f v).hom.app A) := by
  subst t
  simp only [eqToHom_refl, Category.id_comp]
  simpa [-Pseudofunctor.StrongTrans.naturality_comp, CoefficientTheoryFamily.interchange,
    CoefficientTheoryFamily.theoryComposition, CoefficientTheoryFamily.theoryPullback, CoefficientTheoryFamily.coefficientChange] using
      congrArg (fun k => k.toNatTrans.app A) ((P.map f.toLoc).naturality_comp v.op.toLoc u.op.toLoc)

/-- The scalar action on model categories, strongly natural in the named interpretation. -/
def scalarTransformation {b c : B} (f : b ⟶ c) : theorySemantics P T V b ⟶ theorySemantics P T V c where
  app x := (scalar P T V f x.as.unop).toCatHom
  naturality g := Cat.Hom.isoMk (interchange P T V f g.as.unop)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    rw [show θ = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id x := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simpa [theorySemantics, pullbackUnit, modelIso, scalar, interchange, underlying_unit_at] using
      scalar_index_unit P f _ _ (translation_id T x.as.unop) A.model
  naturality_comp u v := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simpa [theorySemantics, pullbackComposition, modelIso, pullback, scalar, interchange,
      underlying_comp_op] using scalar_index_comp P f _ _ _ (translation_comp T v.as.unop u.as.unop) A.model

/-- The unit for scalar extension lifts to reference-preserving isomorphisms. -/
def scalarUnit (b : B) (x : I) : scalar P T V (𝟙 b) x ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => modelIso P T V ((P.coefficientUnit b (label T x)).app A.model)
    (by
      change _ ≫ A.fixed.hom = (P.interchange (𝟙 b) (inclusion T x)).inv.app A.model ≫
        (P.coefficientChange (𝟙 b) K).map A.fixed.hom ≫ (V.change (𝟙 b)).hom
      rw [V.unit, (P.coefficientUnit b K).hom.naturality]
      apply (cancel_epi ((P.interchange (𝟙 b) (inclusion T x)).hom.app A.model)).mp
      simp only [Iso.hom_inv_id_app_assoc, Functor.id_map]
      exact (reassoc_of% (P.interchange_coefficientUnit b (inclusion T x) A.model).symm) _))
    (fun h => Subtype.ext ((P.coefficientUnit b _).hom.naturality h.val))

/-- The coefficient tower comparison lifts to reference-preserving isomorphisms. -/
def scalarComposition {b c d : B} (f : b ⟶ c) (g : c ⟶ d) (x : I) :
    scalar P T V (f ≫ g) x ≅ scalar P T V f x ⋙ scalar P T V g x :=
  NatIso.ofComponents (fun A => modelIso P T V
    ((P.coefficientComposition f g (label T x)).symm.app A.model) (by
      let i := inclusion T x
      change (P.theoryPullback d i).map ((P.coefficientComposition f g _).inv.app A.model) ≫
        (P.interchange g i).inv.app _ ≫ (P.coefficientChange g K).map
          ((P.interchange f i).inv.app _ ≫ (P.coefficientChange f K).map A.fixed.hom ≫ _) ≫ _ = _
      simp only [Functor.map_comp, Category.assoc, V.comp]
      rw [← Functor.comp_map, (P.coefficientComposition f g K).hom.naturality_assoc]
      apply (cancel_epi ((P.interchange (f ≫ g) i).hom.app A.model)).mp
      apply (cancel_epi ((P.coefficientComposition f g K).hom.app _)).mp
      simp only [← Category.assoc]
      rw [P.interchange_coefficientComposition]
      simp [scalar, Category.assoc, ← Functor.map_comp]
      simpa [Category.assoc] using congrArg (fun h => h ≫
        (P.interchange (f ≫ g) i).inv.app A.model ≫
        (P.coefficientChange (f ≫ g) K).map A.fixed.hom ≫ (V.change (f ≫ g)).hom)
        (P.interchange_coefficientComposition f g i A.model)))
    (fun h => Subtype.ext ((P.coefficientComposition f g _).inv.naturality h.val))

/-- Both actions on every reference-identified model, with the original
coefficient unit, tower and interchange on every model morphism. -/
def family : CoefficientTheoryFamily B I := by
  refine LocallyDiscrete.mkPseudofunctor (fun b => theorySemantics P T V b)
    (fun f => scalarTransformation P T V f)
    (fun b => Pseudofunctor.StrongTrans.isoMk (fun x => Cat.Hom.isoMk (scalarUnit P T V b x.as.unop)) (by
      intro x y u
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext A
      apply Subtype.ext
      simpa [scalarUnit, scalarTransformation, interchange, modelIso, pullback,
        Pseudofunctor.StrongTrans.id] using
        P.interchange_coefficientUnit b (translation T u.as.unop) A.model))
    (fun f g => Pseudofunctor.StrongTrans.isoMk
      (fun x => Cat.Hom.isoMk (scalarComposition P T V f g x.as.unop)) (by
        intro x y u
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext A
        apply Subtype.ext
        simpa [scalarComposition, scalarTransformation, interchange, modelIso, pullback,
          scalar, CoefficientTheoryFamily.coefficientComposition, CoefficientTheoryFamily.modificationAt,
          CoefficientTheoryFamily.interchange, CoefficientTheoryFamily.theoryPullback,
          CoefficientTheoryFamily.coefficientChange, Pseudofunctor.StrongTrans.vcomp, Oplax.StrongTrans.vcomp] using
          congrArg (fun t => t.toNatTrans.app A.model)
            ((P.mapComp f.toLoc g.toLoc).hom.as.naturality (translation T u.as.unop).op.toLoc))) ?_ ?_ ?_
  · intro a b c d f g h
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [modification_transport, Cat.eqToHom_app]
    refine Eq.trans ?_ (model_transport P T V (b := d) (x := x.as.unop) _).symm
    simpa [-Pseudofunctor.map₂_associator, scalarComposition, scalarUnit, modelIso, scalar,
      scalarTransformation, CoefficientTheoryFamily.coefficientComposition,
      CoefficientTheoryFamily.modificationAt, CoefficientTheoryFamily.coefficientUnit,
      CoefficientTheoryFamily.coefficientChange, coefficient_cell] using
      congrArg (fun t => (t.as.app (.mk (Opposite.op (label T x.as.unop)))).toNatTrans.app A.model)
        (P.map₂_associator f.toLoc g.toLoc h.toLoc).symm
  · intro a b f
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [modification_transport, Cat.eqToHom_app]
    refine Eq.trans ?_ (model_transport P T V (b := b) (x := x.as.unop) _).symm
    simpa [-Pseudofunctor.map₂_left_unitor, scalarComposition, scalarUnit, modelIso, scalar,
      scalarTransformation, CoefficientTheoryFamily.coefficientComposition,
      CoefficientTheoryFamily.modificationAt, CoefficientTheoryFamily.coefficientUnit,
      CoefficientTheoryFamily.coefficientChange, coefficient_cell] using
      congrArg (fun t => (t.as.app (.mk (Opposite.op (label T x.as.unop)))).toNatTrans.app A.model)
        (P.map₂_left_unitor f.toLoc).symm
  · intro a b f
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [modification_transport, Cat.eqToHom_app]
    refine Eq.trans ?_ (model_transport P T V (b := b) (x := x.as.unop) _).symm
    simpa [-Pseudofunctor.map₂_right_unitor, scalarComposition, scalarUnit, modelIso, scalar,
      scalarTransformation, CoefficientTheoryFamily.coefficientComposition,
      CoefficientTheoryFamily.modificationAt, CoefficientTheoryFamily.coefficientUnit,
      CoefficientTheoryFamily.coefficientChange, coefficient_cell] using
      congrArg (fun t => (t.as.app (.mk (Opposite.op (label T x.as.unop)))).toNatTrans.app A.model)
        (P.map₂_right_unitor f.toLoc).symm

/-- Forgetting the identification recovers the forward map of a lifted semantic isomorphism. -/
theorem modelIso_hom_val {b : B} {x : I} {A C : Model P T V b x} (e : A.model ≅ C.model)
    (h : Fixes P T V A C e.hom) : (modelIso P T V e h).hom.val = e.hom := rfl

/-- Forgetting the identification recovers the inverse map of a lifted semantic isomorphism. -/
theorem modelIso_inv_val {b : B} {x : I} {A C : Model P T V b x} (e : A.model ≅ C.model)
    (h : Fixes P T V A C e.hom) : (modelIso P T V e h).inv.val = e.inv := rfl

/-- Interpretation restricts the underlying model along the named theory arrow. -/
theorem pullback_obj_model (b : B) {x y : I} (f : x ⟶ y) (A : Model P T V b y) :
    ((pullback P T V b f).obj A).model = (P.theoryPullback b (translation T f)).obj A.model := rfl

/-- The restricted identification first compares the common reduct, then uses the endpoint identification. -/
theorem pullback_obj_fixed (b : B) {x y : I} (f : x ⟶ y) (A : Model P T V b y) :
    ((pullback P T V b f).obj A).fixed = (compareReduct P T b f).app A.model ≪≫ A.fixed := rfl

/-- A restricted state map acts by the named theory pullback on the underlying map. -/
theorem pullback_map_val (b : B) {x y : I} (f : x ⟶ y) {A C : Model P T V b y} (h : A ⟶ C) :
    ((pullback P T V b f).map h).val = (P.theoryPullback b (translation T f)).map h.val := rfl

/-- Scalar extension of the underlying model is coefficient change at the endpoint theory. -/
theorem scalar_obj_model {b c : B} (f : b ⟶ c) (x : I) (A : Model P T V b x) :
    ((scalar P T V f x).obj A).model = (P.coefficientChange f (label T x)).obj A.model := rfl

/-- Scalar extension transports the reference identification across the interchange square. -/
theorem scalar_obj_fixed {b c : B} (f : b ⟶ c) (x : I) (A : Model P T V b x) :
    ((scalar P T V f x).obj A).fixed =
      (P.interchange f (inclusion T x)).symm.app A.model ≪≫
      (P.coefficientChange f K).mapIso A.fixed ≪≫ V.change f := rfl

/-- Scalar extension acts on each preserving state map by coefficient change. -/
theorem scalar_map_val {b c : B} (f : b ⟶ c) (x : I) {A C : Model P T V b x} (h : A ⟶ C) :
    ((scalar P T V f x).map h).val = (P.coefficientChange f (label T x)).map h.val := rfl

/-- The forward interchange of identified models is the original semantic interchange. -/
theorem interchange_hom_app_val {b c : B} (f : b ⟶ c) {x y : I} (g : x ⟶ y) (A : Model P T V b y) :
    ((interchange P T V f g).hom.app A).val = (P.interchange f (translation T g)).hom.app A.model := rfl

/-- The inverse interchange of identified models retains the original inverse semantic map. -/
theorem interchange_inv_app_val {b c : B} (f : b ⟶ c) {x y : I} (g : x ⟶ y) (A : Model P T V b y) :
    ((interchange P T V f g).inv.app A).val = (P.interchange f (translation T g)).inv.app A.model := rfl

/-- The theory diagram sends a named arrow to the restriction functor on identified models. -/
theorem theorySemantics_map (b : B) {x y : LocallyDiscrete Iᵒᵖ} (g : x ⟶ y) :
    (theorySemantics P T V b).map g = (pullback P T V b g.as.unop).toCatHom := rfl

/-- The unit cell of the theory diagram is the lifted named unitor. -/
theorem theorySemantics_mapId (b : B) (x : LocallyDiscrete Iᵒᵖ) :
    (theorySemantics P T V b).mapId x = Cat.Hom.isoMk (pullbackUnit P T V b x.as.unop) := rfl

/-- The compositor of the theory diagram is the lifted named compositor in contravariant order. -/
theorem theorySemantics_mapComp (b : B) {x y z : LocallyDiscrete Iᵒᵖ} (f : x ⟶ y) (g : y ⟶ z) :
    (theorySemantics P T V b).mapComp f g =
      Cat.Hom.isoMk (pullbackComposition P T V b g.as.unop f.as.unop) := rfl

/-- The theory unit inserts the original unit followed by transport to the actual translated identity. -/
theorem family_theoryUnit_hom_app (b : B) (x : I) (A : Model P T V b x) :
    Subtype.val (((family P T V).theoryUnit b x).hom.app A) =
      (P.theoryUnit b (label T x)).hom.app A.model ≫
        eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A.model) (translation_id T x).symm) := by
  change ((underlying P T b).mapId (.mk (Opposite.op x))).inv.toNatTrans.app A.model = _
  simp [underlying, Pseudofunctor.comp, CoefficientTheoryFamily.theoryUnit]

/-- The inverse unit transports the named identity before applying the inverse underlying unit. -/
theorem family_theoryUnit_inv_app (b : B) (x : I) (A : Model P T V b x) :
    Subtype.val (((family P T V).theoryUnit b x).inv.app A) =
      eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A.model) (translation_id T x)) ≫
        (P.theoryUnit b (label T x)).inv.app A.model :=
  underlying_unit P T b x A.model

/-- Theory composition uses the original compositor and the equation identifying the named composite. -/
theorem family_theoryComposition_hom_app (b : B) {x y z : I} (f : x ⟶ y) (g : y ⟶ z)
    (A : Model P T V b z) :
    Subtype.val (((family P T V).theoryComposition b f g).hom.app A) =
      (P.theoryComposition b (translation T f) (translation T g)).hom.app A.model ≫
        eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A.model) (translation_comp T f g).symm) := by
  change ((underlying P T b).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app A.model = _
  simp [underlying, Pseudofunctor.comp, CoefficientTheoryFamily.theoryComposition]

/-- Inverse theory composition compares the named composite with the two successive restrictions. -/
theorem family_theoryComposition_inv_app (b : B) {x y z : I} (f : x ⟶ y) (g : y ⟶ z)
    (A : Model P T V b z) :
    Subtype.val (((family P T V).theoryComposition b f g).inv.app A) =
      eqToHom (congrArg (fun h => (P.theoryPullback b h).obj A.model) (translation_comp T f g)) ≫
        (P.theoryComposition b (translation T f) (translation T g)).inv.app A.model :=
  underlying_comp P T b f g A.model

/-- The coefficient unitor on an identified model has the original forward coefficient comparison. -/
theorem family_coefficientUnit_hom_app (b : B) (x : I) (A : Model P T V b x) :
    Subtype.val (((family P T V).coefficientUnit b x).hom.app A) =
      (P.coefficientUnit b (label T x)).hom.app A.model := rfl

/-- The inverse coefficient unitor uses the original inverse coefficient comparison. -/
theorem family_coefficientUnit_inv_app (b : B) (x : I) (A : Model P T V b x) :
    Subtype.val (((family P T V).coefficientUnit b x).inv.app A) =
      (P.coefficientUnit b (label T x)).inv.app A.model := rfl

/-- The coefficient tower comparison acts by the original tower map on every underlying model. -/
theorem family_coefficientComposition_hom_app {b c d : B} (f : b ⟶ c) (g : c ⟶ d)
    (x : I) (A : Model P T V b x) :
    Subtype.val (((family P T V).coefficientComposition f g x).hom.app A) =
      (P.coefficientComposition f g (label T x)).hom.app A.model := rfl

/-- The inverse coefficient tower comparison acts by the original inverse tower map. -/
theorem family_coefficientComposition_inv_app {b c d : B} (f : b ⟶ c) (g : c ⟶ d)
    (x : I) (A : Model P T V b x) :
    Subtype.val (((family P T V).coefficientComposition f g x).inv.app A) =
      (P.coefficientComposition f g (label T x)).inv.app A.model := rfl

/-- Interchange in the assembled family evaluates to interchange at the translated theory arrow. -/
theorem family_interchange_hom_app {b c : B} (f : b ⟶ c) {x y : I} (g : x ⟶ y)
    (A : Model P T V b y) :
    Subtype.val (((family P T V).interchange f g).hom.app A) =
      (P.interchange f (translation T g)).hom.app A.model :=
  interchange_hom_app_val P T V f g A

/-- Inverse interchange in the assembled family evaluates to the original inverse comparison. -/
theorem family_interchange_inv_app {b c : B} (f : b ⟶ c) {x y : I} (g : x ⟶ y)
    (A : Model P T V b y) :
    Subtype.val (((family P T V).interchange f g).inv.app A) =
      (P.interchange f (translation T g)).inv.app A.model :=
  interchange_inv_app_val P T V f g A

end SHIGURE.SemanticChanges.NamedFixed
end
