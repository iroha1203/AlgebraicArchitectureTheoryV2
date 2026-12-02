import Formal.SHIGURE.Part3.SemanticChanges.NamedFixedRealizationFamily

/-! # Restricting models together with their shared reference

A square of inclusions of selected declarations restricts both the variable
presentation and the vocabulary carrying its specified reference.

## Implementation notes

Restriction carries the reference of Definition 2.2 along the shared-vocabulary
inclusion. At each endpoint the original identification is pulled back and composed
with the comparison for the square of theories. This gives the identification
required in Setting 7.1 even when the two iterated reducts are related by a
nonidentity compositor. A construction using literal equality of those reducts
would require a strictly commuting square of realization functors.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe b bh j jh i ih c ch
noncomputable section

namespace SHIGURE.SemanticChanges.NamedFixed

variable {B : Type b} [Category.{bh} B] {J : Type j} [Category.{jh} J]
  {I : Type i} [Category.{ih} I] {K K' : J}
  (P : CoefficientTheoryFamily.{b,j,bh,jh,ch,c} B J)
  (T : I ⥤ Under K) (T' : I ⥤ Under K')

/-- The inclusions of the fixed vocabulary and of each vertex vocabulary.
The squares are equations of interpretations in the original theory category. -/
structure DeclarationRestriction where
  shared : K' ⟶ K
  vertex (x : I) : label T' x ⟶ label T x
  fixedSquare (x : I) : inclusion T' x ≫ vertex x = shared ≫ inclusion T x
  theorySquare {x y : I} (f : x ⟶ y) :
    translation T' f ≫ vertex y = vertex x ≫ translation T f

variable {P T T'} (L : DeclarationRestriction (T := T) (T' := T')) (V : Reference P K)

include P in
/-- Restriction of the reference itself uses its full model, including partial values. -/
def DeclarationRestriction.reference : Reference P K' where
  obj b := (P.theoryPullback b L.shared).obj (V.obj b)
  change {b c} f := (P.interchange f L.shared).app (V.obj b) ≪≫
    (P.theoryPullback c L.shared).mapIso (V.change f)
  unit b := by
    simpa [V.unit] using (P.interchange_coefficientUnit b L.shared (V.obj b)).symm
  comp {b c d} f g := by
    dsimp
    simp only [Functor.map_comp, Category.assoc]
    have hn := (P.interchange g L.shared).hom.naturality (V.change f).hom
    simp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, ← Functor.map_comp, V.comp, Functor.map_comp]
    exact (reassoc_of% (P.interchange_coefficientComposition f g L.shared (V.obj b)).symm) _

/-- The comparison of the two reducts is induced by composition on either side
of the actual square of theory arrows. -/
def compareSquare (P : CoefficientTheoryFamily B J) (b : B) {A A' D D' : J}
    (s : A' ⟶ A) (v : D' ⟶ D) (g : A ⟶ D) (g' : A' ⟶ D') (eq : g' ≫ v = s ≫ g) :
    P.theoryPullback b v ⋙ P.theoryPullback b g' ≅
      P.theoryPullback b g ⋙ P.theoryPullback b s :=
  P.theoryComposition b g' v ≪≫ eqToIso (congrArg (P.theoryPullback b) eq) ≪≫
    (P.theoryComposition b s g).symm

/-- Compose two restriction functors and identify their composite with the specified theory arrow. -/
private def contract (P : CoefficientTheoryFamily B J) (b : B) {a c d : J}
    (f : a ⟶ c) (g : c ⟶ d) (k : a ⟶ d) (h : f ≫ g = k) :
    P.theoryPullback b g ⋙ P.theoryPullback b f ≅ P.theoryPullback b k :=
  P.theoryComposition b f g ≪≫ eqToIso (congrArg (P.theoryPullback b) h)

/-- The two ways of composing three named restrictions agree on the common composite. -/
private theorem contract_assoc (P : CoefficientTheoryFamily B J) (b : B) {w x y z : J}
    (i : w ⟶ x) (j : x ⟶ y) (k : y ⟶ z)
    (ij : w ⟶ y) (jk : x ⟶ z) (n : w ⟶ z)
    (a : i ≫ j = ij) (c : j ≫ k = jk) (d : ij ≫ k = n) (e : i ≫ jk = n)
    (A : P.fiber b z) :
    (P.theoryPullback b i).map ((contract P b j k jk c).hom.app A) ≫
        (contract P b i jk n e).hom.app A =
      (contract P b i j ij a).hom.app ((P.theoryPullback b k).obj A) ≫
        (contract P b ij k n d).hom.app A := by
  subst ij
  subst jk
  subst n
  simpa [contract, Category.assoc] using congrArg (fun t => t ≫
    eqToHom (congrArg (fun v => (P.theoryPullback b v).obj A) (Category.assoc i j k).symm))
    (P.theoryComposition_pentagon b i j k A)

/-- Any common name for the square's composite computes the same comparison of reducts. -/
private theorem square_factor (P : CoefficientTheoryFamily B J) (b : B) {a a' z z' : J}
    (s : a' ⟶ a) (t : z' ⟶ z) (f : a ⟶ z) (f' : a' ⟶ z') (w : f' ≫ t = s ≫ f)
    (n : a' ⟶ z) (h : s ≫ f = n) (A : P.fiber b z) :
    (compareSquare P b s t f f' w).hom.app A =
      (contract P b f' t n (w.trans h)).hom.app A ≫
        (contract P b s f n h).inv.app A := by
  subst n
  simp [compareSquare, contract, Category.assoc]

/-- Pasting two named squares identifies the two three-step restrictions. -/
private theorem square_paste (P : CoefficientTheoryFamily B J) (b : B) {a a' d d' z z' : J}
    (s : a' ⟶ a) (t : d' ⟶ d) (v : z' ⟶ z)
    (i : a ⟶ d) (i' : a' ⟶ d') (j : d ⟶ z) (j' : d' ⟶ z')
    (k : a ⟶ z) (k' : a' ⟶ z')
    (wi : i' ≫ t = s ≫ i) (wj : j' ≫ v = t ≫ j) (wk : k' ≫ v = s ≫ k)
    (h : i ≫ j = k) (h' : i' ≫ j' = k') (A : P.fiber b z) :
    (P.theoryPullback b i').map ((compareSquare P b t v j j' wj).hom.app A) ≫
      (compareSquare P b s t i i' wi).hom.app ((P.theoryPullback b j).obj A) ≫
      (P.theoryPullback b s).map ((contract P b i j k h).hom.app A) =
    (contract P b i' j' k' h').hom.app ((P.theoryPullback b v).obj A) ≫
      (compareSquare P b s v k k' wk).hom.app A := by
  let n := s ≫ k
  let l := s ≫ i
  let m := t ≫ j
  have hn : l ≫ j = n := by dsimp [l,n]; rw [Category.assoc, h]
  have hm : i' ≫ m = n := by dsimp [m]; rw [← Category.assoc, wi]; exact hn
  have h₁ := contract_assoc P b i' j' v k' m n h' wj wk hm A
  have h₂ := contract_assoc P b i' t j l m n wi rfl hn hm A
  have h₃ := contract_assoc P b s i j l k n rfl h hn rfl A
  rw [square_factor P b t v j j' wj m rfl, square_factor P b s t i i' wi l rfl,
    square_factor P b s v k k' wk n rfl]
  apply (cancel_mono ((contract P b s k n rfl).hom.app A)).mp
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [h₃]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← h₂]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact h₁

/-- Scalar interchange commutes with contraction to any equal name for a composite. -/
private theorem contract_scalar (P : CoefficientTheoryFamily B J) {b c : B} (f : b ⟶ c)
    {a d z : J} (i : a ⟶ d) (j : d ⟶ z) (k : a ⟶ z) (h : i ≫ j = k) (A : P.fiber b z) :
    (P.coefficientChange f a).map ((contract P b i j k h).hom.app A) ≫
      (P.interchange f k).hom.app A =
      (P.interchange f i).hom.app ((P.theoryPullback b j).obj A) ≫
        (P.theoryPullback c i).map ((P.interchange f j).hom.app A) ≫
        (contract P c i j k h).hom.app ((P.coefficientChange f z).obj A) := by
  subst k
  simpa [contract] using P.interchange_theoryComposition f i j A

/-- Scalar interchange commutes with both sides of a declaration square. -/
private theorem square_scalar (P : CoefficientTheoryFamily B J) {b c : B} (f : b ⟶ c)
    {a a' z z' : J} (s : a' ⟶ a) (t : z' ⟶ z) (i : a ⟶ z) (i' : a' ⟶ z')
    (w : i' ≫ t = s ≫ i) (A : P.fiber b z) :
    (P.coefficientChange f a').map ((compareSquare P b s t i i' w).hom.app A) ≫
      (P.interchange f s).hom.app ((P.theoryPullback b i).obj A) ≫
      (P.theoryPullback c s).map ((P.interchange f i).hom.app A) =
      (P.interchange f i').hom.app ((P.theoryPullback b t).obj A) ≫
      (P.theoryPullback c i').map ((P.interchange f t).hom.app A) ≫
      (compareSquare P c s t i i' w).hom.app ((P.coefficientChange f z).obj A) := by
  let k := s ≫ i
  have h₁ := contract_scalar P f i' t k w A
  have h₂ := contract_scalar P f s i k rfl A
  rw [square_factor P b s t i i' w k rfl, square_factor P c s t i i' w k rfl]
  apply (cancel_mono ((contract P c s i k rfl).hom.app _)).mp
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← h₂]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact h₁

/-- A comparison square for an identity is computed by the two theory units. -/
private theorem square_unit (P : CoefficientTheoryFamily B J) (b : B)
    {x y : J} (v : x ⟶ y) (i : y ⟶ y) (j : x ⟶ x) (hi : i = 𝟙 y) (hj : j = 𝟙 x)
    (w : j ≫ v = v ≫ i) (A : P.fiber b y) :
    (compareSquare P b v v i j w).inv.app A ≫
      eqToHom (congrArg (fun t => (P.theoryPullback b t).obj ((P.theoryPullback b v).obj A)) hj) ≫
      (P.theoryUnit b x).inv.app _ =
    (P.theoryPullback b v).map (eqToHom (congrArg (fun t => (P.theoryPullback b t).obj A) hi) ≫
      (P.theoryUnit b y).inv.app A) := by
  subst i
  subst j
  apply (cancel_epi ((compareSquare P b v v (𝟙 y) (𝟙 x) w).hom.app A)).mp
  simp only [eqToHom_refl, Category.id_comp, Iso.hom_inv_id_app_assoc]
  rw [square_factor P b v v (𝟙 y) (𝟙 x) w v (Category.comp_id v)]
  have hl := P.theoryUnit_left b v A
  have hr := P.theoryUnit_right b v A
  have l : (contract P b (𝟙 x) v v (Category.id_comp v)).hom.app A =
      (P.theoryUnit b x).inv.app ((P.theoryPullback b v).obj A) := by
    apply (cancel_epi ((P.theoryUnit b x).hom.app _)).mp
    simpa [contract, Category.assoc] using hl
  have r : (contract P b v (𝟙 y) v (Category.comp_id v)).inv.app A =
      (P.theoryPullback b v).map ((P.theoryUnit b y).hom.app A) := by
    apply (cancel_mono ((contract P b v (𝟙 y) v (Category.comp_id v)).hom.app A)).mp
    simpa [contract, Category.assoc] using hr.symm
  rw [l, r]
  simp [Category.assoc, ← Functor.map_comp]

/-- Inverting the pasted square gives the oplax functoriality equation of context restriction. -/
private theorem square_paste_inv (P : CoefficientTheoryFamily B J) (b : B) {a a' d d' z z' : J}
    (s : a' ⟶ a) (t : d' ⟶ d) (v : z' ⟶ z)
    (i : a ⟶ d) (i' : a' ⟶ d') (j : d ⟶ z) (j' : d' ⟶ z')
    (k : a ⟶ z) (k' : a' ⟶ z')
    (wi : i' ≫ t = s ≫ i) (wj : j' ≫ v = t ≫ j) (wk : k' ≫ v = s ≫ k)
    (h : i ≫ j = k) (h' : i' ≫ j' = k') (A : P.fiber b z) :
    (compareSquare P b s v k k' wk).inv.app A ≫
      (contract P b i' j' k' h').inv.app ((P.theoryPullback b v).obj A) =
    (P.theoryPullback b s).map ((contract P b i j k h).inv.app A) ≫
      (compareSquare P b s t i i' wi).inv.app ((P.theoryPullback b j).obj A) ≫
      (P.theoryPullback b i').map ((compareSquare P b t v j j' wj).inv.app A) := by
  have paste := square_paste P b s t v i i' j j' k k' wi wj wk h h' A
  apply (cancel_mono ((contract P b i' j' k' h').hom.app _ ≫
    (compareSquare P b s v k k' wk).hom.app A)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rw [← paste]
  simp [← Functor.map_comp_assoc, ← Functor.map_comp]

/-- Pull back every preserving map and transport its original reference identification. -/
def DeclarationRestriction.models (b : B) (x : I) :
    Model P T V b x ⥤ Model P T' (L.reference V) b x where
  obj A := ⟨(P.theoryPullback b (L.vertex x)).obj A.model,
    (compareSquare P b L.shared (L.vertex x) _ _ (L.fixedSquare x)).app A.model ≪≫
      (P.theoryPullback b L.shared).mapIso A.fixed⟩
  map {A C} f := ⟨(P.theoryPullback b (L.vertex x)).map f.val, by
    let e := compareSquare P b L.shared (L.vertex x) _ _ (L.fixedSquare x)
    change _ ≫ e.hom.app C.model ≫ (P.theoryPullback b L.shared).map C.fixed.hom = _
    have hn := e.hom.naturality f.val
    simp only [Functor.comp_map] at hn
    rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, f.property]
    rfl⟩
  map_id A := Subtype.ext (CategoryTheory.Functor.map_id _ _)
  map_comp f g := Subtype.ext (Functor.map_comp _ _ _)

/-- A pasted fixed square still carries the specified identification of the full shared reduct. -/
private theorem action_fixes (b : B) {x y : I} (f : x ⟶ y) (A : Model P T V b y) :
    Fixes P T' (L.reference V)
        ((L.models V b x).obj ((pullback P T V b f).obj A))
        ((pullback P T' (L.reference V) b f).obj ((L.models V b y).obj A))
        ((compareSquare P b _ _ _ _ (L.theorySquare f)).inv.app A.model) := by
  have h := square_paste P b L.shared (L.vertex x) (L.vertex y)
    (inclusion T x) (inclusion T' x) (translation T f) (translation T' f)
    (inclusion T y) (inclusion T' y) (L.fixedSquare x) (L.theorySquare f) (L.fixedSquare y)
    (triangle T f) (triangle T' f) A.model
  apply (cancel_epi ((P.theoryPullback b (inclusion T' x)).map
    ((compareSquare P b _ _ _ _ (L.theorySquare f)).hom.app A.model))).mp
  simpa [Fixes, DeclarationRestriction.models, pullback_obj_model, pullback_obj_fixed, compareReduct, contract,
    Category.assoc, ← Functor.map_comp_assoc, -Functor.map_comp] using
      congrArg (fun k => k ≫ (P.theoryPullback b L.shared).map A.fixed.hom) h.symm

/-- The one-step context transformation over all theory arrows. -/
def DeclarationRestriction.action (b : B) :
    (family P T V).obj ⟨b⟩ ⟶ (family P T' (L.reference V)).obj ⟨b⟩ where
  app x := (L.models V b x.as.unop).toCatHom
  naturality g := Cat.Hom.isoMk (NatIso.ofComponents (fun A =>
    modelIso P T' (L.reference V)
      ((compareSquare P b _ _ _ _ (L.theorySquare g.as.unop)).symm.app A.model)
      (action_fixes L V b g.as.unop A))
      (fun h => Subtype.ext ((compareSquare P b _ _ _ _ (L.theorySquare g.as.unop)).inv.naturality h.val)))
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    rw [show θ = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id x := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl, Category.comp_id]
    change (compareSquare P b _ _ _ _ (L.theorySquare (𝟙 x.as.unop))).inv.app A.model ≫
        Subtype.val (((family P T' (L.reference V)).theoryUnit b x.as.unop).inv.app
          ((L.models V b x.as.unop).obj A)) =
      (P.theoryPullback b (L.vertex x.as.unop)).map
        (Subtype.val (((family P T V).theoryUnit b x.as.unop).inv.app A))
    rw [family_theoryUnit_inv_app, family_theoryUnit_inv_app]
    exact square_unit P b (L.vertex x.as.unop) _ _ (translation_id T x.as.unop)
      (translation_id T' x.as.unop) (L.theorySquare (𝟙 x.as.unop)) A.model
  naturality_comp u v := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    let f := v.as.unop
    let g := u.as.unop
    change (compareSquare P b _ _ _ _ (L.theorySquare (f ≫ g))).inv.app A.model ≫
        Subtype.val (((family P T' (L.reference V)).theoryComposition b f g).inv.app
          ((L.models V b _).obj A)) =
      (P.theoryPullback b (L.vertex _)).map
        (Subtype.val (((family P T V).theoryComposition b f g).inv.app A)) ≫
      (compareSquare P b _ _ _ _ (L.theorySquare f)).inv.app
        ((P.theoryPullback b (translation T g)).obj A.model) ≫
      (P.theoryPullback b (translation T' f)).map
        ((compareSquare P b _ _ _ _ (L.theorySquare g)).inv.app A.model)
    rw [family_theoryComposition_inv_app, family_theoryComposition_inv_app]
    simpa [contract] using square_paste_inv P b _ _ _ _ _ _ _ _ _
      (L.theorySquare f) (L.theorySquare g) (L.theorySquare (f ≫ g))
      (translation_comp T f g).symm (translation_comp T' f g).symm A.model

/-- Read a commuting six-isomorphism diagram starting from its second vertex. -/
private theorem grid_naturality {C : Type*} [Category* C] {x y z u v w : C}
    (a : x ≅ y) (b : y ≅ z) (c : z ≅ w) (d : x ≅ u) (e : u ≅ v) (f : v ≅ w)
    (h : a.hom ≫ b.hom ≫ c.hom = d.hom ≫ e.hom ≫ f.hom) :
    b.inv ≫ a.inv ≫ d.hom = c.hom ≫ f.inv ≫ e.inv := by
  apply (cancel_epi (a.hom ≫ b.hom)).mp
  simpa [Category.assoc] using congrArg (fun k => k ≫ f.inv ≫ e.inv) h.symm

/-- Read a commuting six-isomorphism diagram at the vertex where a fixed reduct is identified. -/
private theorem grid_fixed {C : Type*} [Category* C] {x y z u v w : C}
    (a : x ≅ y) (b : y ≅ z) (c : z ≅ w) (d : x ≅ u) (e : u ≅ v) (f : v ≅ w)
    (h : a.hom ≫ b.hom ≫ c.hom = d.hom ≫ e.hom ≫ f.hom) :
    e.inv ≫ d.inv ≫ a.hom ≫ b.hom = f.hom ≫ c.inv := by
  apply (cancel_epi (d.hom ≫ e.hom)).mp
  simpa [Category.assoc] using congrArg (fun k => k ≫ c.inv) h

/-- Scalar extension preserves the square of the selected theories at every interpreted model. -/
private theorem scalar_square_move {b c : B} (f : b ⟶ c) {a a' z z' : J}
    (s : a' ⟶ a) (t : z' ⟶ z) (i : a ⟶ z) (i' : a' ⟶ z')
    (w : i' ≫ t = s ≫ i) (A : P.fiber b z) :
    (P.interchange f s).inv.app ((P.theoryPullback b i).obj A) ≫
      (P.coefficientChange f a').map ((compareSquare P b s t i i' w).inv.app A) ≫
      (P.interchange f i').hom.app ((P.theoryPullback b t).obj A) =
    (P.theoryPullback c s).map ((P.interchange f i).hom.app A) ≫
      (compareSquare P c s t i i' w).inv.app ((P.coefficientChange f z).obj A) ≫
      (P.theoryPullback c i').map ((P.interchange f t).inv.app A) :=
  grid_naturality ((P.coefficientChange f a').mapIso ((compareSquare P b s t i i' w).app A))
    ((P.interchange f s).app _) ((P.theoryPullback c s).mapIso ((P.interchange f i).app A))
    ((P.interchange f i').app _) ((P.theoryPullback c i').mapIso ((P.interchange f t).app A))
    ((compareSquare P c s t i i' w).app _) (square_scalar P f s t i i' w A)

/-- The coefficient square for the shared vocabulary transports the chosen reference identification. -/
private theorem scalar_fixes {b c : B} (f : b ⟶ c) (x : I) (A : Model P T V b x) :
    Fixes P T' (L.reference V)
      ((L.models V c x).obj ((scalar P T V f x).obj A))
      ((scalar P T' (L.reference V) f x).obj ((L.models V b x).obj A))
      ((P.interchange f (L.vertex x)).inv.app A.model) := by
  let s := L.shared
  let t := L.vertex x
  let i := inclusion T x
  let i' := inclusion T' x
  let w := L.fixedSquare x
  have h := grid_fixed
    ((P.coefficientChange f K').mapIso ((compareSquare P b s t i i' w).app A.model))
    ((P.interchange f s).app _) ((P.theoryPullback c s).mapIso ((P.interchange f i).app A.model))
    ((P.interchange f i').app _) ((P.theoryPullback c i').mapIso ((P.interchange f t).app A.model))
    ((compareSquare P c s t i i' w).app _) (square_scalar P f s t i i' w A.model)
  have hn := (P.interchange f s).hom.naturality A.fixed.hom
  simp only [Functor.comp_map] at hn
  simpa [Fixes, DeclarationRestriction.models, DeclarationRestriction.reference, scalar_obj_model, scalar_obj_fixed,
    Category.assoc, reassoc_of% hn, s, t, i, i', w] using
      congrArg (fun k => k ≫ (P.theoryPullback c s).map ((P.coefficientChange f K).map A.fixed.hom) ≫
        (P.theoryPullback c s).map (V.change f).hom) h

/-- Inverse scalar interchange satisfies the coefficient tower law after restriction. -/
private theorem scalar_tower_inverse {b c d : B} (f : b ⟶ c) (g : c ⟶ d) {x y : J}
    (v : x ⟶ y) (A : P.fiber b y) :
    (P.interchange (f ≫ g) v).inv.app A ≫
      (P.coefficientComposition f g x).inv.app ((P.theoryPullback b v).obj A) =
    (P.theoryPullback d v).map ((P.coefficientComposition f g y).inv.app A) ≫
      (P.interchange g v).inv.app ((P.coefficientChange f y).obj A) ≫
      (P.coefficientChange g x).map ((P.interchange f v).inv.app A) := by
  have h : (P.coefficientComposition f g x).app ((P.theoryPullback b v).obj A) ≪≫
      (P.interchange (f ≫ g) v).app A =
    (P.coefficientChange g x).mapIso ((P.interchange f v).app A) ≪≫
      (P.interchange g v).app ((P.coefficientChange f y).obj A) ≪≫
      (P.theoryPullback d v).mapIso ((P.coefficientComposition f g y).app A) :=
    Iso.ext (P.interchange_coefficientComposition f g v A)
  simpa [Category.assoc] using congrArg Iso.inv h

/-- Scalar extension and vertex restriction give naturally isomorphic functors on the identified models. -/
private def scalarModelsIso {b c : B} (f : b ⟶ c) (x : I) :
    scalar P T V f x ⋙ L.models V c x ≅ L.models V b x ⋙ scalar P T' (L.reference V) f x :=
  NatIso.ofComponents (fun A => modelIso P T' (L.reference V)
    ((P.interchange f (L.vertex x)).symm.app A.model) (scalar_fixes L V f x A))
    (fun h => Subtype.ext ((P.interchange f (L.vertex x)).inv.naturality h.val))

/-- The naturality of a composite between Cat-valued diagrams is computed by its two constituent squares. -/
private theorem composite_cell {F G H : TheorySemantics I} (l : F ⟶ G) (r : G ⟶ H)
    {x y : LocallyDiscrete Iᵒᵖ} (u : x ⟶ y) (A : F.obj x) :
    ((l ≫ r).naturality u).hom.toNatTrans.app A =
      (r.app y).toFunctor.map ((l.naturality u).hom.toNatTrans.app A) ≫
        (r.naturality u).hom.toNatTrans.app ((l.app x).toFunctor.obj A) := by
  simp

/-- A pointwise commuting rectangle assembles the comparison between two composites of diagram transformations. -/
private def assembleModification {F G H U : TheorySemantics I}
    (l : F ⟶ G) (r : G ⟶ U) (l' : F ⟶ H) (r' : H ⟶ U)
    (e : ∀ x, l.app x ≫ r.app x ≅ l'.app x ≫ r'.app x)
    (w : ∀ {x y : LocallyDiscrete Iᵒᵖ} (u : x ⟶ y) (A : F.obj x),
      (e y).hom.toNatTrans.app ((F.map u).toFunctor.obj A) ≫
        (r'.app y).toFunctor.map ((l'.naturality u).hom.toNatTrans.app A) ≫
        (r'.naturality u).hom.toNatTrans.app ((l'.app x).toFunctor.obj A) =
      (r.app y).toFunctor.map ((l.naturality u).hom.toNatTrans.app A) ≫
        (r.naturality u).hom.toNatTrans.app ((l.app x).toFunctor.obj A) ≫
        (U.map u).toFunctor.map ((e x).hom.toNatTrans.app A)) :
    l ≫ r ≅ l' ≫ r' :=
  Pseudofunctor.StrongTrans.isoMk e (by
    intro x y u
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      composite_cell, Category.assoc] using w u A)

/-- The inverse scalar-interchange cells give an invertible modification over the entire index. -/
private def scalarModification {b c : B} (f : b ⟶ c) :
    scalarTransformation P T V f ≫ L.action V c ≅
      L.action V b ≫ scalarTransformation P T' (L.reference V) f :=
  assembleModification (scalarTransformation P T V f) (L.action V c) (L.action V b)
    (scalarTransformation P T' (L.reference V) f)
    (fun x => Cat.Hom.isoMk (scalarModelsIso L V f x.as.unop))
    (fun g A => Subtype.ext (scalar_square_move (P := P) f _ _ _ _ (L.theorySquare g.as.unop) A.model))

/-- Context restriction commutes with the actual coefficient interchange and
its unit and composition modifications, on the entire theory-indexed family. -/
def DeclarationRestriction.coefficientAction :
    (family P T V) ⟶ (family P T' (L.reference V)) where
  app b := L.action V b.as
  naturality f := scalarModification L V f.as
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    rw [show θ = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id b := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    have h := P.interchange_coefficientUnit b.as (L.vertex x.as.unop) A.model
    have h' := congrArg (fun k => (P.interchange (𝟙 b.as) (L.vertex x.as.unop)).inv.app A.model ≫ k) h
    have unitSquare : (P.interchange (𝟙 b.as) (L.vertex x.as.unop)).inv.app A.model ≫
        Subtype.val (((family P T' (L.reference V)).coefficientUnit b.as x.as.unop).hom.app
          ((L.models V b.as x.as.unop).obj A)) =
      (P.theoryPullback b.as (L.vertex x.as.unop)).map
        (Subtype.val (((family P T V).coefficientUnit b.as x.as.unop).hom.app A)) := by
      rw [family_coefficientUnit_hom_app, family_coefficientUnit_hom_app]
      simpa [Category.assoc] using h'
    simpa [Category.assoc] using unitSquare
  naturality_comp f g := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro x
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    let v := L.vertex x.as.unop
    have towerSquare : (P.interchange (f.as ≫ g.as) v).inv.app A.model ≫
        Subtype.val (((family P T' (L.reference V)).coefficientComposition f.as g.as x.as.unop).inv.app
          ((L.models V _ x.as.unop).obj A)) =
      (P.theoryPullback _ v).map
        (Subtype.val (((family P T V).coefficientComposition f.as g.as x.as.unop).inv.app A)) ≫
        (P.interchange g.as v).inv.app ((P.coefficientChange f.as (label T x.as.unop)).obj A.model) ≫
        (P.coefficientChange g.as (label T' x.as.unop)).map ((P.interchange f.as v).inv.app A.model) := by
      rw [family_coefficientComposition_inv_app, family_coefficientComposition_inv_app]
      exact scalar_tower_inverse (P := P) f.as g.as v A.model
    simpa [Category.assoc] using towerSquare

end SHIGURE.SemanticChanges.NamedFixed
