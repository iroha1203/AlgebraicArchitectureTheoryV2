import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Coefficient change together with theory interpretation

Setting 7.1's coefficient functors, theory pullbacks and interchange `χ`
are the components of a pseudofunctor valued in the bicategory of theory
pseudofunctors. Its strong transformations act on every semantic arrow.

## Implementation notes

The nested pseudofunctor records precisely the two unit/composition actions
and their interchange coherence. In particular `χ` is strong naturality,
not an unrelated chosen comparison whose compatibility is assumed later.
Concrete realization modes construct this datum from their actual primitive
evaluations; this generic API does not itself certify any concrete mode.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe b j bh jh ch c

namespace SHIGURE.SemanticChanges

/-- Setting 7.1: covariant coefficient change and contravariant theory action,
including all unit, composition, and interchange coherence. -/
abbrev CoefficientTheoryFamily (B : Type b) (J : Type j)
    [Category.{bh} B] [Category.{jh} J] :=
  Pseudofunctor (LocallyDiscrete B)
    (Pseudofunctor (LocallyDiscrete Jᵒᵖ) Cat.{ch,c})

/-- A realization whose state sets are independent of the coefficient ring
has identity coefficient transport and its actual theory pullbacks. -/
def constantCoefficientFamily (B : Type b) [Category.{bh} B]
    {J : Type j} [Category.{jh} J] (G : TheorySemantics J) : CoefficientTheoryFamily B J := by
  refine LocallyDiscrete.mkPseudofunctor (fun _ => G) (fun _ => 𝟙 G)
    (fun _ => Iso.refl _) (fun _ _ => (λ_ (𝟙 G)).symm) ?_ ?_ ?_
  · intros
    ext T A
    simp
  · intros
    ext T A
    simp
  · intros
    ext T A
    simp

/-- Setting 7.1's set realization, using the actual Part I semantics and
identity coefficient transport on the underlying sets. -/
noncomputable def setCoefficientFamily (B : Type b) [Category.{bh} B] :
    CoefficientTheoryFamily B Theory.{j} := constantCoefficientFamily B setTheorySemantics

namespace CoefficientTheoryFamily

/-- Evaluation of a mapped locally discrete comparison is equality transport. -/
@[simp] private theorem map₂_app {K : Type*} [Category K]
    (G : Pseudofunctor (LocallyDiscrete K) Cat.{ch,c})
    {a b : LocallyDiscrete K} {f g : a ⟶ b} (θ : f ⟶ g) (A : G.obj a) :
    (G.map₂ θ).toNatTrans.app A =
      eqToHom (congrArg (fun k => (G.map k).toFunctor.obj A)
        (LocallyDiscrete.eq_of_hom θ)) := by
  have h : θ = eqToHom (LocallyDiscrete.eq_of_hom θ) := Subsingleton.elim _ _
  rw [h, G.toPrelaxFunctor.map₂_eqToHom]
  simp

/-- Mapping evaluated inverse comparison components preserves cancellation. -/
@[reassoc (attr := simp)] private theorem map_inv_hom_app
    {C D E : Cat.{ch,c}} {f g : C ⟶ D} (e : f ≅ g) (A : C) (H : D ⥤ E) :
    H.map (e.inv.toNatTrans.app A) ≫ H.map (e.hom.toNatTrans.app A) = 𝟙 _ := by
  rw [← H.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app, H.map_id]

variable {B : Type b} {J : Type j} [Category.{bh} B] [Category.{jh} J]
variable (F : CoefficientTheoryFamily B J)

/-- The fixed-coefficient, fixed-theory semantic category. -/
abbrev fiber (R : B) (T : J) : Cat := (F.obj (.mk R)).obj (.mk (Opposite.op T))

/-- Theory interpretation acts on objects and every semantic arrow. -/
def theoryPullback (R : B) {T T' : J} (u : T ⟶ T') : F.fiber R T' ⥤ F.fiber R T :=
  ((F.obj (.mk R)).map u.op.toLoc).toFunctor

/-- Coefficient change acts on objects and every semantic arrow. -/
def coefficientChange {R S : B} (b : R ⟶ S) (T : J) : F.fiber R T ⥤ F.fiber S T :=
  ((F.map b.toLoc).app (.mk (Opposite.op T))).toFunctor

/-- Setting 7.1 unit construction. Reverse the theory pseudofunctor's identity constraint at the
chosen coefficient to obtain the orientation of η. -/
def theoryUnit (R : B) (T : J) :
    𝟭 (F.fiber R T) ≅ F.theoryPullback R (𝟙 T) :=
  (Cat.Hom.toNatIso ((F.obj (.mk R)).mapId (.mk (Opposite.op T)))).symm

/-- Setting 7.1's theory composition `κ : u* v* ≅ (vu)*`. -/
def theoryComposition (R : B) {T T' T'' : J} (u : T ⟶ T') (v : T' ⟶ T'') :
    F.theoryPullback R v ⋙ F.theoryPullback R u ≅ F.theoryPullback R (u ≫ v) :=
  (Cat.Hom.toNatIso ((F.obj (.mk R)).mapComp v.op.toLoc u.op.toLoc)).symm

/-- Setting 7.1 coefficient helper. Evaluating both modification directions and their inverse laws
at one theory supplies a fiberwise comparison. -/
def modificationAt {G H : Pseudofunctor (LocallyDiscrete Jᵒᵖ) Cat}
    {α β : G ⟶ H} (e : α ≅ β) (T : J) :
    α.app (.mk (Opposite.op T)) ≅ β.app (.mk (Opposite.op T)) where
  hom := e.hom.as.app (.mk (Opposite.op T))
  inv := e.inv.as.app (.mk (Opposite.op T))
  hom_inv_id := by
    exact congrArg (fun η : α ⟶ α => η.as.app (.mk (Opposite.op T))) e.hom_inv_id
  inv_hom_id := by
    exact congrArg (fun η : β ⟶ β => η.as.app (.mk (Opposite.op T))) e.inv_hom_id

/-- The coefficient unit comparison on the fixed-theory semantic category. -/
def coefficientUnit (R : B) (T : J) :
    F.coefficientChange (𝟙 R) T ≅ 𝟭 (F.fiber R T) :=
  Cat.Hom.toNatIso (modificationAt (F.mapId (.mk R)) T)

/-- The coefficient composition comparison on every semantic arrow. -/
def coefficientComposition {R S E : B} (b : R ⟶ S) (c : S ⟶ E) (T : J) :
    F.coefficientChange b T ⋙ F.coefficientChange c T ≅
    F.coefficientChange (b ≫ c) T :=
  (Cat.Hom.toNatIso (modificationAt (F.mapComp b.toLoc c.toLoc) T)).symm

/-- Setting 7.1's interchange comparison `χ`, with its actual action on all maps. -/
def interchange {R S : B} (b : R ⟶ S) {T T' : J} (u : T ⟶ T') :
    F.theoryPullback R u ⋙ F.coefficientChange b T ≅
      F.coefficientChange b T' ⋙ F.theoryPullback S u :=
  Cat.Hom.toNatIso ((F.map b.toLoc).naturality u.op.toLoc)

/-- The interchange is natural for every structure-preserving state map. -/
theorem interchange_naturality {R S : B} (b : R ⟶ S) {T T' : J} (u : T ⟶ T')
    {A A' : F.fiber R T'} (h : A ⟶ A') :
    (F.theoryPullback R u ⋙ F.coefficientChange b T).map h ≫
      (F.interchange b u).hom.app A' =
      (F.interchange b u).hom.app A ≫
        (F.coefficientChange b T' ⋙ F.theoryPullback S u).map h :=
  (F.interchange b u).hom.naturality h

/-- `χ` commutes with the unit of theory interpretation. -/
theorem interchange_theoryUnit {R S : B} (b : R ⟶ S) (T : J) (A : F.fiber R T) :
    (F.coefficientChange b T).map ((F.theoryUnit R T).hom.app A) ≫
      (F.interchange b (𝟙 T)).hom.app A =
      (F.theoryUnit S T).hom.app ((F.coefficientChange b T).obj A) := by
  simp [theoryUnit, coefficientChange, interchange,
    Pseudofunctor.StrongTrans.naturality_id_hom]

/-- The triangle identity for inserting the source theory unit. -/
theorem theoryUnit_left (R : B) {T T' : J} (u : T ⟶ T') (A : F.fiber R T') :
    (F.theoryUnit R T).hom.app ((F.theoryPullback R u).obj A) ≫
      (F.theoryComposition R (𝟙 T) u).hom.app A ≫
      eqToHom (congrArg (fun f : T ⟶ T' => (F.theoryPullback R f).obj A)
        (Category.id_comp u)) = 𝟙 _ := by
  simp [theoryUnit, theoryComposition, theoryPullback,
    Pseudofunctor.mapComp_id_right_inv, Category.assoc]

/-- The triangle identity for inserting the target theory unit. -/
theorem theoryUnit_right (R : B) {T T' : J} (u : T ⟶ T') (A : F.fiber R T') :
    (F.theoryPullback R u).map ((F.theoryUnit R T').hom.app A) ≫
      (F.theoryComposition R u (𝟙 T')).hom.app A ≫
      eqToHom (congrArg (fun f : T ⟶ T' => (F.theoryPullback R f).obj A)
        (Category.comp_id u)) = 𝟙 _ := by
  simp [theoryUnit, theoryComposition, theoryPullback,
    Pseudofunctor.mapComp_id_left_inv, Category.assoc]

/-- Setting 7.1's pentagon, written on the actual state objects. -/
theorem theoryComposition_pentagon (R : B) {T₀ T₁ T₂ T₃ : J}
    (u : T₀ ⟶ T₁) (v : T₁ ⟶ T₂) (w : T₂ ⟶ T₃) (A : F.fiber R T₃) :
    (F.theoryPullback R u).map ((F.theoryComposition R v w).hom.app A) ≫
      (F.theoryComposition R u (v ≫ w)).hom.app A =
      (F.theoryComposition R u v).hom.app ((F.theoryPullback R w).obj A) ≫
        (F.theoryComposition R (u ≫ v) w).hom.app A ≫
        eqToHom (congrArg (fun f : T₀ ⟶ T₃ => (F.theoryPullback R f).obj A)
          (Category.assoc u v w)) := by
  simpa [theoryComposition, theoryPullback, Category.assoc] using
    NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans
      ((F.obj (.mk R)).mapComp_assoc_left_inv w.op.toLoc v.op.toLoc u.op.toLoc)) A

/-- `χ` commutes with composition of theory interpretations. -/
theorem interchange_theoryComposition {R S : B} (b : R ⟶ S)
    {T₀ T₁ T₂ : J} (u : T₀ ⟶ T₁) (v : T₁ ⟶ T₂) (A : F.fiber R T₂) :
    (F.coefficientChange b T₀).map ((F.theoryComposition R u v).hom.app A) ≫
      (F.interchange b (u ≫ v)).hom.app A =
      (F.interchange b u).hom.app ((F.theoryPullback R v).obj A) ≫
        (F.theoryPullback S u).map ((F.interchange b v).hom.app A) ≫
        (F.theoryComposition S u v).hom.app ((F.coefficientChange b T₂).obj A) := by
  simp [theoryComposition, theoryPullback, coefficientChange, interchange,
    Pseudofunctor.StrongTrans.naturality_comp_hom]

/-- `χ` commutes with the coefficient identity comparison. -/
theorem interchange_coefficientUnit (R : B) {T T' : J} (u : T ⟶ T') (A : F.fiber R T') :
    (F.coefficientUnit R T).hom.app ((F.theoryPullback R u).obj A) =
      (F.interchange (𝟙 R) u).hom.app A ≫
        (F.theoryPullback R u).map ((F.coefficientUnit R T').hom.app A) := by
  simpa [coefficientUnit, modificationAt, theoryPullback, coefficientChange,
    interchange] using
    (NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans
      ((F.mapId (.mk R)).hom.as.naturality u.op.toLoc)) A)

/-- `χ` commutes with the coefficient composition comparison. -/
theorem interchange_coefficientComposition {R S E : B} (b : R ⟶ S) (c : S ⟶ E)
    {T T' : J} (u : T ⟶ T') (A : F.fiber R T') :
    (F.coefficientComposition b c T).hom.app ((F.theoryPullback R u).obj A) ≫
      (F.interchange (b ≫ c) u).hom.app A =
      (F.coefficientChange c T).map ((F.interchange b u).hom.app A) ≫
        (F.interchange c u).hom.app ((F.coefficientChange b T').obj A) ≫
        (F.theoryPullback E u).map ((F.coefficientComposition b c T').hom.app A) := by
  have h := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans
    ((F.mapComp b.toLoc c.toLoc).inv.as.naturality u.op.toLoc)) A
  change
    ((F.mapComp b.toLoc c.toLoc).inv.as.app (.mk (Opposite.op T))).toNatTrans.app
        ((F.theoryPullback R u).obj A) ≫
      ((F.map (b.toLoc ≫ c.toLoc)).naturality u.op.toLoc).hom.toNatTrans.app A =
    (((F.map b.toLoc) ≫ (F.map c.toLoc)).naturality u.op.toLoc).hom.toNatTrans.app A ≫
      (F.theoryPullback E u).map
        (((F.mapComp b.toLoc c.toLoc).inv.as.app (.mk (Opposite.op T'))).toNatTrans.app A)
    at h
  simpa [coefficientComposition, modificationAt, theoryPullback, coefficientChange,
    interchange, Pseudofunctor.StrongTrans.vcomp, Oplax.StrongTrans.vcomp,
    Category.assoc] using h

/-- Coefficient-change functors send changes and all comparison squares by
the same endpointwise functor, as required by Construction 7.4. -/
def changeTransport {R S : B} (b : R ⟶ S) (T : J) :
    ChangeGroupoid (F.fiber R T) ⥤ ChangeGroupoid (F.fiber S T) :=
  mapChanges (F.coefficientChange b T)

end CoefficientTheoryFamily

/-- The set family recovers the existing full model category, not a selected
class of its morphisms. -/
theorem setCoefficientFamily_fiber (B : Type b) [Category.{bh} B] (R : B) (T : Theory.{j}) :
    (setCoefficientFamily B).fiber R T = Cat.of (Model T) := rfl

/-- Coefficients do not alter any state map in the set realization. -/
theorem setCoefficientFamily_change (B : Type b) [Category.{bh} B]
    {R S : B} (b : R ⟶ S) (T : Theory.{j}) :
    (setCoefficientFamily B).coefficientChange b T = 𝟭 (Model T) := rfl

/-- Set theory interpretation is exactly the quotient-independent pullback
of Theorem 2.4, including its action on every structural map. -/
theorem setCoefficientFamily_pullback (B : Type b) [Category.{bh} B] (R : B)
    {T T' : Theory.{j}} (u : T ⟶ T') :
    (setCoefficientFamily B).theoryPullback R u = Theory.modelPullback u := rfl

end SHIGURE.SemanticChanges
