import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoid
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleMaps
import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasAction

/-! # Ordinary groupoid descent gives an action on every atlas test

A quasi-coherent module on the original atlas, its comparison on the actual
represented relation, and its ordinary unit and cocycle determine the action
on every scheme test. The source modules are pulled back in full.
-/


noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open StackGeometry.AtlasGroupoid
open scoped Pseudofunctor.StrongTrans
universe u
/-- The pseudofunctor of quasi-coherent scheme modules supplies the coefficient fibers and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

namespace StackAtlasGroupoidAction

/-- An identity comparison along the unit remains the identity after restriction to any atlas test. -/
private theorem pullback_unit {P : StackGeometry.SchemePF.{u}} {X G : Scheme.{u}}
    (N : P.obj (.mk (op X))) (s t : G ⟶ X) (u : X ⟶ G)
    (us : u ≫ s = 𝟙 X) (ut : u ≫ t = 𝟙 X)
    (θ : (P.map s.op.toLoc).toFunctor.obj N ≅ (P.map t.op.toLoc).toFunctor.obj N)
    (hu : pullIso (F := P) (x := N) θ u (𝟙 X) (𝟙 X) us ut = Iso.refl _)
    {Y : Scheme.{u}} (a : Y ⟶ X) :
    pullIso (F := P) (x := N) θ (a ≫ u) a a
      (by rw [Category.assoc, us, Category.comp_id])
      (by rw [Category.assoc, ut, Category.comp_id]) = Iso.refl _ := by
  have h := congrArg (fun e : (P.map (𝟙 X).op.toLoc).toFunctor.obj N ≅
      (P.map (𝟙 X).op.toLoc).toFunctor.obj N =>
        pullIso (F := P) (x := N) e a a a (Category.comp_id a) (Category.comp_id a)) hu
  change pullIso (F := P) (x := N)
    (pullIso (F := P) (x := N) θ u (𝟙 X) (𝟙 X) us ut) a a a
      (Category.comp_id a) (Category.comp_id a) =
    pullIso (F := P) (x := N) (Iso.refl _) a a a (Category.comp_id a) (Category.comp_id a) at h
  rw [pullIso_pullIso, pullIso_refl] at h
  exact h

/-- Restricting the cocycle along a composable pair equates the two successive comparisons with the comparison along their composite. -/
private theorem pullback_cocycle {P : StackGeometry.SchemePF.{u}} {X G : Scheme.{u}}
    (N : P.obj (.mk (op X))) (s t : G ⟶ X)
    (m : pullback t s ⟶ G)
    (ms : m ≫ s = pullback.fst t s ≫ s) (mt : m ≫ t = pullback.snd t s ≫ t)
    (θ : (P.map s.op.toLoc).toFunctor.obj N ≅ (P.map t.op.toLoc).toFunctor.obj N)
    (hc : pullIso (F := P) (x := N) θ (pullback.fst t s) _ _ rfl rfl ≪≫
        pullIso (F := P) (x := N) θ (pullback.snd t s) _ _ pullback.condition.symm rfl =
      pullIso (F := P) (x := N) θ m _ _ ms mt)
    {Y : Scheme.{u}} (g h : Y ⟶ G) (w : g ≫ t = h ≫ s) (a b c : Y ⟶ X)
    (ga : g ≫ s = a) (gb : g ≫ t = b) (hb : h ≫ s = b) (hc' : h ≫ t = c) :
    pullIso (F := P) (x := N) θ g a b ga gb ≪≫
      pullIso (F := P) (x := N) θ h b c hb hc' =
    pullIso (F := P) (x := N) θ (pullback.lift g h w ≫ m) a c
      (by rw [Category.assoc, ms, ← Category.assoc, pullback.lift_fst, ga])
      (by rw [Category.assoc, mt, ← Category.assoc, pullback.lift_snd, hc']) := by
  let p := pullback.lift g h w
  have pf : p ≫ pullback.fst t s = g := pullback.lift_fst _ _ _
  have ps : p ≫ pullback.snd t s = h := pullback.lift_snd _ _ _
  have pa : p ≫ (pullback.fst t s ≫ s) = a := by rw [← Category.assoc, pf, ga]
  have pb : p ≫ (pullback.fst t s ≫ t) = b := by rw [← Category.assoc, pf, gb]
  have pc : p ≫ (pullback.snd t s ≫ t) = c := by rw [← Category.assoc, ps, hc']
  let e₁ := pullIso (F := P) (x := N) θ (pullback.fst t s) _ _ rfl rfl
  let e₂ := pullIso (F := P) (x := N) θ (pullback.snd t s) _ _ pullback.condition.symm rfl
  let e₃ := pullIso (F := P) (x := N) θ m _ _ ms mt
  have he := congrArg (fun e :
      (P.map (pullback.fst t s ≫ s).op.toLoc).toFunctor.obj N ≅
        (P.map (pullback.snd t s ≫ t).op.toLoc).toFunctor.obj N =>
      pullIso (F := P) (x := N) e p a c pa pc) hc
  change pullIso (F := P) (x := N) (e₁ ≪≫ e₂) p a c pa pc =
    pullIso (F := P) (x := N) e₃ p a c pa pc at he
  rw [pullIso_trans _ _ p a b c pa pb pc] at he
  have h₁ : pullIso (F := P) (x := N) e₁ p a b pa pb =
      pullIso (F := P) (x := N) θ g a b ga gb := by
    unfold e₁
    rw [pullIso_pullIso]
    exact pullIso_congr θ pf a b _ _ ga gb
  have h₂ : pullIso (F := P) (x := N) e₂ p b c pb pc =
      pullIso (F := P) (x := N) θ h b c hb hc' := by
    unfold e₂
    rw [pullIso_pullIso]
    exact pullIso_congr θ ps b c _ _ hb hc'
  rw [h₁, h₂] at he
  unfold e₃ at he
  rw [pullIso_pullIso] at he
  exact he

variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (R : Representation F x)

section Classified
variable {P : StackGeometry.SchemePF.{u}} (M : P.obj (.mk (op X)))
    (θ : (P.map (source R).op.toLoc).toFunctor.obj M ≅
      (P.map (target R).op.toLoc).toFunctor.obj M)

/-- The original atlas module comparison on a structural isomorphism is its
full pullback along the classifying map of the actual represented relation. -/
def classifiedIso {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    (P.map a.op.toLoc).toFunctor.obj M ≅ (P.map b.op.toLoc).toFunctor.obj M :=
  pullIso (F := P) (x := M) θ (classify R a b α) a b
    (classify_source R a b α) (classify_target R a b α)

/-- The unit equation makes the comparison classified by an identity structural arrow the identity. -/
private theorem classifiedIso_identity
    (hu : pullIso (F := P) (x := M) θ (unit R) (𝟙 X) (𝟙 X)
      (unit_source R) (unit_target R) = Iso.refl _)
    {Y : Scheme.{u}} (a : Y ⟶ X) :
    classifiedIso R M θ a a (Iso.refl _) = Iso.refl _ := by
  unfold classifiedIso
  have h := pullIso_congr (F := P) (x := M) θ (classify_identity R a) a a
    (classify_source R a a (Iso.refl _)) (classify_target R a a (Iso.refl _))
    (by rw [Category.assoc, unit_source R, Category.comp_id])
    (by rw [Category.assoc, unit_target R, Category.comp_id])
  exact h.trans (pullback_unit M (source R) (target R) (unit R)
    (unit_source R) (unit_target R) θ hu a)

/-- Restricting a classified module comparison equals the comparison classified by the restricted structural isomorphism. -/
private theorem classifiedIso_pullback {Y Z : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    pullIso (F := P) (x := M) (classifiedIso R M θ a b α) g ga gb ha hb =
      classifiedIso R M θ ga gb (pullIso (F := F) (x := x) α g ga gb ha hb) := by
  unfold classifiedIso
  rw [pullIso_pullIso]
  exact pullIso_congr (F := P) (x := M) θ
    (classify_pullback R a b α g ga gb ha hb).symm ga gb _ _ _ _

/-- The relation cocycle makes successive classified comparisons equal the comparison for the composite structural isomorphism. -/
private theorem classifiedIso_comp
    (hc : pullIso (F := P) (x := M) θ (pullback.fst (target R) (source R)) _ _ rfl rfl ≪≫
        pullIso (F := P) (x := M) θ (pullback.snd (target R) (source R)) _ _
          pullback.condition.symm rfl =
      pullIso (F := P) (x := M) θ (composition R) _ _
        (composition_source R) (composition_target R))
    {Y : Scheme.{u}} (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ≅ (F.map c.op.toLoc).toFunctor.obj x) :
    classifiedIso R M θ a b α ≪≫ classifiedIso R M θ b c β =
      classifiedIso R M θ a c (α ≪≫ β) := by
  let g := classify R a b α
  let h := classify R b c β
  have w : g ≫ target R = h ≫ source R :=
    (classify_target R a b α).trans (classify_source R b c β).symm
  have he := pullback_cocycle M (source R) (target R) (composition R)
    (composition_source R) (composition_target R) θ hc g h w a b c
    (classify_source R a b α) (classify_target R a b α)
    (classify_source R b c β) (classify_target R b c β)
  have hg := pullIso_congr (F := P) (x := M) θ (classify_comp R a b c α β).symm
    a c
      (by rw [Category.assoc, composition_source R, ← Category.assoc, pair_fst, classify_source])
      (by rw [Category.assoc, composition_target R, ← Category.assoc, pair_snd, classify_target])
      (classify_source R a c (α ≪≫ β)) (classify_target R a c (α ≪≫ β))
  exact he.trans hg

/-- Under the unit equation, the forward map of the classified identity comparison is the identity morphism. -/
private theorem classifiedHom_identity
    (hu : pullIso (F := P) (x := M) θ (unit R) (𝟙 X) (𝟙 X)
      (unit_source R) (unit_target R) = Iso.refl _)
    {Y : Scheme.{u}} (a : Y ⟶ X) :
    (classifiedIso R M θ a a (Iso.refl _)).hom = 𝟙 _ := by
  exact congrArg Iso.hom (classifiedIso_identity R M θ hu a)

/-- Pullback of the forward classified map is the forward map classified by the pulled structural isomorphism. -/
private theorem classifiedHom_pullback {Y Z : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    pullHom (classifiedIso R M θ a b α).hom g ga gb ha hb =
      (classifiedIso R M θ ga gb (pullIso (F := F) (x := x) α g ga gb ha hb)).hom := by
  exact congrArg Iso.hom (classifiedIso_pullback R M θ a b α g ga gb ha hb)

/-- Under the cocycle equation, successive forward classified maps compose to the map for the composite structural isomorphism. -/
private theorem classifiedHom_comp
    (hc : pullIso (F := P) (x := M) θ (pullback.fst (target R) (source R)) _ _ rfl rfl ≪≫
        pullIso (F := P) (x := M) θ (pullback.snd (target R) (source R)) _ _
          pullback.condition.symm rfl =
      pullIso (F := P) (x := M) θ (composition R) _ _
        (composition_source R) (composition_target R))
    {Y : Scheme.{u}} (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ≅ (F.map c.op.toLoc).toFunctor.obj x) :
    (classifiedIso R M θ a b α).hom ≫ (classifiedIso R M θ b c β).hom =
      (classifiedIso R M θ a c (α ≪≫ β)).hom := by
  exact congrArg Iso.hom (classifiedIso_comp R M θ hc a b c α β)

end Classified

/-- The groupoid structure promotes a structural arrow between atlas pullbacks to an isomorphism with the same forward map. -/
private def structuralIso (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    {Y : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x := by
  letI := hF Y
  exact asIso α

/-- Promoting an identity structural arrow gives the identity isomorphism. -/
private theorem structuralIso_id (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    {Y : Scheme.{u}} (a : Y ⟶ X) :
    structuralIso (F := F) (x := x) hF (𝟙 ((F.map a.op.toLoc).toFunctor.obj x)) = Iso.refl _ := Iso.ext rfl

/-- Promoting a composite structural arrow agrees with composing the promoted isomorphisms. -/
private theorem structuralIso_comp (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    {Y : Scheme.{u}} {a b c : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ⟶ (F.map c.op.toLoc).toFunctor.obj x) :
    structuralIso (F := F) (x := x) hF (α ≫ β) = structuralIso (F := F) (x := x) hF α ≪≫ structuralIso (F := F) (x := x) hF β := Iso.ext rfl

/-- Promoting a pulled structural arrow agrees with pulling its promoted isomorphism. -/
private theorem structuralIso_pullback (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    {Y Z : Scheme.{u}} {a b : Y ⟶ X}
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    structuralIso (F := F) (x := x) hF (pullHom α g ga gb ha hb) =
      pullIso (F := F) (x := x) (structuralIso (F := F) (x := x) hF α) g ga gb ha hb := Iso.ext rfl

section ActionLaws
variable {P : StackGeometry.SchemePF.{u}} (N : P.obj (.mk (op X)))
    (ψ : (P.map (source R).op.toLoc).toFunctor.obj N ≅
      (P.map (target R).op.toLoc).toFunctor.obj N)

/-- The unit equation makes the map assigned to an identity structural arrow the identity. -/
private theorem actionHom_id (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hu : pullHom ψ.hom (unit R) (𝟙 X) (𝟙 X) (unit_source R) (unit_target R) = 𝟙 _)
    {Y : Scheme.{u}} (a : Y ⟶ X) :
    (classifiedIso R N ψ a a (structuralIso (F := F) (x := x) hF (𝟙 _))).hom = 𝟙 _ := by
  rw [structuralIso_id]
  exact classifiedHom_identity R N ψ (Iso.ext hu) a

/-- The cocycle equation makes the assigned maps preserve composition of structural arrows. -/
private theorem actionHom_comp (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hc : pullHom ψ.hom (pullback.fst (target R) (source R))
          (pullback.fst (target R) (source R) ≫ source R)
          (pullback.fst (target R) (source R) ≫ target R) rfl rfl ≫
        pullHom ψ.hom (pullback.snd (target R) (source R))
          (pullback.fst (target R) (source R) ≫ target R)
          (pullback.snd (target R) (source R) ≫ target R) pullback.condition.symm rfl =
      pullHom ψ.hom (composition R)
        (pullback.fst (target R) (source R) ≫ source R)
        (pullback.snd (target R) (source R) ≫ target R)
        (composition_source R) (composition_target R))
    {Y : Scheme.{u}} (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ⟶ (F.map c.op.toLoc).toFunctor.obj x) :
    (classifiedIso R N ψ a b (structuralIso (F := F) (x := x) hF α)).hom ≫
      (classifiedIso R N ψ b c (structuralIso (F := F) (x := x) hF β)).hom =
    (classifiedIso R N ψ a c (structuralIso (F := F) (x := x) hF (α ≫ β))).hom := by
  rw [structuralIso_comp]
  exact classifiedHom_comp R N ψ (Iso.ext hc) a b c _ _

/-- The assigned map commutes with restriction of both atlas legs and the structural arrow. -/
private theorem actionHom_pullback (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    {Y Z : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Z ⟶ Y) (ga gb : Z ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    pullHom (classifiedIso R N ψ a b (structuralIso (F := F) (x := x) hF α)).hom g ga gb ha hb =
      (classifiedIso R N ψ ga gb (structuralIso (F := F) (x := x) hF (pullHom α g ga gb ha hb))).hom := by
  rw [classifiedHom_pullback, structuralIso_pullback]

/-- On an invertible structural arrow, the assigned map is the pullback of the relation comparison along its classifying map. -/
private theorem actionHom_iso (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    (classifiedIso R N ψ a b (structuralIso (F := F) (x := x) hF α.hom)).hom =
      pullHom ψ.hom (classify R a b α) a b
        (classify_source R a b α) (classify_target R a b α) := by
  have h : structuralIso (F := F) (x := x) hF α.hom = α := Iso.ext rfl
  rw [h]
  rfl

end ActionLaws

/-- An atlas coefficient object with maps on structural arrows, preserving identities, composition, and restriction in a chosen coefficient pseudofunctor. -/
private structure RawAction (P : StackGeometry.SchemePF.{u}) (F : StackGeometry.SchemePF.{u}) {X : Scheme.{u}}
    (x : F.obj (.mk (op X))) where
  module : P.obj (.mk (op X))
  hom {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
      (P.map a.op.toLoc).toFunctor.obj module ⟶ (P.map b.op.toLoc).toFunctor.obj module
  hom_id {Y : Scheme.{u}} (a : Y ⟶ X) : hom a a (𝟙 _) = 𝟙 _
  hom_comp {Y : Scheme.{u}} (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ⟶ (F.map c.op.toLoc).toFunctor.obj x) :
      hom a b α ≫ hom b c β = hom a c (α ≫ β)
  pullHom_hom {Y Y' : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Y' ⟶ Y) (ga gb : Y' ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
      pullHom (hom a b α) g ga gb ha hb = hom ga gb (pullHom α g ga gb ha hb)


/-- Specializing a coefficient action to quasi-coherent modules retains its object, maps, and three compatibility laws. -/
private def toModuleAction (A : RawAction Q F x) : StackAtlasModuleAction F x where
  module := A.module
  hom a b α := A.hom a b α
  hom_id a := A.hom_id a
  hom_comp a b c α β := A.hom_comp a b c α β
  pullHom_hom a b α g ga gb ha hb := A.pullHom_hom a b α g ga gb ha hb

/-- Pulling the relation comparison along classifiers constructs maps on every structural arrow; the unit and cocycle supply the action laws. -/
private def rawOfDescent {P : StackGeometry.SchemePF.{u}}
    (N : P.obj (.mk (op X)))
    (ψ : (P.map (source R).op.toLoc).toFunctor.obj N ≅
      (P.map (target R).op.toLoc).toFunctor.obj N) (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hu : pullHom (F := P) (M₁ := N) (M₂ := N) ψ.hom (unit R) (𝟙 X) (𝟙 X) (unit_source R) (unit_target R) = 𝟙 _)
    (hc : pullHom (F := P) (M₁ := N) (M₂ := N) ψ.hom (pullback.fst (target R) (source R))
          (pullback.fst (target R) (source R) ≫ source R)
          (pullback.fst (target R) (source R) ≫ target R) rfl rfl ≫
        pullHom (F := P) (M₁ := N) (M₂ := N) ψ.hom (pullback.snd (target R) (source R))
          (pullback.fst (target R) (source R) ≫ target R)
          (pullback.snd (target R) (source R) ≫ target R) pullback.condition.symm rfl =
      pullHom (F := P) (M₁ := N) (M₂ := N) ψ.hom (composition R)
        (pullback.fst (target R) (source R) ≫ source R)
        (pullback.snd (target R) (source R) ≫ target R)
        (composition_source R) (composition_target R)) : RawAction P F x where
  module := N
  hom a b α := (classifiedIso (F := F) (x := x) (P := P) R N ψ a b (structuralIso (F := F) (x := x) hF α)).hom
  hom_id a := actionHom_id (F := F) (x := x) (P := P) R N ψ hF hu a
  hom_comp a b c α β := actionHom_comp (F := F) (x := x) (P := P) R N ψ hF hc a b c α β
  pullHom_hom a b α g ga gb ha hb := actionHom_pullback (F := F) (x := x) (P := P) R N ψ hF a b α g ga gb ha hb


variable (M : Q.obj (.mk (op X)))
    (θ : (Q.map (source R).op.toLoc).toFunctor.obj M ≅
      (Q.map (target R).op.toLoc).toFunctor.obj M)

/-- Ordinary descent on the original represented atlas groupoid constructs
an action on every scheme test, by full source-module pullback.
The groupoid-valued hypothesis supplies invertibility of each original arrow;
no flatness of the test scheme or of its classifying map is assumed. -/
def ofDescent (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hu : pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (unit R) (𝟙 X) (𝟙 X) (unit_source R) (unit_target R) = 𝟙 _)
    (hc : pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.fst (target R) (source R))
          (pullback.fst (target R) (source R) ≫ source R)
          (pullback.fst (target R) (source R) ≫ target R) rfl rfl ≫
        pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.snd (target R) (source R))
          (pullback.fst (target R) (source R) ≫ target R)
          (pullback.snd (target R) (source R) ≫ target R) pullback.condition.symm rfl =
      pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (composition R)
        (pullback.fst (target R) (source R) ≫ source R)
        (pullback.snd (target R) (source R) ≫ target R)
        (composition_source R) (composition_target R)) : StackAtlasModuleAction F x := by
  let A : RawAction Q F x := rawOfDescent (F := F) (x := x) (P := Q) R M θ hF hu hc
  exact toModuleAction (F := F) (x := x) A


/-- The generated action has exactly the original atlas module as its source. -/
theorem ofDescent_module (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hu) (hc) : (ofDescent (F := F) (x := x) R M θ hF hu hc).module = M := rfl

/-- On an original invertible structural arrow, the generated action is
exactly pullback of the original relation comparison along its classifier. -/
theorem ofDescent_hom (hF : ∀ Y, IsGroupoid (StackGeometry.Fiber F Y))
    (hu) (hc) {Y : Scheme.{u}} (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x) :
    (ofDescent (F := F) (x := x) R M θ hF hu hc).hom a b α.hom =
      pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (classify R a b α) a b
        (classify_source R a b α) (classify_target R a b α) := by
  exact actionHom_iso (F := F) (x := x) (P := Q) R M θ hF a b α
end StackAtlasGroupoidAction
end SHIGURE.SchemeDescent
