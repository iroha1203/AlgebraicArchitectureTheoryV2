import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoidAction

/-! # Original groupoid coherence forced by an ambient monomorphism

A source comparison on the original represented atlas relation acquires its
unit and composition laws from one square with an existing ambient action.
The unit uses the original monomorphism. Composition uses monicity only after
the actual last composite on the composable-pair scheme.

## Implementation notes

Pullback of the embedding square is first proved for arbitrary pseudofunctors.
The represented unit and composition classify the actual structural identity
and composite. The ambient action laws and ordinary categorical cancellation
then give exactly the two equations required by `ofDescent`.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.StackAtlasGroupoidAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open StackGeometry.AtlasGroupoid
universe u v a b

/-- A natural identification with the identity functor permits cancellation
of an original monomorphism after the native identity pullback. -/
private theorem cancel_identity_pullback {D : Type a} [Category.{b} D]
    (G : D ⥤ D) (e : G ≅ 𝟭 D) {M C : D} (m : M ⟶ C) [Mono m]
    (z : G.obj M ⟶ G.obj M) (square : z ≫ G.map m = G.map m) : z = 𝟙 _ := by
  have natural : G.map m ≫ e.hom.app C = e.hom.app M ≫ m := e.hom.naturality m
  apply (cancel_mono (e.hom.app M)).1
  apply (cancel_mono m).1
  calc
    (z ≫ e.hom.app M) ≫ m = (z ≫ G.map m) ≫ e.hom.app C := by
      rw [Category.assoc, ← natural, ← Category.assoc]
    _ = G.map m ≫ e.hom.app C := by rw [square]
    _ = (𝟙 _ ≫ e.hom.app M) ≫ m := by rw [natural, Category.id_comp]

/-- Three squares with an existing ambient composite force the original
composite, using monicity of its actual last embedding only. -/
private theorem composite_of_monic_last {D : Type a} [Category.{b} D]
    {M N P A B C : D} (x : M ⟶ N) (y : N ⟶ P) (z : M ⟶ P)
    (m : M ⟶ A) (n : N ⟶ B) (p : P ⟶ C) [Mono p]
    (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C)
    (hx : m ≫ a = x ≫ n) (hy : n ≫ b = y ≫ p)
    (hz : m ≫ c = z ≫ p) (hc : a ≫ b = c) : x ≫ y = z := by
  apply (cancel_mono p).1
  calc
    (x ≫ y) ≫ p = x ≫ (n ≫ b) := by rw [Category.assoc, hy]
    _ = (m ≫ a) ≫ b := by rw [← Category.assoc, hx]
    _ = m ≫ c := by rw [Category.assoc, hc]
    _ = z ≫ p := hz

/-- The original embedding square pulls back through the actual native
composition comparisons. This is proved before specializing to module sheaves. -/
private theorem pullHom_embedding_comm {C : Type u} [Category.{v} C]
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
    {X Z Y : C} (M N : P.obj (.mk (op X))) (m : M ⟶ N) (s t : Z ⟶ X)
    (φ : (P.map s.op.toLoc).toFunctor.obj M ⟶ (P.map t.op.toLoc).toFunctor.obj M)
    (ψ : (P.map s.op.toLoc).toFunctor.obj N ⟶ (P.map t.op.toLoc).toFunctor.obj N)
    (square : (P.map s.op.toLoc).toFunctor.map m ≫ ψ =
      φ ≫ (P.map t.op.toLoc).toFunctor.map m)
    (g : Y ⟶ Z) (a b : Y ⟶ X) (ha : g ≫ s = a) (hb : g ≫ t = b) :
    (P.map a.op.toLoc).toFunctor.map m ≫ pullHom ψ g a b ha hb =
      pullHom φ g a b ha hb ≫ (P.map b.op.toLoc).toFunctor.map m := by
  let A := Cat.Hom.toNatIso (P.mapComp' s.op.toLoc g.op.toLoc a.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))
  let B := Cat.Hom.toNatIso (P.mapComp' t.op.toLoc g.op.toLoc b.op.toLoc
    (congrArg (fun k => k.op.toLoc) hb))
  let K := (P.map g.op.toLoc).toFunctor
  have hm : (P.map a.op.toLoc).toFunctor.map m ≫ A.hom.app N =
      A.hom.app M ≫ K.map ((P.map s.op.toLoc).toFunctor.map m) := A.hom.naturality m
  have hn : K.map ((P.map t.op.toLoc).toFunctor.map m) ≫ B.inv.app N =
      B.inv.app M ≫ (P.map b.op.toLoc).toFunctor.map m := B.inv.naturality m
  change (P.map a.op.toLoc).toFunctor.map m ≫
      (A.hom.app N ≫ K.map ψ ≫ B.inv.app N) =
    (A.hom.app M ≫ K.map φ ≫ B.inv.app M) ≫ (P.map b.op.toLoc).toFunctor.map m
  simp only [Category.assoc]
  rw [← Category.assoc, hm, Category.assoc, ← K.map_comp_assoc, square,
    K.map_comp, Category.assoc, hn]

/-- The actual quasi-coherent module pseudofunctor used by atlas actions. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Regard an atlas module action as a coefficient action in the quasi-coherent fibers. -/
private def coefficientAction {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : StackGeometry.Fiber F X} (B : StackAtlasModuleAction F x) : CoefficientAction Q F x where
  module := B.module
  hom := B.hom
  hom_id := B.hom_id
  hom_comp := B.hom_comp
  pullHom_hom := B.pullHom_hom

/-- The coefficient map remains monic after pullback to the target of the second
arrow of a composable pair. -/
abbrev MonoOnLastTarget {F P : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : StackGeometry.Fiber F X} (R : Representation F x)
    {M N : P.obj (.mk (op X))} (m : M ⟶ N) : Prop :=
  Mono ((P.map (pullback.snd (target R) (source R) ≫ target R).op.toLoc).toFunctor.map m)

section
variable {P F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (R : Representation F x) (M : P.obj (.mk (op X)))
    (θ : (P.map (source R).op.toLoc).toFunctor.obj M ≅
      (P.map (target R).op.toLoc).toFunctor.obj M)
    (B : CoefficientAction P F x) (m : M ⟶ B.module)
    (square : (P.map (source R).op.toLoc).toFunctor.map m ≫
        B.hom (source R) (target R) (universalIso R).hom =
      θ.hom ≫ (P.map (target R).op.toLoc).toFunctor.map m)

include square

/-- The identity pullback comparison transports the embedding to the original monomorphism. -/
private theorem unit_of_coefficient_embedding (mono : Mono m) : UnitLaw (P := P) R M θ := by
  letI := mono
  have h := pullHom_embedding_comm (P := P) M B.module m (source R) (target R)
    θ.hom (B.hom _ _ (universalIso R).hom) square (unit R) (𝟙 X) (𝟙 X)
    (unit_source R) (unit_target R)
  rw [B.pullHom_hom, unit_arrow, B.hom_id, Category.comp_id] at h
  exact cancel_identity_pullback (P.map (𝟙 X).op.toLoc).toFunctor
    (Cat.Hom.toNatIso (P.mapId (.mk (op X)))) m _ h.symm

/-- Pull the embedding square back along both projections and the composition, then cancel
the embedding at the last target. -/
private theorem cocycle_of_coefficient_embedding
    (lastMono : MonoOnLastTarget (P := P) R m) :
    CocycleLaw (P := P) R M θ := by
  letI := lastMono
  let fst := pullback.fst (target R) (source R)
  let snd := pullback.snd (target R) (source R)
  let a := fst ≫ source R
  let b := fst ≫ target R
  let c := snd ≫ target R
  have h12 := pullHom_embedding_comm (P := P) M B.module m (source R) (target R)
    θ.hom (B.hom _ _ (universalIso R).hom) square fst a b rfl rfl
  have h23 := pullHom_embedding_comm (P := P) M B.module m (source R) (target R)
    θ.hom (B.hom _ _ (universalIso R).hom) square snd b c pullback.condition.symm rfl
  have h13 := pullHom_embedding_comm (P := P) M B.module m (source R) (target R)
    θ.hom (B.hom _ _ (universalIso R).hom) square (composition R) a c
    (composition_source R) (composition_target R)
  rw [B.pullHom_hom] at h12 h23 h13
  rw [composition_arrow] at h13
  exact composite_of_monic_last _ _ _ _ _ _ _ _ _ h12 h23 h13
    (B.hom_comp a b c (firstIso R).hom (secondIso R).hom)

end

variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (R : Representation F x) (M : Q.obj (.mk (op X)))
    (θ : (Q.map (source R).op.toLoc).toFunctor.obj M ≅
      (Q.map (target R).op.toLoc).toFunctor.obj M)
    (B : StackAtlasModuleAction F x) (m : M ⟶ B.module)
    (square : (Q.map (source R).op.toLoc).toFunctor.map m ≫
        B.hom (source R) (target R) (universalIso R).hom =
      θ.hom ≫ (Q.map (target R).op.toLoc).toFunctor.map m)

include square

/-- The original unit equation required by `ofDescent` follows from the
single relation square and the original monomorphism. The identity pullback
is handled by the native pseudofunctor unit, without flatness of the unit map. -/
theorem unit_of_mono_embedding (mono : Mono m) :
    UnitLaw (P := Q) R M θ :=
  unit_of_coefficient_embedding (P := Q) R M θ (coefficientAction B) m square mono

/-- The original composition equation required by `ofDescent` follows from
the single relation square and the ambient action law. Monicity is required
only for the actual last composite on the original composable-pair scheme. -/
theorem cocycle_of_mono_embedding
    (lastMono : MonoOnLastTarget (P := Q) R m) :
    CocycleLaw (P := Q) R M θ :=
  cocycle_of_coefficient_embedding (P := Q) R M θ (coefficientAction B) m square lastMono

end SHIGURE.SchemeDescent.StackAtlasGroupoidAction
