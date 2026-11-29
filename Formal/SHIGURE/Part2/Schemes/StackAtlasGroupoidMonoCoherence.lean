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

/-- On arbitrary scheme arrows, an ambient action identifies the pulled
embedding square over a structural identity. The original monomorphism then
forces the source unit through the native pseudofunctor unit. -/
private theorem unit_of_embedding_at {F : StackGeometry.SchemePF.{u}}
    {X Z : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (B : StackAtlasModuleAction F x) (M : Q.obj (.mk (op X))) (m : M ⟶ B.module)
    (s t : Z ⟶ X)
    (θ : (Q.map s.op.toLoc).toFunctor.obj M ⟶ (Q.map t.op.toLoc).toFunctor.obj M)
    (ξ : (F.map s.op.toLoc).toFunctor.obj x ⟶ (F.map t.op.toLoc).toFunctor.obj x)
    (square : (Q.map s.op.toLoc).toFunctor.map m ≫ B.hom s t ξ =
      θ ≫ (Q.map t.op.toLoc).toFunctor.map m)
    (u : X ⟶ Z) (us : u ≫ s = 𝟙 X) (ut : u ≫ t = 𝟙 X)
    (structuralUnit : pullHom ξ u (𝟙 X) (𝟙 X) us ut = 𝟙 _)
    (mono : Mono m) : pullHom θ u (𝟙 X) (𝟙 X) us ut = 𝟙 _ := by
  letI := mono
  have h := pullHom_embedding_comm (P := Q) M B.module m s t θ (B.hom s t ξ) square
    u (𝟙 X) (𝟙 X) us ut
  rw [B.pullHom_hom, structuralUnit, B.hom_id, Category.comp_id] at h
  exact cancel_identity_pullback (Q.map (𝟙 X).op.toLoc).toFunctor
    (Cat.Hom.toNatIso (Q.mapId (.mk (op X)))) m _ h.symm

/-- On arbitrary scheme arrows, the ambient action transfers a structural
composition identity to the source comparison. Only the embedding at the
last original composite is cancelled; all three squares are actual pullbacks
of the single original embedding square. -/
private theorem cocycle_of_embedding_at {F : StackGeometry.SchemePF.{u}}
    {X Z Y : Scheme.{u}} {x : StackGeometry.Fiber F X}
    (B : StackAtlasModuleAction F x) (M : Q.obj (.mk (op X))) (m : M ⟶ B.module)
    (s t : Z ⟶ X)
    (θ : (Q.map s.op.toLoc).toFunctor.obj M ⟶ (Q.map t.op.toLoc).toFunctor.obj M)
    (ξ : (F.map s.op.toLoc).toFunctor.obj x ⟶ (F.map t.op.toLoc).toFunctor.obj x)
    (square : (Q.map s.op.toLoc).toFunctor.map m ≫ B.hom s t ξ =
      θ ≫ (Q.map t.op.toLoc).toFunctor.map m)
    (g h k : Y ⟶ Z) (a b c : Y ⟶ X)
    (ha : g ≫ s = a) (hb : g ≫ t = b) (hb' : h ≫ s = b) (hc : h ≫ t = c)
    (ha' : k ≫ s = a) (hc' : k ≫ t = c)
    (structuralComp : pullHom ξ k a c ha' hc' =
      pullHom ξ g a b ha hb ≫ pullHom ξ h b c hb' hc)
    (lastMono : Mono ((Q.map c.op.toLoc).toFunctor.map m)) :
    pullHom θ g a b ha hb ≫ pullHom θ h b c hb' hc = pullHom θ k a c ha' hc' := by
  letI := lastMono
  have h12 := pullHom_embedding_comm (P := Q) M B.module m s t θ (B.hom s t ξ) square
    g a b ha hb
  have h23 := pullHom_embedding_comm (P := Q) M B.module m s t θ (B.hom s t ξ) square
    h b c hb' hc
  have h13 := pullHom_embedding_comm (P := Q) M B.module m s t θ (B.hom s t ξ) square
    k a c ha' hc'
  rw [B.pullHom_hom] at h12 h23 h13
  rw [structuralComp] at h13
  exact composite_of_monic_last _ _ _ _ _ _ _ _ _ h12 h23 h13 (B.hom_comp a b c _ _)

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
    pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (unit R) (𝟙 X) (𝟙 X)
      (unit_source R) (unit_target R) = 𝟙 _ := by
  exact unit_of_embedding_at B M m (source R) (target R) θ.hom (universalIso R).hom
    square (unit R) (unit_source R) (unit_target R) (unit_arrow R) mono

/-- The original composition equation required by `ofDescent` follows from
the single relation square and the ambient action law. Monicity is required
only for the actual last composite on the original composable-pair scheme. -/
theorem cocycle_of_mono_embedding
    (lastMono : Mono ((Q.map
      (pullback.snd (target R) (source R) ≫ target R).op.toLoc).toFunctor.map m)) :
    pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.fst (target R) (source R))
          (pullback.fst (target R) (source R) ≫ source R)
          (pullback.fst (target R) (source R) ≫ target R) rfl rfl ≫
        pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (pullback.snd (target R) (source R))
          (pullback.fst (target R) (source R) ≫ target R)
          (pullback.snd (target R) (source R) ≫ target R) pullback.condition.symm rfl =
      pullHom (F := Q) (M₁ := M) (M₂ := M) θ.hom (composition R)
        (pullback.fst (target R) (source R) ≫ source R)
        (pullback.snd (target R) (source R) ≫ target R)
        (composition_source R) (composition_target R) := by
  exact cocycle_of_embedding_at (Y := pullback (target R) (source R))
    B M m (source R) (target R) θ.hom (universalIso R).hom square
    (pullback.fst (target R) (source R)) (pullback.snd (target R) (source R)) (composition R)
    (pullback.fst (target R) (source R) ≫ source R)
    (pullback.fst (target R) (source R) ≫ target R)
    (pullback.snd (target R) (source R) ≫ target R)
    rfl rfl pullback.condition.symm rfl (composition_source R) (composition_target R)
    (composition_arrow R) lastMono

end SHIGURE.SchemeDescent.StackAtlasGroupoidAction
