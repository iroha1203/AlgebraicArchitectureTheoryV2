import Formal.SHIGURE.Part2.Schemes.FppfPairwiseModuleDescent

/-! # Pairwise coherence from an ambient descent embedding

An embedding into existing descent data forces the diagonal unit and the
middle-triple cocycle. The compatibility input is imposed only on the original
double overlaps; all testwise compatibility squares are derived by pullback.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite
universe t u v a b

section Elementary

/-- A functor isomorphic to the identity permits cancellation of a mapped monomorphism. -/
private theorem cancel_mapped_identity {D : Type a} [Category.{b} D]
    (G : D ⥤ D) (e : G ≅ 𝟭 D) {A B : D} (m : A ⟶ B) [Mono m]
    (z : G.obj A ⟶ G.obj A) (h : z ≫ G.map m = G.map m) : z = 𝟙 _ := by
  have hnat : G.map m ≫ e.hom.app B = e.hom.app A ≫ m := e.hom.naturality m
  apply (cancel_mono (e.hom.app A)).1
  apply (cancel_mono m).1
  calc
    (z ≫ e.hom.app A) ≫ m = (z ≫ G.map m) ≫ e.hom.app B := by
      rw [Category.assoc, ← hnat, ← Category.assoc]
    _ = G.map m ≫ e.hom.app B := by rw [h]
    _ = (𝟙 _ ≫ e.hom.app A) ≫ m := by
      rw [hnat, Category.id_comp]

/-- Three ambient compatibility squares force a cocycle after a monic last embedding. -/
private theorem cocycle_of_monic_last {D : Type a} [Category.{b} D]
    {A B C A' B' C' : D} (x : A ⟶ B) (y : B ⟶ C) (z : A ⟶ C)
    (m : A ⟶ A') (n : B ⟶ B') (p : C ⟶ C') [Mono p]
    (x' : A' ⟶ B') (y' : B' ⟶ C') (z' : A' ⟶ C')
    (hx : m ≫ x' = x ≫ n) (hy : n ≫ y' = y ≫ p)
    (hz : m ≫ z' = z ≫ p) (hc : x' ≫ y' = z') : x ≫ y = z := by
  apply (cancel_mono p).1
  calc
    (x ≫ y) ≫ p = x ≫ (n ≫ y') := by rw [Category.assoc, hy]
    _ = (m ≫ x') ≫ y' := by rw [← Category.assoc, hx]
    _ = m ≫ z' := by rw [Category.assoc, hc]
    _ = z ≫ p := hz

end Elementary

section PullbackCompatibility
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}

/-- Native composition comparisons carry an original square to every actual pullback map. -/
private theorem pullHom_embedding_square {A B R Y : C}
    {M M' : F.obj (.mk (op A))} {N N' : F.obj (.mk (op B))}
    (m : M ⟶ M') (n : N ⟶ N') (s : R ⟶ A) (t : R ⟶ B)
    (φ : (F.map s.op.toLoc).toFunctor.obj M ⟶ (F.map t.op.toLoc).toFunctor.obj N)
    (ψ : (F.map s.op.toLoc).toFunctor.obj M' ⟶ (F.map t.op.toLoc).toFunctor.obj N')
    (comm : (F.map s.op.toLoc).toFunctor.map m ≫ ψ =
      φ ≫ (F.map t.op.toLoc).toFunctor.map n)
    (g : Y ⟶ R) (a : Y ⟶ A) (b : Y ⟶ B) (ha : g ≫ s = a) (hb : g ≫ t = b) :
    (F.map a.op.toLoc).toFunctor.map m ≫ pullHom ψ g a b ha hb =
      pullHom φ g a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map n := by
  let α := Cat.Hom.toNatIso (F.mapComp' s.op.toLoc g.op.toLoc a.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))
  let β := Cat.Hom.toNatIso (F.mapComp' t.op.toLoc g.op.toLoc b.op.toLoc
    (congrArg (fun k => k.op.toLoc) hb))
  let K := (F.map g.op.toLoc).toFunctor
  have hm : (F.map a.op.toLoc).toFunctor.map m ≫ α.hom.app M' =
      α.hom.app M ≫ K.map ((F.map s.op.toLoc).toFunctor.map m) := α.hom.naturality m
  have hn : K.map ((F.map t.op.toLoc).toFunctor.map n) ≫ β.inv.app N' =
      β.inv.app N ≫ (F.map b.op.toLoc).toFunctor.map n := β.inv.naturality n
  change (F.map a.op.toLoc).toFunctor.map m ≫
      (α.hom.app M' ≫ K.map ψ ≫ β.inv.app N') =
    (α.hom.app M ≫ K.map φ ≫ β.inv.app N) ≫
      (F.map b.op.toLoc).toFunctor.map n
  simp only [Category.assoc]
  rw [← Category.assoc, hm, Category.assoc, ← K.map_comp_assoc, comm,
    K.map_comp, Category.assoc, hn]

end PullbackCompatibility

section Pairwise
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  (M : ∀ i, F.obj (.mk (op (U i))))
  (θ : ∀ i j, (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.obj (M i) ≅
    (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.obj (M j))
  (E : F.DescentData f) (m : ∀ i, M i ⟶ E.obj i)
  (comm : ∀ i j,
    (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m i) ≫
      (descentOverlapIso E i j).hom =
    (θ i j).hom ≫ (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m j))

include comm

/-- The original pair square determines the ambient embedding square along any map to that pair. -/
theorem pairwiseEmbedding_pullHom_comm {Y : C} (q : Y ⟶ X) {i j : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (g : Y ⟶ pullback (f i) (f j))
    (hga : g ≫ pullback.fst (f i) (f j) = a)
    (hgb : g ≫ pullback.snd (f i) (f j) = b) :
    (F.map a.op.toLoc).toFunctor.map (m i) ≫ E.hom q a b ha hb =
      pullHom (θ i j).hom g a b hga hgb ≫ (F.map b.op.toLoc).toFunctor.map (m j) := by
  have h := pullHom_embedding_square (m i) (m j) _ _ (θ i j).hom
    (descentOverlapIso E i j).hom (comm i j) g a b hga hgb
  have he : pullHom (descentOverlapIso E i j).hom g a b hga hgb =
      E.hom q a b ha hb := by
    exact E.pullHom_hom g _ q (by rw [← Category.assoc, hga, ha])
      _ _ rfl pullback.condition.symm a b hga hgb
  rw [he] at h
  exact h

/-- The diagonal unit is forced by the original monic chart embeddings. -/
theorem pairwiseUnit_of_mono_embedding [∀ i, Mono (m i)] (i : ι) :
    pullHom (θ i i).hom (pullback.lift (𝟙 (U i)) (𝟙 (U i)) (by simp))
      (𝟙 (U i)) (𝟙 (U i)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) = 𝟙 _ := by
  have h := pairwiseEmbedding_pullHom_comm M θ E m comm (f i)
    (𝟙 (U i)) (𝟙 (U i)) (Category.id_comp _) (Category.id_comp _)
    (pullback.lift (𝟙 (U i)) (𝟙 (U i)) (by simp))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  rw [E.hom_self (f i) (𝟙 (U i)) (Category.id_comp _), Category.comp_id] at h
  exact cancel_mapped_identity (F.map (𝟙 (U i)).op.toLoc).toFunctor
    (Cat.Hom.toNatIso (F.mapId (.mk (op (U i))))) (m i) _ h.symm

/-- The original middle-triple cocycle follows by cancellation of its last pulled embedding. -/
theorem pairwiseCocycle_of_mono_embedding (i j k : ι)
    [Mono ((F.map (pairwiseTripleLast f i j k).op.toLoc).toFunctor.map (m k))] :
    pullHom (θ i j).hom
        (pullback.fst (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleFirst f i j k) (pairwiseTripleMiddle f i j k) rfl rfl ≫
      pullHom (θ j k).hom
        (pullback.snd (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k)))
        (pairwiseTripleMiddle f i j k) (pairwiseTripleLast f i j k)
        (pairwiseTriple_middle_eq f i j k) rfl =
      pullHom (θ i k).hom (pairwiseTripleOuter f i j k)
        (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) := by
  let q := pairwiseTripleFirst f i j k ≫ f i
  have hj : pairwiseTripleMiddle f i j k ≫ f j = q := by
    dsimp only [q, pairwiseTripleFirst, pairwiseTripleMiddle]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hk : pairwiseTripleLast f i j k ≫ f k = q :=
    (pairwiseTriple_base_eq f i j k).symm
  have h12 := pairwiseEmbedding_pullHom_comm M θ E m comm q
    (pairwiseTripleFirst f i j k) (pairwiseTripleMiddle f i j k) rfl hj
    (pullback.fst _ _) rfl rfl
  have h23 := pairwiseEmbedding_pullHom_comm M θ E m comm q
    (pairwiseTripleMiddle f i j k) (pairwiseTripleLast f i j k) hj hk
    (pullback.snd _ _) (pairwiseTriple_middle_eq f i j k) rfl
  have h13 := pairwiseEmbedding_pullHom_comm M θ E m comm q
    (pairwiseTripleFirst f i j k) (pairwiseTripleLast f i j k) rfl hk
    (pairwiseTripleOuter f i j k) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  exact cocycle_of_monic_last _ _ _ _ _ _ _ _ _ h12 h23 h13
    (E.hom_comp q _ _ _ rfl hj hk)

end Pairwise
end SHIGURE.SchemeDescent
