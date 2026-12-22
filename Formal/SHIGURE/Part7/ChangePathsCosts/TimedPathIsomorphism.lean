import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathTransport
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-! # Strict reconstruction of fixed paths from category isomorphisms (Theorem E.6)

## Implementation notes

For readings with strict object round trips, the vertex and rule functions have
actual inverses. The remaining data are homotopy pullback identifications.
Their inverses use full faithfulness and cancel the supplied comparison
isomorphisms. This gives bijectivity on the actual objects of §8.4 and therefore
essential surjectivity. Full faithfulness alone already suffices to compare the
morphisms in a prescribed family, by `Transport.fullyFaithful`.

For an equivalence of readings without strict object inverses the path need
only be recovered up to isomorphism. We then lift each vertex and rule up to
isomorphism and use both comparisons to transport every incidence.
-/

namespace SHIGURE.TimedPaths.Transport

noncomputable section

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges

universe c ch e eh d dh v vh j u

section Objects

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {D : Type d} [Category.{dh} D] {V : Type v} [Groupoid.{vh} V]
    (F : E ⥤ ChangeGroupoid C) (H : V ⥤ ChangeGroupoid D)
    (B : C ⥤ D) (L : E ⥤ V) (η : L ⋙ H ≅ F ⋙ mapChanges B)
    {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, B.obj (a k) ≅ b k)
    (hb : B.FullyFaithful) (bv : Function.Bijective B.obj) (lr : Function.Bijective L.obj)

/-- Change the target of an identification without discarding the supplied isomorphism. -/
def changeTarget {X Y Z : D} (e : Y ≅ Z) : (X ≅ Y) ≃ (X ≅ Z) where
  toFun f := f ≪≫ e
  invFun g := g ≪≫ e.symm
  left_inv f := by ext; simp
  right_inv g := by ext; simp

/-- Change the source of an identification, with the dual orientation at the next time. -/
def changeSource {X Y Z : D} (e : Z ≅ X) : (X ≅ Y) ≃ (Z ≅ Y) where
  toFun f := e ≪≫ f
  invFun g := e.symm ≪≫ g
  left_inv f := by ext; simp
  right_inv g := by ext; simp

/-- With the times and witnesses chosen, recover all incidence and external maps. -/
def incidenceEquiv (v : Fin (n + 1) → C) (r : Fin n → E) :
    Identifications F n pos a v r ≃
      Identifications H n pos b (fun i => B.obj (v i)) (fun i => L.obj (r i)) :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun i => hb.isoEquiv.trans (changeTarget
      ((Arrow.leftFunc : Arrow D ⥤ D).mapIso ((η.app (r i)).inv.iso))))
    (Equiv.prodCongr
      (Equiv.piCongrRight fun i => hb.isoEquiv.trans (changeSource
        ((Arrow.rightFunc : Arrow D ⥤ D).mapIso ((η.app (r i)).hom.iso))))
      (Equiv.piCongrRight fun k => hb.isoEquiv.trans (changeTarget (δ k))))

/-- The naturality comparison identifies the two full tuples at any fixed length. -/
def tupleEquiv : Rows F n pos a ≃ Rows H n pos b :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun _ => Equiv.ofBijective B.obj bv) fun v =>
    Equiv.sigmaCongr (Equiv.piCongrRight fun _ => Equiv.ofBijective L.obj lr) fun r =>
      incidenceEquiv F H B L η pos a b δ hb v r

/-- The transported tuple uses exactly the fixed identifications from §8.4. -/
theorem tuple_read (x : GeneralFixedPath F n pos a) :
    tupleEquiv F H B L η pos a b δ hb bv lr (read x) =
      read ((pathMap F H B L η pos a b δ).obj x) := by
  let z := (generalPathMap F H B L η n).obj x.fst
  exact congrArg
    (fun p : ∀ k, (z.vertex (pos k)).of ≅ b k =>
      (⟨fun i => (z.vertex i).of, z.edge, z.sourceIso, z.targetIso, p⟩ : Rows H n pos b))
    (funext fun k => (generalFixedPathMap_identification F H B L η n pos a b δ x k).symm)

/-- Strict object round trips for the iterated two-fiber product, including the empty path. -/
def pathObjectEquiv : GeneralFixedPath F n pos a ≃ GeneralFixedPath H n pos b :=
  (rowsEquiv F n pos a).symm.trans
    ((tupleEquiv F H B L η pos a b δ hb bv lr).trans (rowsEquiv H n pos b))

/-- The forward direction is the original functor on the nose. -/
theorem pathObjectEquiv_apply (x : GeneralFixedPath F n pos a) :
    pathObjectEquiv F H B L η pos a b δ hb bv lr x =
      (pathMap F H B L η pos a b δ).obj x := by
  change assemble (tupleEquiv F H B L η pos a b δ hb bv lr (read x)) = _
  rw [tuple_read, assemble_read]

include hb bv lr

/-- A strict reconstruction has exactly one path above every reconstructed object. -/
theorem obj_bijective : Function.Bijective (pathMap F H B L η pos a b δ).obj := by
  have he := funext (pathObjectEquiv_apply F H B L η pos a b δ hb bv lr)
  rw [← he]
  exact (pathObjectEquiv F H B L η pos a b δ hb bv lr).bijective

/-- Both object recovery and full comparison recovery hold on the actual fixed family. -/
theorem isEquivalence (hl : L.FullyFaithful) :
    (pathMap F H B L η pos a b δ).IsEquivalence :=
  let h := fullyFaithful F H B L η pos a b δ hb hl
  ⟨h.faithful, h.full,
    Functor.essSurj_of_surj (obj_bijective F H B L η pos a b δ hb bv lr).surjective⟩

end Objects

section Equivalences

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {D : Type d} [Category.{dh} D] {V : Type v} [Groupoid.{vh} V]
    (F : E ⥤ ChangeGroupoid C) (H : V ⥤ ChangeGroupoid D)
    (B : C ⥤ D) (L : E ⥤ V) (η : L ⋙ H ≅ F ⋙ mapChanges B)
    {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, B.obj (a k) ≅ b k)

/-- Lift a reconstructed path with given vertex and rule lifts. The square at
each incidence uses both of the supplied isomorphisms, including at the ends. -/
theorem lift_path (hb : B.FullyFaithful) (y : GeneralFixedPath H n pos b)
    (v : Fin (n + 1) → C) (r : Fin n → E)
    (d : ∀ i, B.obj (v i) ≅ (y.fst.vertex i).of)
    (e : ∀ i, L.obj (r i) ≅ y.fst.edge i) :
    (pathMap F H B L η pos a b δ).essImage y := by
  let l (i : Fin n) := (Arrow.leftFunc : Arrow D ⥤ D).mapIso ((η.app (r i)).inv.iso)
  let t (i : Fin n) := (Arrow.rightFunc : Arrow D ⥤ D).mapIso ((η.app (r i)).hom.iso)
  let s (i : Fin n) := (Arrow.leftFunc : Arrow D ⥤ D).mapIso (H.map (e i).hom).iso
  let u (i : Fin n) := (Arrow.rightFunc : Arrow D ⥤ D).mapIso (H.map (e i).hom).iso
  let src (i : Fin n) := d i.castSucc ≪≫ y.fst.sourceIso i ≪≫ (s i).symm ≪≫ (l i).symm
  let tgt (i : Fin n) := (t i).symm ≪≫ u i ≪≫ y.fst.targetIso i ≪≫ (d i.succ).symm
  let pin (k : J) := d (pos k) ≪≫ generalFixedIdentification y k ≪≫ (δ k).symm
  let x : GeneralFixedPath F n pos a := assemble
    ⟨v, r, fun i => hb.preimageIso (src i), fun i => hb.preimageIso (tgt i),
      fun k => hb.preimageIso (pin k)⟩
  let c : ComparisonRows ((pathMap F H B L η pos a b δ).obj x) y :=
    (fun i => ⟨d i⟩, fun i => (e i).hom)
  refine ⟨x, ⟨asIso (assembleHom c ?_)⟩⟩
  refine ⟨fun i => ?_, fun i => ?_, fun k => ?_⟩
  · change (d i.castSucc).hom ≫ (y.fst.sourceIso i).hom =
      (B.map (hb.preimage (src i).hom) ≫ (l i).hom) ≫ (s i).hom
    rw [hb.map_preimage]
    simp [src]
  · change (u i).hom ≫ (y.fst.targetIso i).hom =
      ((t i).hom ≫ B.map (hb.preimage (tgt i).hom)) ≫ (d i.succ).hom
    rw [hb.map_preimage]
    simp [tgt]
  · rw [generalFixedPathMap_identification]
    change (d (pos k)).hom ≫ (generalFixedIdentification y k).hom =
      B.map (hb.preimage (pin k).hom) ≫ (δ k).hom
    rw [hb.map_preimage]
    simp [pin]

/-- Essential surjectivity of both readings suffices for essential surjectivity of
the path reading, provided the model reading recovers its endpoint isomorphisms. -/
theorem essSurj [B.EssSurj] [L.EssSurj] (hb : B.FullyFaithful) :
    (pathMap F H B L η pos a b δ).EssSurj where
  mem_essImage y := lift_path F H B L η pos a b δ hb y
    (fun i => B.objPreimage (y.fst.vertex i).of) (fun i => L.objPreimage (y.fst.edge i))
    (fun _ => B.objObjPreimageIso _) (fun _ => L.objObjPreimageIso _)

/-- Theorem E.6 with the equivalences of Theorems 22.2 and 22.5. This statement
permits reconstruction only up to isomorphism on both sides. -/
theorem of_equivalences [B.IsEquivalence] [L.IsEquivalence] :
    (pathMap F H B L η pos a b δ).IsEquivalence :=
  let hb := Functor.FullyFaithful.ofFullyFaithful B
  let h := fullyFaithful F H B L η pos a b δ hb (Functor.FullyFaithful.ofFullyFaithful L)
  ⟨h.faithful, h.full, essSurj F H B L η pos a b δ hb⟩

end Equivalences

section Strict

variable {C D : Type c} [Category.{ch} C] [Category.{ch} D]
    {E V : Type e} [Groupoid.{eh} E] [Groupoid.{eh} V]
    (F : E ⥤ ChangeGroupoid C) (H : V ⥤ ChangeGroupoid D)
    (A : Cat.of C ≅ Cat.of D) (R : Cat.of E ≅ Cat.of V)
    (η : R.hom.toFunctor ⋙ H ≅ F ⋙ mapChanges A.hom.toFunctor)
    {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → C) (b : J → D)
    (δ : ∀ k, A.hom.toFunctor.obj (a k) ≅ b k)

/-- Direct application of category isomorphisms for the model and rule readings. -/
theorem catIsEquivalence :
    (generalFixedPathMap F H A.hom.toFunctor R.hom.toFunctor η n pos a b δ).IsEquivalence :=
  isEquivalence F H A.hom.toFunctor R.hom.toFunctor η pos a b δ
    (Cat.equivOfIso A).fullyFaithfulFunctor (Cat.objects.mapIso A).toEquiv.bijective
    (Cat.objects.mapIso R).toEquiv.bijective (Cat.equivOfIso R).fullyFaithfulFunctor

end Strict

/-- In the native model case the state reading is exactly Theorem 22.2. -/
theorem modelIsEquivalence {T : Theory.{u}}
    {E V : Type e} [Groupoid.{eh} E] [Groupoid.{eh} V]
    (F : E ⥤ ChangeGroupoid (Model T))
    (H : V ⥤ ChangeGroupoid (Reconstruction.LocalModel T))
    (R : Cat.of E ≅ Cat.of V)
    (η : R.hom.toFunctor ⋙ H ≅ F ⋙ mapChanges (Reconstruction.LocalModel.reading T))
    {J : Type j} {n : ℕ} (pos : J → Fin (n + 1)) (a : J → Model T)
    (b : J → Reconstruction.LocalModel T)
    (δ : ∀ k, Reconstruction.LocalModel.read (a k) ≅ b k) :
    (generalFixedPathMap F H (Reconstruction.LocalModel.reading T) R.hom.toFunctor
      η n pos a b δ).IsEquivalence :=
  catIsEquivalence F H (Reconstruction.LocalModel.modelIso T) R η pos a b δ

end

end SHIGURE.TimedPaths.Transport
