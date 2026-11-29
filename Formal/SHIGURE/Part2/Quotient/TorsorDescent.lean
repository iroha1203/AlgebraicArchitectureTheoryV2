import Formal.SHIGURE.Part2.Quotient.QuotientPullbackFunctor
import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical
import Formal.SHIGURE.Part2.Schemes.FppfIsomorphismDescent

/-! # Descent of actual torsor geometry

These API lemmas support the effective descent of quotient objects in
Theorem 6.7. All covers and all total spaces are native schemes.

## Implementation notes

Equalities of action diagrams are detected on the actual pullbacks of
the original fppf cover. The tensor product remains the native product
in the slice category; it is not replaced by chosen affine coordinates.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section
universe u v

/-- Pullback torsor projections jointly detect equations on the action
domain. This API reflects equivariance after an arbitrary fppf cover. -/
theorem RightTorsor.tensor_baseChangeProjection_hom_ext
    {S T : Scheme.{u}} {G : Grp (Over S)} {b : T ⟶ S}
    (P : RightTorsor G (Over.mk b)) (cover : SchemeDescent.FppfCover.{u,v} T)
    {Y : Over S} {l r : P.totalOverBase ⊗ G.X ⟶ Y}
    (equal : ∀ i, (P.baseChangeProjection (cover.f i) ⊗ₘ 𝟙 G.X) ≫ l =
      (P.baseChangeProjection (cover.f i) ⊗ₘ 𝟙 G.X) ≫ r) : l = r := by
  let A := P.totalOverBase ⊗ G.X
  let x : A ⟶ P.totalOverBase := CartesianMonoidalCategory.fst _ _
  let g : A ⟶ G.X := CartesianMonoidalCategory.snd _ _
  let a := x.left ≫ P.total.hom
  let C := cover.pullback₁ a
  apply Over.OverMorphism.ext
  apply SchemeDescent.fppfCover_hom_ext C
  intro i
  let q := C.f i
  let t := cover.pullbackHom a i
  have w : q ≫ x.left ≫ P.total.hom = t ≫ cover.f i := by
    exact (cover.pullbackHom_map a i).symm
  let Z : Over S := Over.mk (q ≫ A.hom)
  let p : Z ⟶ (P.baseChange (cover.f i)).totalOverBase :=
    Over.homMk (pullback.lift (q ≫ x.left) t (by simpa only [Category.assoc] using w)) (by
      change pullback.lift (q ≫ x.left) t _ ≫
        (pullback.snd P.total.hom (cover.f i) ≫ (cover.f i ≫ b)) = q ≫ A.hom
      rw [← Category.assoc, pullback.lift_snd]
      calc
        t ≫ cover.f i ≫ b = (t ≫ cover.f i) ≫ b := (Category.assoc _ _ _).symm
        _ = (q ≫ x.left ≫ P.total.hom) ≫ b := congrArg (· ≫ b) w.symm
        _ = q ≫ A.hom := by
          simpa only [Category.assoc] using congrArg (q ≫ ·) x.w)
  let h : Z ⟶ G.X := Over.homMk (q ≫ g.left) (by
    rw [Category.assoc]
    exact congrArg (q ≫ ·) (show g.left ≫ G.X.hom = A.hom from g.w))
  let k : Z ⟶ (P.baseChange (cover.f i)).totalOverBase ⊗ G.X :=
    CartesianMonoidalCategory.lift p h
  have hk : k ≫ (P.baseChangeProjection (cover.f i) ⊗ₘ 𝟙 G.X) =
      (Over.homMk q rfl : Z ⟶ A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        ← Category.assoc, CartesianMonoidalCategory.lift_fst]
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rfl
  have e := congrArg (fun z => k ≫ z) (equal i)
  dsimp only [] at e
  rw [← Category.assoc, hk, ← Category.assoc, hk] at e
  exact congrArg (fun z => z.left) e

/-- Equivariance of an actual map of torsor total spaces is reflected
from its compatible equivariant maps on the original fppf cover. -/
theorem RightTorsor.equivariant_of_fppfPullback
    {S T : Scheme.{u}} {G : Grp (Over S)} {b c : T ⟶ S}
    (P : RightTorsor G (Over.mk b)) (Q : RightTorsor G (Over.mk c))
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (e : P.totalOverBase ⟶ Q.totalOverBase)
    (localMap : ∀ i, (P.baseChange (cover.f i)).totalOverBase ⟶
      (Q.baseChange (cover.f i)).totalOverBase)
    (comm : ∀ i, localMap i ≫ Q.baseChangeProjection (cover.f i) =
      P.baseChangeProjection (cover.f i) ≫ e)
    (equivariant : ∀ i, (localMap i ⊗ₘ 𝟙 G.X) ≫
      (Q.baseChange (cover.f i)).actionOverBase.action =
        (P.baseChange (cover.f i)).actionOverBase.action ≫ localMap i) :
    (e ⊗ₘ 𝟙 G.X) ≫ Q.actionOverBase.action = P.actionOverBase.action ≫ e := by
  apply P.tensor_baseChangeProjection_hom_ext cover
  intro i
  calc
    _ = ((P.baseChangeProjection (cover.f i) ≫ e) ⊗ₘ 𝟙 G.X) ≫
        Q.actionOverBase.action := by rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = ((localMap i ≫ Q.baseChangeProjection (cover.f i)) ⊗ₘ 𝟙 G.X) ≫
        Q.actionOverBase.action := by rw [comm]
    _ = (localMap i ⊗ₘ 𝟙 G.X) ≫ (Q.baseChangeProjection (cover.f i) ⊗ₘ 𝟙 G.X) ≫
        Q.actionOverBase.action := by
          symm
          rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = (localMap i ⊗ₘ 𝟙 G.X) ≫ (Q.baseChange (cover.f i)).actionOverBase.action ≫
        Q.baseChangeProjection (cover.f i) := by rw [Q.baseChangeProjection_equivariant]
    _ = (P.baseChange (cover.f i)).actionOverBase.action ≫ localMap i ≫
        Q.baseChangeProjection (cover.f i) := by rw [← Category.assoc, equivariant, Category.assoc]
    _ = (P.baseChange (cover.f i)).actionOverBase.action ≫
        P.baseChangeProjection (cover.f i) ≫ e := by rw [comm]
    _ = _ := by rw [← Category.assoc, ← P.baseChangeProjection_equivariant, Category.assoc]

/-- Compatible actual quotient arrows descend along an arbitrary fppf
cover. Their total-space maps are glued by subcanonicity, their
invertibility descends, and their action squares are reflected by the
original cover. This is the morphism part of Theorem 6.7. -/
theorem QuotientObject.exists_hom_of_fppf_local_homs
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P Q : QuotientObject action T)
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (localHom : ∀ i, P.baseChange (cover.f i) ⟶ Q.baseChange (cover.f i))
    (compatible : Presieve.Arrows.Compatible (yoneda.obj Q.torsor.total.left)
      (cover.pullback₁ P.torsor.total.hom).f
      (fun i => (localHom i).iso.iso.hom.left ≫
        pullback.fst Q.torsor.total.hom (cover.f i))) :
    ∃ e : P ⟶ Q, ∀ i, e.baseChange (cover.f i) = localHom i := by
  obtain ⟨m, hm, _⟩ := SchemeDescent.fppfSchemeMaps_existUnique
    (cover.pullback₁ P.torsor.total.hom) _ compatible
  have hm' (i : cover.I₀) : pullback.fst P.torsor.total.hom (cover.f i) ≫ m =
      (localHom i).iso.iso.hom.left ≫ pullback.fst Q.torsor.total.hom (cover.f i) := hm i
  have base_eq : P.base = Q.base := by
    apply SchemeDescent.fppfCover_hom_ext cover
    intro i
    exact (localHom i).base_eq
  have overTest : m ≫ Q.torsor.total.hom = P.torsor.total.hom := by
    apply SchemeDescent.fppfCover_hom_ext (cover.pullback₁ P.torsor.total.hom)
    intro i
    have hi : (localHom i).iso.iso.hom.left ≫ pullback.snd Q.torsor.total.hom (cover.f i) =
        pullback.snd P.torsor.total.hom (cover.f i) := (localHom i).overTest
    change pullback.fst P.torsor.total.hom (cover.f i) ≫ m ≫ Q.torsor.total.hom = _
    rw [← Category.assoc, hm' i, Category.assoc, pullback.condition,
      ← Category.assoc, hi]
    exact pullback.condition.symm
  let eT : Over.mk P.torsor.total.hom ⟶ Over.mk Q.torsor.total.hom :=
    Over.homMk m overTest
  have local_recovers (i : cover.I₀) :
      ((Over.pullback (cover.f i)).map eT).left = (localHom i).iso.iso.hom.left := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst Q.torsor.total.hom (cover.f i) = _
      rw [pullback.lift_fst]
      exact hm i
    · change pullback.lift _ _ _ ≫ pullback.snd Q.torsor.total.hom (cover.f i) = _
      rw [pullback.lift_snd]
      exact (localHom i).overTest.symm
  haveI : IsIso m := SchemeDescent.isIso_of_fppfCover_overPullback
    P.torsor.total.hom Q.torsor.total.hom m overTest cover (fun i => by
      rw [local_recovers]
      exact (Over.forget S).map_isIso (localHom i).iso.iso.hom)
  let eS : P.torsor.totalOverBase ⟶ Q.torsor.totalOverBase := Over.homMk m (by
    change m ≫ (Q.torsor.total.hom ≫ Q.base) = P.torsor.total.hom ≫ P.base
    rw [← Category.assoc, overTest]
    exact congrArg (fun k : T ⟶ S => P.torsor.total.hom ≫ k) base_eq.symm)
  have comm (i : cover.I₀) :
      (localHom i).iso.iso.hom ≫ Q.torsor.baseChangeProjection (cover.f i) =
        P.torsor.baseChangeProjection (cover.f i) ≫ eS := by
    apply Over.OverMorphism.ext
    exact (hm i).symm
  let e : P ⟶ Q :=
    { base_eq := base_eq
      iso :=
        { iso := Over.isoMk (asIso m) eS.w
          equivariant := P.torsor.equivariant_of_fppfPullback Q.torsor cover eS
            (fun i => (localHom i).iso.iso.hom) comm (fun i => (localHom i).iso.equivariant) }
      overTest := overTest
      preservesMap := by
        apply Over.OverMorphism.ext
        apply SchemeDescent.fppfCover_hom_ext (cover.pullback₁ P.torsor.total.hom)
        intro i
        change pullback.fst P.torsor.total.hom (cover.f i) ≫ m ≫ Q.map.left = _
        rw [← Category.assoc, hm' i, Category.assoc]
        exact congrArg (fun z => z.left) (localHom i).preservesMap }
  refine ⟨e, fun i => ?_⟩
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [QuotientObject.Hom.baseChange_fst]
    exact hm i
  · exact (e.baseChange (cover.f i)).overTest.trans (localHom i).overTest.symm

/-- Actual quotient arrows are separated for every fppf cover, because
their underlying maps of total schemes are separated for the pulled
back original cover. -/
theorem QuotientObject.Hom.ext_of_fppf_baseChange
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P Q : QuotientObject action T}
    (cover : SchemeDescent.FppfCover.{u,v} T) (e e' : P ⟶ Q)
    (equal : ∀ i, e.baseChange (cover.f i) = e'.baseChange (cover.f i)) : e = e' := by
  apply QuotientObject.Hom.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply SchemeDescent.fppfCover_hom_ext (cover.pullback₁ P.torsor.total.hom)
  intro i
  change pullback.fst P.torsor.total.hom (cover.f i) ≫ e.iso.iso.hom.left =
    pullback.fst P.torsor.total.hom (cover.f i) ≫ e'.iso.iso.hom.left
  rw [← e.baseChange_fst, ← e'.baseChange_fst, equal i]

/-- The coefficient-base maps in an ordinary quotient descent datum
descend uniquely by fppf subcanonicity. The overlap equations come from
the actual quotient arrows, with no base-map choice added to the datum. -/
theorem quotientDescent_existsUnique_base
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T)
    (D : (quotientPseudofunctor action).DescentData cover.f) :
    ∃! b : T ⟶ S, ∀ i, cover.f i ≫ b = (D.obj i).base := by
  apply SchemeDescent.fppfSchemeMaps_existUnique cover (fun i => (D.obj i).base)
  intro i j U p r w
  exact (D.hom (p ≫ cover.f i) p r rfl w.symm).base_eq

/-- The pseudofunctor's factored composition comparison preserves the
actual projection to the original torsor. This normalizes ordinary
descent comparisons without expanding their action constructions. -/
theorem quotientMapComp'_hom_projection
    {S T U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action T)
    (f : U ⟶ T) (g : V ⟶ U) (q : V ⟶ T) (w : g ≫ f = q)
    (wop : f.op.toLoc ≫ g.op.toLoc = q.op.toLoc) :
    (((quotientPseudofunctor action).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc wop).hom.toNatTrans.app P).iso.iso.hom ≫
      (P.torsor.baseChange f).baseChangeProjection g ≫ P.torsor.baseChangeProjection f =
        P.torsor.baseChangeProjection q := by
  subst q
  simp only [op_comp, Quiver.Hom.comp_toLoc]
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact quotientPullbackCompComponent_inv_projection P f g

/-- The inverse factored composition comparison has the same actual
total-space projection normalization. -/
theorem quotientMapComp'_inv_projection
    {S T U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P : QuotientObject action T)
    (f : U ⟶ T) (g : V ⟶ U) (q : V ⟶ T) (w : g ≫ f = q)
    (wop : f.op.toLoc ≫ g.op.toLoc = q.op.toLoc) :
    (((quotientPseudofunctor action).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc wop).inv.toNatTrans.app P).iso.iso.hom ≫
      P.torsor.baseChangeProjection q =
        (P.torsor.baseChange f).baseChangeProjection g ≫ P.torsor.baseChangeProjection f := by
  subst q
  simp only [op_comp, Quiver.Hom.comp_toLoc]
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact quotientPullbackCompComponent_projection P f g

/-- Evaluation of a pulled-back quotient arrow on an actual test point
agrees with evaluation before pullback. The factored pullback
comparisons are normalized by their actual scheme projections. -/
private theorem quotientHom_comp_left
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P Q R : QuotientObject action T}
    (e : P ⟶ Q) (e' : Q ⟶ R) :
    (e ≫ e').iso.iso.hom.left = e.iso.iso.hom.left ≫ e'.iso.iso.hom.left := rfl

/-- The native pseudofunctor's arrow map is the original torsor base change. -/
private theorem quotientMap_hom
    {S T U : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P Q : QuotientObject action T}
    (e : P ⟶ Q) (f : U ⟶ T) :
    ((quotientPseudofunctor action).map f.op.toLoc).toFunctor.map e = e.baseChange f := rfl

/-- The chain calculation is checked over independent quotient arrows,
before the native pullback comparisons are substituted. -/
private theorem quotientPoint_chain
    {S T V A B Y : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} {P₀ P₁ P₂ P₃ : QuotientObject action T}
    (cp : P₀ ⟶ P₁) (e : P₁ ⟶ P₂) (cq : P₂ ⟶ P₃)
    (k : V ⟶ P₀.torsor.total.left) (a : V ⟶ A)
    (p : P₁.torsor.total.left ⟶ A) (q : P₂.torsor.total.left ⟶ B)
    (m : A ⟶ B) (n : P₃.torsor.total.left ⟶ Y) (s : B ⟶ Y)
    (source : k ≫ cp.iso.iso.hom.left ≫ p = a)
    (arrow : e.iso.iso.hom.left ≫ q = p ≫ m)
    (target : cq.iso.iso.hom.left ≫ n = q ≫ s) :
    k ≫ (cp ≫ e ≫ cq).iso.iso.hom.left ≫ n = a ≫ m ≫ s := by
  rw [quotientHom_comp_left cp, quotientHom_comp_left e]
  simp only [Category.assoc]
  rw [target, ← Category.assoc e.iso.iso.hom.left, arrow]
  simpa only [Category.assoc] using congrArg (fun z => z ≫ m ≫ s) source

/-- Evaluation of a factored pullback at an actual total-space test
point is independent of the pseudofunctor composition comparisons. -/
theorem quotientPullHom_apply_total
    {S T U V : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    {action : RightSchemeAction G X} (P Q : QuotientObject action T)
    (f : U ⟶ T) (e : P.baseChange f ⟶ Q.baseChange f)
    (g : V ⟶ U) (q : V ⟶ T) (w : g ≫ f = q)
    (a : V ⟶ (P.baseChange f).torsor.total.left)
    (ha : a ≫ pullback.snd P.torsor.total.hom f = g)
    (k : V ⟶ (P.baseChange q).torsor.total.left)
    (hkfst : k ≫ pullback.fst P.torsor.total.hom q = a ≫ pullback.fst P.torsor.total.hom f)
    (hksnd : k ≫ pullback.snd P.torsor.total.hom q = 𝟙 V) :
    k ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := quotientPseudofunctor action) e g q q w w).iso.iso.hom.left ≫
        pullback.fst Q.torsor.total.hom q =
      a ≫ e.iso.iso.hom.left ≫ pullback.fst Q.torsor.total.hom f := by
  have wop : f.op.toLoc ≫ g.op.toLoc = q.op.toLoc := by
    simpa only [op_comp, Quiver.Hom.comp_toLoc] using
      congrArg (fun z : V ⟶ T => z.op.toLoc) w
  let cp := ((quotientPseudofunctor action).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc wop).hom.toNatTrans.app P
  let cq := ((quotientPseudofunctor action).mapComp' f.op.toLoc g.op.toLoc q.op.toLoc wop).inv.toNatTrans.app Q
  have hp := congrArg (fun z => z.left) (quotientMapComp'_hom_projection P f g q w wop)
  have hq := congrArg (fun z => z.left) (quotientMapComp'_inv_projection Q f g q w wop)
  change cp.iso.iso.hom.left ≫
    (pullback.fst (pullback.snd P.torsor.total.hom f) g ≫ pullback.fst P.torsor.total.hom f) =
      pullback.fst P.torsor.total.hom q at hp
  change cq.iso.iso.hom.left ≫ pullback.fst Q.torsor.total.hom q =
    pullback.fst (pullback.snd Q.torsor.total.hom f) g ≫ pullback.fst Q.torsor.total.hom f at hq
  have source : k ≫ cp.iso.iso.hom.left ≫
      pullback.fst (pullback.snd P.torsor.total.hom f) g = a := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, hp] using hkfst
    · rw [Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc cp.iso.iso.hom.left]
      change k ≫ (cp.iso.iso.hom.left ≫ ((P.baseChange f).baseChange g).torsor.total.hom) ≫ g = _
      have hc : cp.iso.iso.hom.left ≫ ((P.baseChange f).baseChange g).torsor.total.hom =
          pullback.snd P.torsor.total.hom q := cp.overTest
      rw [hc, ← Category.assoc, hksnd, Category.id_comp, ha]
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, quotientMap_hom]
  change k ≫ (cp ≫ e.baseChange g ≫ cq).iso.iso.hom.left ≫
    pullback.fst Q.torsor.total.hom q = _
  have hb : (e.baseChange g).iso.iso.hom.left ≫
      pullback.fst (pullback.snd Q.torsor.total.hom f) g =
    pullback.fst (pullback.snd P.torsor.total.hom f) g ≫ e.iso.iso.hom.left := e.baseChange_fst g
  exact quotientPoint_chain cp (e.baseChange g) cq k a _ _ _ _ _ source hb hq

/-- A morphism of ordinary quotient descent data gives compatible
actual maps of the local total schemes. The comparison constraints
are removed using their actual projection normalization. -/
theorem quotientDescentHom_totalMaps_compatible
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (P Q : QuotientObject action T)
    (cover : SchemeDescent.FppfCover.{u,v} T)
    (e : ((quotientPseudofunctor action).toDescentData cover.f).obj P ⟶
      ((quotientPseudofunctor action).toDescentData cover.f).obj Q) :
    Presieve.Arrows.Compatible (yoneda.obj Q.torsor.total.left)
      (cover.pullback₁ P.torsor.total.hom).f
      (fun i => (e.hom i).iso.iso.hom.left ≫
        pullback.fst Q.torsor.total.hom (cover.f i)) := by
  let family := (Pseudofunctor.DescentData.subtypeCompatibleHomEquiv
    (quotientPseudofunctor action) cover.f).symm e
  intro i j V a b w
  let p := a ≫ pullback.snd P.torsor.total.hom (cover.f i)
  let r := b ≫ pullback.snd P.torsor.total.hom (cover.f j)
  let q := (a ≫ pullback.fst P.torsor.total.hom (cover.f i)) ≫ P.torsor.total.hom
  have hp : p ≫ cover.f i = q := by
    dsimp only [p, q]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  have hr : r ≫ cover.f j = q := by
    dsimp only [r, q]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ P.torsor.total.hom) w.symm
  let op : Over.mk q ⟶ Over.mk (cover.f i) := Over.homMk p hp
  let or : Over.mk q ⟶ Over.mk (cover.f j) := Over.homMk r hr
  have compatible := family.property i j (Over.mk q) op or (by
    apply Over.OverMorphism.ext
    exact hp.trans hr.symm)
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientPseudofunctor action)
      (e.hom i) p q q hp hp =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := quotientPseudofunctor action)
      (e.hom j) r q q hr hr at compatible
  let k : V ⟶ (P.baseChange q).torsor.total.left :=
    pullback.lift (a ≫ pullback.fst P.torsor.total.hom (cover.f i)) (𝟙 V) (by simp only [Category.id_comp, q])
  have ki := quotientPullHom_apply_total P Q (cover.f i) (e.hom i) p q hp a rfl k
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have kj := quotientPullHom_apply_total P Q (cover.f j) (e.hom j) r q hr b rfl k
    ((pullback.lift_fst _ _ _).trans w) (pullback.lift_snd _ _ _)
  change a ≫ ((e.hom i).iso.iso.hom.left ≫ pullback.fst Q.torsor.total.hom (cover.f i)) =
    b ≫ ((e.hom j).iso.iso.hom.left ≫ pullback.fst Q.torsor.total.hom (cover.f j))
  rw [← ki, ← kj, compatible]

/-- All morphisms in the quotient groupoids satisfy effective fppf
descent over the original covering family. This full faithfulness is
independent of affineness of the acting group scheme. -/
def quotientFppfComparison_fullyFaithful
    {S T : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) (cover : SchemeDescent.FppfCover.{u,v} T) :
    ((quotientPseudofunctor action).toDescentData cover.f).FullyFaithful where
  preimage {P Q} e :=
    (QuotientObject.exists_hom_of_fppf_local_homs P Q cover e.hom
      (quotientDescentHom_totalMaps_compatible action P Q cover e)).choose
  map_preimage {P Q} e := by
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact (QuotientObject.exists_hom_of_fppf_local_homs P Q cover e.hom
      (quotientDescentHom_totalMaps_compatible action P Q cover e)).choose_spec i
  preimage_map {P Q} e := by
    apply QuotientObject.Hom.ext_of_fppf_baseChange cover
    intro i
    exact (QuotientObject.exists_hom_of_fppf_local_homs P Q cover _
      (quotientDescentHom_totalMaps_compatible action P Q cover
        (((quotientPseudofunctor action).toDescentData cover.f).map e))).choose_spec i

/-- The groupoid of actual torsors with equivariant maps is an fppf
prestack over all test schemes. No affineness assumption is needed for
descent of morphisms. -/
theorem quotientPseudofunctor_isPrestack
    {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S}
    (action : RightSchemeAction G X) :
    (quotientPseudofunctor action).IsPrestack SchemeDescent.fppfTopology := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun T => inferInstanceAs (LocallyOfFinitePresentation (𝟙 T)) }
  apply Pseudofunctor.IsPrestack.of_precoverage
    (J := Scheme.precoverage SchemeDescent.FppfComponent)
  intro T R hR
  let cover : SchemeDescent.FppfCover.{u,u+1} T :=
    ⟨R.preZeroHypercover, R.presieve₀_preZeroHypercover.symm ▸ hR⟩
  have eq : cover.presieve₀ = R := R.presieve₀_preZeroHypercover
  rw [← eq]
  exact ((quotientPseudofunctor action).isPrestackFor_ofArrows_iff cover.f).2
    ⟨quotientFppfComparison_fullyFaithful action cover⟩

end

end SHIGURE.StackGeometry
