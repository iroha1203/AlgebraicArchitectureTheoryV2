import Formal.SHIGURE.Part2.Quotient.GenericQuotientActions
import Formal.SHIGURE.Part2.Quotient.FreeFramePullback
import Formal.SHIGURE.Part2.Marked.SchemeCharts

/-! # The actual change-of-generators action on marked schemes

Precomposition of each surjective marking by a free-sheaf automorphism
preserves its realization and its Laws. The induced action on actual
marked isomorphism classes is transported through their representing
bijection to the marked scheme's native group-scheme action.

## Implementation notes

The quotient of the actual marked category supplies the small set on
which to calculate. Naturality is proved by the original module-sheaf
pullback comparisons; the group action diagrams are then obtained from
all test morphisms, rather than postulated on a coefficient certificate.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- Changing the generating frame precomposes the original marking and retains its actual realization. -/
def changeSchemeMarking {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : Marked.SchemeMarkedRealization P generators rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    Marked.SchemeMarkedRealization P generators rank b :=
  ⟨⟨A.obj.realization, fun s => (g s).hom ≫ A.obj.marking s⟩, fun s => by
    letI : Epi (A.obj.marking s) := A.property s
    change Epi ((g s).hom ≫ A.obj.marking s)
    infer_instance⟩

/-- The actual change of marking acts on every marking-preserving structure morphism. -/
def changeSchemeMarkingFunctor {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    Marked.SchemeMarkedRealization P generators rank b ⥤
      Marked.SchemeMarkedRealization P generators rank b where
  obj A := changeSchemeMarking P generators rank A g
  map f := ObjectProperty.homMk {
    realization := f.hom.realization
    preserves := fun s => by
      change ((g s).hom ≫ _) ≫ _ = (g s).hom ≫ _
      rw [Category.assoc, f.hom.preserves] }
  map_id _ := by apply ObjectProperty.hom_ext; apply Marked.SchemeMarkedData.Hom.ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply Marked.SchemeMarkedData.Hom.ext; rfl

/-- The identity frame change preserves the scheme marking. -/
private theorem changeSchemeMarking_one {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : Marked.SchemeMarkedRealization P generators rank b) :
    changeSchemeMarking P generators rank A (fun _ => 1) = A := by
  apply ObjectProperty.FullSubcategory.ext
  cases A with | mk A ha =>
    cases A with | mk E marking =>
      dsimp only [changeSchemeMarking]
      congr 1

/-- Successive frame changes multiply in the original right-action order. -/
private theorem changeSchemeMarking_mul {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : Marked.SchemeMarkedRealization P generators rank b)
    (g h : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    changeSchemeMarking P generators rank A (fun s => g s * h s) =
      changeSchemeMarking P generators rank (changeSchemeMarking P generators rank A g) h := by
  apply ObjectProperty.FullSubcategory.ext
  change Marked.SchemeMarkedData.mk A.obj.realization _ = Marked.SchemeMarkedData.mk A.obj.realization _
  congr 1

/-- The change-of-generators action on the small set of actual marked isomorphism classes.
Implementation notes: keep the shrink equivalence opaque; the representative
computation API below avoids repeatedly expanding its choice of inverses. -/
@[irreducible] def changeMarkClass {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s)))
    (z : Marked.Mark P generators rank b) : Marked.Mark P generators rank b := by
  let C := Marked.SchemeMarkedRealization P generators rank b
  let F := changeSchemeMarkingFunctor P generators rank b g
  let action : Quotient (isIsomorphicSetoid C) → Quotient (isIsomorphicSetoid C) :=
    Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
  exact (equivShrink _).toFun (action ((equivShrink _).symm z))

/-- The change of marking respects the marked-isomorphism-class comparison. -/
private theorem changeMarkClass_class {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s)))
    (A : Marked.SchemeMarkedRealization P generators rank b) :
    changeMarkClass P generators rank b g (Marked.markClass P generators rank A) =
      Marked.markClass P generators rank (changeSchemeMarking P generators rank A g) := by
  unfold changeMarkClass
  let C := Marked.SchemeMarkedRealization P generators rank b
  let F := changeSchemeMarkingFunctor P generators rank b g
  let qmap : Quotient (isIsomorphicSetoid C) → Quotient (isIsomorphicSetoid C) :=
    Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
  exact congrArg (fun q => (equivShrink _).toFun (qmap q))
    ((equivShrink _).left_inv (Quotient.mk _ A))

/-- Every marked class is represented by actual marked data. -/
private theorem markedClass_surjective {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (z : Marked.Mark P generators rank b) :
    ∃ A : Marked.SchemeMarkedRealization P generators rank b, Marked.markClass P generators rank A = z := by
  let q := (equivShrink (Quotient (isIsomorphicSetoid (Marked.SchemeMarkedRealization P generators rank b)))).symm z
  refine ⟨q.out, ?_⟩
  change (equivShrink _).toFun (Quotient.mk _ q.out) = z
  rw [Quotient.out_eq]
  exact (equivShrink _).apply_symm_apply z

/-- The identity frame change fixes every marked class. -/
private theorem changeMarkClass_one {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (z : Marked.Mark P generators rank b) :
    changeMarkClass P generators rank b (fun _ => 1) z = z := by
  obtain ⟨A, rfl⟩ := markedClass_surjective P generators rank b z
  rw [changeMarkClass_class, changeSchemeMarking_one]

/-- Changing a marked class respects multiplication of frame changes. -/
private theorem changeMarkClass_mul {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (z : Marked.Mark P generators rank b)
    (g h : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    changeMarkClass P generators rank b (fun s => g s * h s) z =
      changeMarkClass P generators rank b h (changeMarkClass P generators rank b g z) := by
  obtain ⟨A, rfl⟩ := markedClass_surjective P generators rank b z
  rw [changeMarkClass_class, changeMarkClass_class, changeMarkClass_class, changeSchemeMarking_mul]

/-- Changing the original scheme marking commutes with pullback. -/
private theorem changeSchemeMarking_pullback {T U : Scheme.{u}} (f : U ⟶ T)
    (b : T ⟶ Spec (CommRingCat.of k)) (A : Marked.SchemeMarkedRealization P generators rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    (Marked.schemeMarkedPullback P generators rank f b).obj (changeSchemeMarking P generators rank A g) =
      changeSchemeMarking P generators rank ((Marked.schemeMarkedPullback P generators rank f b).obj A)
        (fun s => freeSheafAutomorphismPullback f (generators s) (g s)) := by
  apply ObjectProperty.FullSubcategory.ext
  change Marked.SchemeMarkedData.mk _ _ = Marked.SchemeMarkedData.mk _ _
  congr 1
  funext s
  change (freeModuleSheafPullbackIso f (generators s)).inv ≫
      (Scheme.Modules.pullback f).map ((g s).hom ≫ A.obj.marking s) =
    (((freeModuleSheafPullbackIso f (generators s)).inv ≫
      (Scheme.Modules.pullback f).map (g s).hom) ≫
      (freeModuleSheafPullbackIso f (generators s)).hom) ≫
        (freeModuleSheafPullbackIso f (generators s)).inv ≫
          (Scheme.Modules.pullback f).map (A.obj.marking s)
  rw [Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The marked-class comparison commutes with pullback. -/
private theorem markedClass_pullback {T U : Scheme.{u}} (f : U ⟶ T)
    (b : T ⟶ Spec (CommRingCat.of k)) (A : Marked.SchemeMarkedRealization P generators rank b) :
    Marked.markPullback P generators rank f b (Marked.markClass P generators rank A) =
      Marked.markClass P generators rank ((Marked.schemeMarkedPullback P generators rank f b).obj A) := by
  let F := Marked.schemeMarkedPullback P generators rank f b
  let qmap : Quotient (isIsomorphicSetoid (Marked.SchemeMarkedRealization P generators rank b)) →
      Quotient (isIsomorphicSetoid (Marked.SchemeMarkedRealization P generators rank (f ≫ b))) :=
    Quotient.map F.obj (fun _ _ h => ⟨F.mapIso h.some⟩)
  exact congrArg (fun q => (equivShrink _).toFun (qmap q))
    ((equivShrink _).left_inv (Quotient.mk _ A))

/-- The action on marked classes commutes with pullback. -/
private theorem changeMarkClass_pullback {T U : Scheme.{u}} (f : U ⟶ T)
    (b : T ⟶ Spec (CommRingCat.of k)) (z : Marked.Mark P generators rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    Marked.markPullback P generators rank f b (changeMarkClass P generators rank b g z) =
      changeMarkClass P generators rank (f ≫ b)
        (fun s => freeSheafAutomorphismPullback f (generators s) (g s))
        (Marked.markPullback P generators rank f b z) := by
  obtain ⟨A, rfl⟩ := markedClass_surjective P generators rank b z
  rw [changeMarkClass_class, markedClass_pullback, markedClass_pullback,
    changeMarkClass_class, changeSchemeMarking_pullback]

variable [Finite sig.SortType]

/-- Actual generator automorphisms read from a native frame-group test point.
Implementation notes: the matrix and sheaf inverse equivalences stay opaque,
while the coordinate-reading lemma supplies their comparison for all uses. -/
@[irreducible] def markingFrameAutomorphisms (U : Over (Spec (CommRingCat.of k)))
    (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    ∀ s, Aut (Marked.freeModuleSheaf U.left (generators s)) :=
  fun s => (freeSheafAutomorphismMulEquiv U.left (generators s)).symm (frameGroupPoints generators U g s)

/-- The identity group point induces the identity marking-frame automorphism. -/
private theorem markingFrameAutomorphisms_one (U : Over (Spec (CommRingCat.of k))) :
    markingFrameAutomorphisms (k := k) generators U 1 = fun _ => 1 := by
  unfold markingFrameAutomorphisms
  funext s
  change (freeSheafAutomorphismMulEquiv U.left (generators s)).symm
    (frameGroupPointsMulEquiv generators U 1 s) = 1
  rw [(frameGroupPointsMulEquiv generators U).map_one]
  exact (freeSheafAutomorphismMulEquiv U.left (generators s)).symm.map_one

/-- Marking-frame automorphisms respect multiplication of group points. -/
private theorem markingFrameAutomorphisms_mul (U : Over (Spec (CommRingCat.of k)))
    (g h : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    markingFrameAutomorphisms generators U (g * h) =
      fun s => markingFrameAutomorphisms generators U g s * markingFrameAutomorphisms generators U h s := by
  unfold markingFrameAutomorphisms
  funext s
  change (freeSheafAutomorphismMulEquiv U.left (generators s)).symm
    (frameGroupPointsMulEquiv generators U (g * h) s) = _
  rw [(frameGroupPointsMulEquiv generators U).map_mul]
  exact (freeSheafAutomorphismMulEquiv U.left (generators s)).symm.map_mul _ _

/-- Read the actual automorphism associated to a marking-frame point. -/
private theorem markingFrameAutomorphisms_read (U : Over (Spec (CommRingCat.of k)))
    (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) (s : sig.SortType) :
    freeSheafAutomorphismEquiv U.left (generators s) (markingFrameAutomorphisms generators U g s) =
      frameGroupPoints generators U g s := by
  unfold markingFrameAutomorphisms
  exact (freeSheafAutomorphismMulEquiv U.left (generators s)).apply_symm_apply _

/-- Marking-frame automorphisms commute with restriction. -/
private theorem markingFrameAutomorphisms_natural {U V : Over (Spec (CommRingCat.of k))}
    (f : V ⟶ U) (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) (s : sig.SortType) :
    markingFrameAutomorphisms generators V (f ≫ g) s =
      freeSheafAutomorphismPullback f.left (generators s) (markingFrameAutomorphisms generators U g s) := by
  apply (freeSheafAutomorphismEquiv V.left (generators s)).injective
  rw [markingFrameAutomorphisms_read, freeSheafAutomorphismEquiv_natural,
    markingFrameAutomorphisms_read, frameGroupPoints_natural]

/-- The pointwise right action changes the actual generating maps and uses their original representing bijection. -/
def markedFramePointAction (U : Over (Spec (CommRingCat.of k)))
    (x : U ⟶ Over.mk (Marked.markedSchemeBase P generators rank))
    (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    U ⟶ Over.mk (Marked.markedSchemeBase P generators rank) :=
  (Marked.markedSchemePointEquiv P generators rank U.left U.hom).symm
    (changeMarkClass P generators rank U.hom (markingFrameAutomorphisms generators U g)
      (Marked.markedSchemePointEquiv P generators rank U.left U.hom x))

/-- The identity acts trivially on marked-frame points. -/
private theorem markedFramePointAction_one (U : Over (Spec (CommRingCat.of k)))
    (x : U ⟶ Over.mk (Marked.markedSchemeBase P generators rank)) :
    markedFramePointAction P generators rank U x 1 = x := by
  unfold markedFramePointAction
  rw [markingFrameAutomorphisms_one, changeMarkClass_one, Equiv.symm_apply_apply]

/-- The marked-frame point action respects group multiplication. -/
private theorem markedFramePointAction_mul (U : Over (Spec (CommRingCat.of k)))
    (x : U ⟶ Over.mk (Marked.markedSchemeBase P generators rank))
    (g h : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    markedFramePointAction P generators rank U x (g * h) =
      markedFramePointAction P generators rank U (markedFramePointAction P generators rank U x g) h := by
  unfold markedFramePointAction
  rw [Equiv.apply_symm_apply, markingFrameAutomorphisms_mul, changeMarkClass_mul]

/-- Morphisms in a slice can be proved about using their original arrow and its composite base map. -/
private theorem overHom_induction {C : Type*} [Category C] {S : C}
    (P : ∀ {U V : Over S}, (V ⟶ U) → Prop)
    (h : ∀ (U V : C) (b : U ⟶ S) (f : V ⟶ U),
      P (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b))
    {U V : Over S} (f : V ⟶ U) : P f := by
  obtain ⟨U, ⟨⟨⟩⟩, ub⟩ := U
  obtain ⟨V, ⟨⟨⟩⟩, vb⟩ := V
  obtain ⟨fl, fr, fw⟩ := f
  change V ⟶ U at fl
  change U ⟶ S at ub
  change V ⟶ S at vb
  have wf : fl ≫ ub = vb := by simpa using fw
  subst vb
  have he : (⟨fl, fr, fw⟩ : Over.mk (fl ≫ ub) ⟶ Over.mk ub) = Over.homMk fl rfl := by
    apply Over.OverMorphism.ext
    rfl
  rw [he]
  exact h U V ub fl

/-- Transporting actions through natural representing bijections preserves their pointwise naturality. -/
private theorem equivAction_natural {A B Z W : Type*} (e : A ≃ Z) (d : B ≃ W)
    (f : A → B) (r : Z → W) (a : Z → Z) (b : W → W)
    (hn : ∀ x, d (f x) = r (e x)) (ha : ∀ z, r (a z) = b (r z)) (x : A) :
    d.symm (b (d (f x))) = f (e.symm (a (e x))) := by
  apply d.injective
  simp only [Equiv.apply_symm_apply, hn, ha]

/-- The marked-frame action on explicit test-scheme points commutes with restriction. -/
private theorem markedFramePointAction_natural_mk {T U : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (f : U ⟶ T)
    (x : Over.mk b ⟶ Over.mk (Marked.markedSchemeBase P generators rank))
    (g : Over.mk b ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    markedFramePointAction P generators rank (Over.mk (f ≫ b))
      (Over.homMk f rfl ≫ x) (Over.homMk f rfl ≫ g) =
      Over.homMk f rfl ≫ markedFramePointAction P generators rank (Over.mk b) x g := by
  have hg : markingFrameAutomorphisms generators (Over.mk (f ≫ b)) (Over.homMk f rfl ≫ g) =
      fun s => freeSheafAutomorphismPullback f (generators s)
        (markingFrameAutomorphisms generators (Over.mk b) g s) := by
    funext s
    exact markingFrameAutomorphisms_natural (U := Over.mk b) (V := Over.mk (f ≫ b))
      generators (Over.homMk f rfl) g s
  have ha (z : Marked.Mark P generators rank b) :
      Marked.markPullback P generators rank f b
        (changeMarkClass P generators rank b (markingFrameAutomorphisms generators (Over.mk b) g) z) =
      changeMarkClass P generators rank (f ≫ b)
        (markingFrameAutomorphisms generators (Over.mk (f ≫ b)) (Over.homMk f rfl ≫ g))
        (Marked.markPullback P generators rank f b z) := by
    rw [hg]
    exact changeMarkClass_pullback P generators rank f b z
      (markingFrameAutomorphisms generators (Over.mk b) g)
  dsimp only [markedFramePointAction, Over.mk_left, Over.mk_hom]
  exact equivAction_natural
    (Marked.markedSchemePointEquiv P generators rank T b)
    (Marked.markedSchemePointEquiv P generators rank U (f ≫ b))
    (fun y : Over.mk b ⟶ Over.mk (Marked.markedSchemeBase P generators rank) =>
      (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ y)
    (Marked.markPullback P generators rank f b)
    (changeMarkClass P generators rank b (markingFrameAutomorphisms generators (Over.mk b) g))
    (changeMarkClass P generators rank (f ≫ b)
      (markingFrameAutomorphisms generators (Over.mk (f ≫ b)) (Over.homMk f rfl ≫ g)))
    (Marked.markedSchemePointEquiv_natural P generators rank f b)
    ha x

/-- The marked-frame point action is natural in the test scheme. -/
private theorem markedFramePointAction_natural {U V : Over (Spec (CommRingCat.of k))}
    (f : V ⟶ U) (x : U ⟶ Over.mk (Marked.markedSchemeBase P generators rank))
    (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    markedFramePointAction P generators rank V (f ≫ x) (f ≫ g) =
      f ≫ markedFramePointAction P generators rank U x g := by
  exact overHom_induction
    (fun {U V} f => ∀ (x : U ⟶ Over.mk (Marked.markedSchemeBase P generators rank))
      (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X),
      markedFramePointAction P generators rank V (f ≫ x) (f ≫ g) =
        f ≫ markedFramePointAction P generators rank U x g)
    (fun T U b f => markedFramePointAction_natural_mk P generators rank b f) f x g

/-- Precomposing the actual generating frames gives the native right action on the representing marked scheme. -/
def markedFrameAction : RightSchemeAction (frameGroup (k := k) (sig := sig) generators)
    (Over.mk (Marked.markedSchemeBase P generators rank)) := by
  apply RightSchemeAction.ofPoints _ _ (markedFramePointAction P generators rank)
  · exact markedFramePointAction_natural P generators rank
  · intro U x
    change markedFramePointAction P generators rank U x 1 = x
    exact markedFramePointAction_one P generators rank U x
  · intro U x g h
    change markedFramePointAction P generators rank U x (g * h) = _
    exact markedFramePointAction_mul P generators rank U x g h

/-- The native action evaluates to the original marking action on every actual test morphism. -/
theorem markedFrameAction_points (U : Over (Spec (CommRingCat.of k)))
    (x : U ⟶ Over.mk (Marked.markedSchemeBase P generators rank))
    (g : U ⟶ (frameGroup (k := k) (sig := sig) generators).X) :
    CartesianMonoidalCategory.lift x g ≫ (markedFrameAction P generators rank).action =
      markedFramePointAction P generators rank U x g := by
  let X := Over.mk (Marked.markedSchemeBase P generators rank)
  let G := frameGroup (k := k) (sig := sig) generators
  have h := markedFramePointAction_natural P generators rank
    (CartesianMonoidalCategory.lift x g)
    (CartesianMonoidalCategory.fst X G.X) (CartesianMonoidalCategory.snd X G.X)
  dsimp only [X, G] at h
  rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] at h
  exact h.symm

/-- The marking-frame automorphism comparison agrees with the original group point. -/
private theorem markingFrameAutomorphisms_point {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    markingFrameAutomorphisms generators (Over.mk b)
      ((frameGroupPoints generators (Over.mk b)).symm
        (fun s => freeSheafAutomorphismEquiv T (generators s) (g s))) = g := by
  funext s
  apply (freeSheafAutomorphismEquiv T (generators s)).injective
  exact (markingFrameAutomorphisms_read generators (Over.mk b) _ s).trans
    (congrFun ((frameGroupPoints generators (Over.mk b)).apply_symm_apply _) s)

/-- The action on the representing scheme is exactly precomposition of the original marked sheaf maps. -/
theorem markedFrameAction_onMarkings {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k))
    (A : Marked.SchemeMarkedRealization P generators rank b)
    (g : ∀ s, Aut (Marked.freeModuleSheaf T (generators s))) :
    CartesianMonoidalCategory.lift
      ((Marked.markedSchemePointEquiv P generators rank T b).symm
        (Marked.markClass P generators rank A))
      ((frameGroupPoints generators (Over.mk b)).symm
        (fun s => freeSheafAutomorphismEquiv T (generators s) (g s))) ≫
        (markedFrameAction P generators rank).action =
      (Marked.markedSchemePointEquiv P generators rank T b).symm
        (Marked.markClass P generators rank (changeSchemeMarking P generators rank A g)) := by
  rw [markedFrameAction_points]
  unfold markedFramePointAction
  dsimp only [Over.mk_left, Over.mk_hom]
  rw [Equiv.apply_symm_apply]
  apply congrArg (Marked.markedSchemePointEquiv P generators rank T b).symm
  exact (congrArg (fun q => changeMarkClass P generators rank b q
    (Marked.markClass P generators rank A)) (markingFrameAutomorphisms_point generators b g)).trans
      (changeMarkClass_class P generators rank b g A)

end
end SHIGURE.RealizationFamilies.Quotient
