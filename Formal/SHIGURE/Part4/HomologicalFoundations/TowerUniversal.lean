import Formal.SHIGURE.Part4.HomologicalFoundations.TowerCokernel
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerEffacement

/-!
# Universality of the shift cokernel (Appendix C.4)

Implementation notes. To map the six-term sequence to any cohomological
δ-functor one needs just its first two functors and connecting maps. We
work with arbitrary target functors and ask only for naturality and the
vanishing of the composite with the preceding map. For a source sequence
A → B → C the comparison uses the two maps to A → J(B) → J(B)/A,
one from the given sequence and one from the effacement of A. In particular
there is no injectivity assumption on J(A).
-/

noncomputable section
namespace SHIGURE.CountableTower.Tower

open CategoryTheory
universe u v
variable {R : Type u} [CommRing R] {A B C : Tower.{u,v} R}

/-- C.4, the connecting map surjects onto the shift cokernel if the
middle term has vanishing first derived limit. -/
theorem SES.delta_surjective (s : SES A B C) (hb : Subsingleton B.L1) :
    Function.Surjective s.delta :=
  fun x => (exact_connecting_mapL1 _ _ s.mono s.epi s.exact x).mp (hb.elim _ _)

/-- The canonical effacement sequence of C.4. -/
def canonical (A : Tower.{u,v} R) :=
  quotientSES (includeEnvelope A) (includeEnvelope_injective A)

variable {F G : Tower.{u,v} R ⥤ ModuleCat.{v} R}

/-- The first connecting operation of a target δ-functor. Only the two
laws used by the universal construction are required. -/
structure Connecting (F G : Tower.{u,v} R ⥤ ModuleCat.{v} R) where
  /-- The target connecting map for each short exact sequence. -/
  δ : ∀ {X Y Z : Tower.{u,v} R}, SES X Y Z → (F.obj Z →ₗ[R] G.obj X)
  /-- The composite from the middle term vanishes. -/
  zero : ∀ {X Y Z : Tower.{u,v} R} (s : SES X Y Z) (y : F.obj Y), δ s (F.map s.p y) = 0
  /-- Naturality under a morphism of short exact sequences. -/
  natural : ∀ {X Y Z X' Y' Z' : Tower.{u,v} R} (s : SES X Y Z) (t : SES X' Y' Z')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z'),
    s.i ≫ b = a ≫ t.i → s.p ≫ c = b ≫ t.p →
    ∀ x : F.obj Z, G.map a (δ s x) = δ t (F.map c x)

/-- C.4, the shift connecting maps satisfy the target laws themselves. -/
def shiftConnecting (R : Type u) [CommRing R] :
    Connecting (limFunctor.{u,v} (R := R)) limOneFunctor where
  δ s := s.delta
  zero s y := (exact_mapL_connecting _ _ s.mono s.epi s.exact _).mpr ⟨y, rfl⟩
  natural s t a b c hi hp := s.delta_natural t a b c hi hp

namespace Connecting

variable (d : Connecting F G) (α : limFunctor ⟶ F)

/-- C.4, the degree-zero transformation followed by the target connecting map. -/
def composite (s : SES A B C) : C.L →ₗ[R] G.obj A :=
  (d.δ s).comp (α.app C).hom

/-- The comparison kills the image of the middle term by naturality of α. -/
theorem composite_zero (s : SES A B C) (y : B.L) :
    d.composite α s (mapL s.p y) = 0 := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality s.p)) y
  change (α.app C) (mapL s.p y) = (F.map s.p) ((α.app B) y) at h
  exact (congrArg (d.δ s) h).trans (d.zero s _)

/-- Descend the composite through the connecting map of an effacing sequence. -/
def factor (s : SES A B C) (h : Subsingleton B.L1) : A.L1 →ₗ[R] G.obj A :=
  descend (exact_mapL_connecting _ _ s.mono s.epi s.exact)
    (s.delta_surjective h) _ (d.composite_zero α s)

/-- Descent recovers the specified value on every connecting class. -/
theorem factor_delta (s : SES A B C) (h : Subsingleton B.L1) (x : C.L) :
    d.factor α s h (s.delta x) = d.δ s (α.app C x) :=
  descend_apply _ _ _ (d.composite_zero α s) x

/-- Compatibility when the target sequence effaces its first object. -/
theorem factor_natural {A' B' C' : Tower.{u,v} R}
    (s : SES A B C) (t : SES A' B' C') (h : Subsingleton B'.L1)
    (a : A ⟶ A') (b : B ⟶ B') (hi : s.i ≫ b = a ≫ t.i) (x : C.L) :
    d.factor α t h (mapL1 a (s.delta x)) = G.map a (d.δ s (α.app C x)) := by
  obtain ⟨c, hc⟩ := s.extend t a b hi
  rw [s.delta_natural t a b c hi hc, factor_delta, d.natural s t a b c hi hc]
  exact congrArg (d.δ t) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (α.naturality c)) x)

/-- The natural transformation in degree one, determined on the canonical sequences. -/
def extend : limOneFunctor ⟶ G where
  app X := ModuleCat.ofHom (d.factor α (canonical X) (envelope_vanishes X))
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (canonical X).delta_surjective (envelope_vanishes X) z
    change d.factor α (canonical Y) (envelope_vanishes Y) (mapL1 f ((canonical X).delta x)) =
      G.map f (d.factor α (canonical X) (envelope_vanishes X) ((canonical X).delta x))
    rw [factor_delta]
    exact d.factor_natural α (canonical X) (canonical Y) (envelope_vanishes Y) f (envelopeMap f) (includeEnvelope_natural f) x

/-- Universality in C.4, comparison with every short exact sequence,
including those whose middle tower has nonzero first derived limit. -/
theorem extend_delta (s : SES A B C) (x : C.L) :
    (d.extend α).app A (s.delta x) = d.δ s (α.app C x) := by
  let e := s.i ≫ includeEnvelope B
  have he (n : ℕ) : Function.Injective (e.app n) :=
    (includeEnvelope_injective B n).comp (s.mono n)
  let t := quotientSES e he
  have aux {Y Z : Tower.{u,v} R} (q : SES A Y Z) (b : Y ⟶ envelope B)
      (hb : q.i ≫ b = e) (v : Z.L) :
      d.factor α t (envelope_vanishes B) (q.delta v) = d.δ q (α.app Z v) := by
    have h := d.factor_natural α q t (envelope_vanishes B) (𝟙 A) b
      (by rw [Category.id_comp]; exact hb) v
    rw [G.map_id, ModuleCat.id_apply] at h
    have hId (y : A.L1) : mapL1 (𝟙 A) y = y := by
      obtain ⟨z, rfl⟩ := (LinearMap.range A.phi).mkQ_surjective y
      rfl
    rwa [hId] at h
  rw [← aux s (includeEnvelope B) rfl x]
  obtain ⟨z, hz⟩ := (canonical A).delta_surjective (envelope_vanishes A) (s.delta x)
  rw [← hz]
  exact (d.factor_delta α (canonical A) (envelope_vanishes A) z).trans
    (aux (canonical A) (envelopeMap s.i) (includeEnvelope_natural s.i) z).symm

/-- C.4, existence and uniqueness for the universal connecting transformation. -/
theorem existsUnique_extension :
    ∃! β : limOneFunctor ⟶ G, ∀ {X Y Z : Tower.{u,v} R} (s : SES X Y Z) (x : Z.L),
      β.app X (s.delta x) = d.δ s (α.app Z x) := by
  refine ⟨d.extend α, fun s x => d.extend_delta α s x, ?_⟩
  intro β hβ
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (canonical X).delta_surjective (envelope_vanishes X) z
  exact (hβ _ _).trans (d.extend_delta α _ _).symm

end Connecting
end SHIGURE.CountableTower.Tower
