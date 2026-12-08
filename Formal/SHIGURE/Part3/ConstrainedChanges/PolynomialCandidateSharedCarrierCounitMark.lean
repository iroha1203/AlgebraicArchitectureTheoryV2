import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedCarrierCanonicalIso

/-! # Descend the original module mark through the specified local counits -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

private theorem composeModuleMarkSquares {C : Type*} [Category C] {A B D A' B' D' : C}
    {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'}
    (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ d = b ≫ g') :
    (f ≫ g) ≫ d = a ≫ (f' ≫ g') := by
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

section

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    {M N : X.Modules} (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    (B : FppfModuleDescentData cover)
    (ε : ∀ r, (Scheme.Modules.pullback (cover.f r)).obj M ≅ (B.obj r).obj)
    (mark : ∀ r, (B.obj r).obj ≅ (Scheme.Modules.pullback (cover.f r)).obj N)

/-- An ordinary counit square compares the canonical global transition
with the transition of the specified native module datum. -/
abbrev CarrierCounitCompatible :=
  ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q),
    (Scheme.Modules.pullback a).map (ε r).hom ≫ (B.hom q a b ha hb).hom =
      canonicalModuleTransition cover M qcM q a b ha hb ≫ (Scheme.Modules.pullback b).map (ε l).hom

/-- The ordinary original mark square compares the same native transition
with the canonical transition of the fixed source carrier. -/
abbrev CarrierMarkCompatible :=
  ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q),
    (Scheme.Modules.pullback a).map (mark r).hom ≫ canonicalModuleTransition cover N qcN q a b ha hb =
      (B.hom q a b ha hb).hom ≫ (Scheme.Modules.pullback b).map (mark l).hom

variable (hε : CarrierCounitCompatible cover qcM B ε)
    (hmark : CarrierMarkCompatible cover qcN B mark)

include qcM qcN hε hmark in
/-- The original compatible local marks glue to an actual isomorphism of
modules, with the prescribed component on every cover member. -/
theorem carrierMark_exists :
    ∃ f : M ≅ N, ∀ r, (Scheme.Modules.pullback (cover.f r)).mapIso f = ε r ≪≫ mark r := by
  refine canonicalModuleIso_exists cover qcM qcN (fun r => ε r ≪≫ mark r) ?_
  intro Y q r l a b ha hb
  simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp]
  exact composeModuleMarkSquares (hε q a b ha hb) (hmark q a b ha hb)

/-- Choose the module mark together with its exact original local readout,
at the abstract modules and the specified native descent datum. -/
noncomputable abbrev carrierMark :=
  Classical.choose (carrierMark_exists cover qcM qcN B ε mark hε hmark)

/-- The chosen mark retains the same counit and local isomorphism. -/
theorem carrierMark_on_member (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).mapIso (carrierMark cover qcM qcN B ε mark hε hmark) =
      ε r ≪≫ mark r :=
  Classical.choose_spec (carrierMark_exists cover qcM qcN B ε mark hε hmark) r

end

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
