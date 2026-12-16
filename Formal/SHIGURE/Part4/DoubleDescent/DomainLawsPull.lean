import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion

/-!
# Flat pullback and detection of inclusion Laws in Theorem 10.3

Both sides of a clause use the same comparison of input tensors.
Transporting factors along the two domain isomorphisms therefore reduces
the test on a restricted model to the ordinary module pullback test.
-/

noncomputable section
namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u v
variable {X Y : Scheme.{u}} {sig : Signature.{u}}

/-- Transport the factorization in `holds_iff_factor` through two squares
with a common isomorphism on the ambient object. -/
private theorem factor_iff_of_squares {C : Type*} [Category* C]
    {L M N L' M' N' : C} {i : L ⟶ M} {j : N ⟶ M} {i' : L' ⟶ M'} {j' : N' ⟶ M'}
    {a : L ≅ L'} {b : M ≅ M'} {d : N ≅ N'}
    (hi : a.hom ≫ i' = i ≫ b.hom) (hj : d.hom ≫ j' = j ≫ b.hom) :
    (∃ g, g ≫ j' = i') ↔ ∃ g, g ≫ j = i := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨a.hom ≫ g ≫ d.inv, ?_⟩
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, ← hj, ← hi, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, hg]
  · rintro ⟨g, hg⟩
    refine ⟨a.inv ≫ g ≫ d.hom, ?_⟩
    rw [Category.assoc, Category.assoc, hj, ← Category.assoc g, hg, ← hi,
      Iso.inv_hom_id_assoc]

/-- For the flat restrictions of Setting 10.1, test `Holds` directly on
the pullbacks of the two original inclusions. -/
theorem holds_pullback_iff_factor (f : Y ⟶ X) [Flat f] (A : TensorDomains.Model X sig)
    (c : Clause sig) :
    Holds ((DomainCover.pull sig f).obj A) c ↔
      ∃ g, g ≫ (Scheme.Modules.pullback f).map (arrow A c.2.2) =
        (Scheme.Modules.pullback f).map (arrow A c.2.1) :=
  (holds_iff_factor ((DomainCover.pull sig f).obj A) c).trans
    (factor_iff_of_squares (pull_arrow f A c.2.1) (pull_arrow f A c.2.2))

/-- Flat restriction in Setting 10.1 preserves an inclusion Law by
pulling back its factor map. -/
theorem holds_pullback (f : Y ⟶ X) [Flat f] (A : TensorDomains.Model X sig)
    (c : Clause sig) (h : Holds A c) : Holds ((DomainCover.pull sig f).obj A) c := by
  obtain ⟨g, hg⟩ := (holds_iff_factor A c).mp h
  refine (holds_pullback_iff_factor f A c).mpr ⟨(Scheme.Modules.pullback f).map g, ?_⟩
  rw [← CategoryTheory.Functor.map_comp, hg]

/-- Theorem 10.3 for an inclusion Law. Quasi-coherence of the two domains
and the input tensor gives reflection along any fppf cover. -/
theorem holds_iff_cover (U : FppfCover.{u,v} X) (A : TensorDomains.Model X sig)
    (c : Clause sig) :
    Holds A c ↔ ∀ i,
      letI : Flat (U.f i) := (U.map_prop i).1
      Holds ((DomainCover.pull sig (U.f i)).obj A) c := by
  refine (holds_iff_factor A c).trans ((TensorMono.factor_iff_cover U
    (A.obj.property (Sum.inr (Sum.inr c.2.1.val)))
    (tensorModules_isQuasiCoherent (carrier A.obj) (fun s => A.obj.property (Sum.inl s)) c.1)
    (A.obj.property (Sum.inr (Sum.inr c.2.2.val)))
    (arrow A c.2.1) (arrow A c.2.2)).trans ?_)
  apply forall_congr'
  intro i
  letI : Flat (U.f i) := (U.map_prop i).1
  exact (holds_pullback_iff_factor (U.f i) A c).symm

end SHIGURE.DomainLaws
