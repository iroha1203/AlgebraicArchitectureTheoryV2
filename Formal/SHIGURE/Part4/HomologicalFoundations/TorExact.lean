import Formal.SHIGURE.Part4.HomologicalFoundations.TorSequence

/-!
# The long exact sequence of Tor in Appendix C.3

Implementation notes. The three adjacent exactness statements use the same
connecting morphism, transported from the homology of a single resolution.
The terms and arrows outside that boundary are those of mathlib Tor'.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X : ModuleCat.{u} R}
  (P : ProjectiveResolution X)
  {S T : ShortComplex (ModuleCat.{u} R)}

/-- Transfer exactness of a homology sequence to its identified modules. -/
theorem transfer {A B C : ModuleCat.{u} R} {L : ShortComplex (ModuleCat.{u} R)}
    (h : L.Exact) (f : A ⟶ B) (g : B ⟶ C) (a : A ≅ L.X₁) (b : B ≅ L.X₂) (c : C ≅ L.X₃)
    (hf : a.hom ≫ L.f = f ≫ b.hom) (hg : b.hom ≫ L.g = g ≫ c.hom) :
    Function.Exact f.hom g.hom := by
  have hz : f ≫ g = 0 := by
    rw [← cancel_mono c.hom, Category.assoc, ← hg, ← Category.assoc, ← hf, Category.assoc,
      L.zero, Limits.comp_zero, Limits.zero_comp]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk f g hz)).mp (ShortComplex.exact_of_iso
      (ShortComplex.isoMk a b c hf hg).symm h)

/-- Action of Tor in the coefficient variable of C.3. -/
abbrev torMap (X : ModuleCat.{u} R) {A B : ModuleCat.{u} R} (f : A ⟶ B) (n : ℕ) :
    tor X A n ⟶ tor X B n :=
  ((Tor' (ModuleCat.{u} R) n).obj X).map f

/-- C.3, the connecting morphism for all consecutive homological degrees. -/
def delta (P : ProjectiveResolution X) (h : S.ShortExact) (n : ℕ) : tor X S.X₃ (n+1) ⟶ tor X S.X₁ n :=
  (torIso P S.X₃ (n+1)).hom ≫ boundary P h n ≫ (torIso P S.X₁ n).inv

/-- On the chosen model the connecting map is the usual homology boundary. -/
theorem delta_hom (h : S.ShortExact) (n : ℕ) :
    delta P h n ≫ (torIso P S.X₁ n).hom = (torIso P S.X₃ (n+1)).hom ≫ boundary P h n := by
  rw [delta, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Exactness between the two maps induced from coefficients. -/
theorem exact_middle (X : ModuleCat.{u} R) (h : S.ShortExact) (n : ℕ) :
    Function.Exact (torMap X S.f n).hom (torMap X S.g n).hom :=
  transfer ((sequence_exact (resolution X) h).homology_exact₂ n) _ _
    (torIso _ _ _) (torIso _ _ _) (torIso _ _ _)
    (torIso_natural _ S.f n).symm (torIso_natural _ S.g n).symm

/-- Exactness immediately before the connecting morphism. -/
theorem exact_before (h : S.ShortExact) (n : ℕ) :
    Function.Exact (torMap X S.g (n+1)).hom (delta P h n).hom :=
  transfer ((sequence_exact P h).homology_exact₃ (n+1) n (by simp)) _ _
    (torIso P _ _) (torIso P _ _) (torIso P _ _)
    (torIso_natural P S.g (n+1)).symm (delta_hom P h n).symm

/-- Exactness immediately after the connecting morphism. -/
theorem exact_after (h : S.ShortExact) (n : ℕ) :
    Function.Exact (delta P h n).hom (torMap X S.f n).hom :=
  transfer ((sequence_exact P h).homology_exact₁ (n+1) n (by simp)) _ _
    (torIso P _ _) (torIso P _ _) (torIso P _ _)
    (delta_hom P h n).symm (torIso_natural P S.f n).symm

/-- Naturality in morphisms of short exact coefficient sequences. -/
theorem delta_natural (f : S ⟶ T) (h : S.ShortExact) (h' : T.ShortExact) (n : ℕ) :
    delta P h n ≫ torMap X f.τ₁ n = torMap X f.τ₃ (n+1) ≫ delta P h' n := by
  rw [← cancel_mono (torIso P T.X₁ n).hom, Category.assoc, Category.assoc,
    torMap, torMap, torIso_natural, ← Category.assoc, delta_hom, delta_hom,
    Category.assoc, boundary_natural P f h h', ← Category.assoc, ← torIso_natural, Category.assoc]

end SHIGURE.DerivedTensor
