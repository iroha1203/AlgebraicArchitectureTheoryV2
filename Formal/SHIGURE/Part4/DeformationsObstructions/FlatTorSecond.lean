import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorHomology

/-!
# Naturality of the flat comparison in the second module (Theorem 12.9)

The coefficient maps of Appendix C.3 act on the tensor complex in each
degree. We compare these chain maps before passing to homology so that
the comparison also applies to the maps of a short exact sequence.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {M N : ModuleCat.{u} R}

/-- The tensor comparison of Theorem 12.9 respects coefficient maps
over any algebra, before imposing flatness on scalar extension. -/
theorem distribute_second (X : ModuleCat.{u} R) (f : M ⟶ N) :
    (extend R S).map ((tensorLeft X).map f) ≫ (distribute S X N).hom =
      (distribute S X M).hom ≫ (tensorLeft ((extend R S).obj X)).map ((extend R S).map f) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change X ⊗[R] M at x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x m => rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

variable [Module.Flat R S] {X : ModuleCat.{u} R} (P : ProjectiveResolution X)

/-- Naturality of the chain isomorphism of Theorem 12.9 for coefficient
maps, using the flat extension of the given resolution. -/
theorem complexIso_second (f : M ⟶ N) :
    ((extend R S).mapHomologicalComplex _).map (modelMap P f) ≫ (complexIso S P N).hom =
      (complexIso S P M).hom ≫ modelMap (resolved S P) ((extend R S).map f) := by
  ext n : 1
  exact distribute_second S (P.complex.X n) f

/-- In every degree of (12.4), flat base change intertwines the action
of a coefficient map on Tor with that of its scalar extension. -/
theorem torChange_second (f : M ⟶ N) (n : ℕ) :
    (extend R S).map (((Tor' (ModuleCat.{u} R) n).obj X).map f) ≫ (torChange S P N n).hom =
      (torChange S P M n).hom ≫
        ((Tor' (ModuleCat.{u} S) n).obj ((extend R S).obj X)).map ((extend R S).map f) := by
  have h₁ := (extend R S).map_commSq (CommSq.mk (torIso_natural P f n))
  have h₂ := CommSq.mk (homologyIso_natural S (modelMap P f) n)
  have h₃ := (homologyFunctor (ModuleCat.{u} S) (ComplexShape.down ℕ) n).map_commSq
    (CommSq.mk (complexIso_second S P f))
  have h₄ := (CommSq.mk (torIso_natural (resolved S P) ((extend R S).map f) n)).vert_inv
  exact (h₁.vert_comp (h₂.vert_comp (h₃.vert_comp h₄))).w

end SHIGURE.DerivedTensor.FlatChange
