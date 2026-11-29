import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackComponents

/-! # Opaque chart frames for linear pullback readings -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- The scheme-indexed pseudofunctor of quasi-coherent module sheaves supplies the descent and
pullback comparisons below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Postcomposing a readout factorization and substituting the remaining three-arrow composite
produces the shorter source-readout factorization. -/
theorem atlasPostLinearReading {C : Type*} [Category C]
    {S T U V W L R : C} (m : S ⟶ T) (b : T ⟶ U) (c : U ⟶ R)
    (p : S ⟶ V) (a : V ⟶ W) (g : W ⟶ L) (h : L ⟶ U) (n : W ⟶ R)
    (hb : m ≫ b = p ≫ a ≫ g ≫ h) (hc : g ≫ h ≫ c = n) :
    m ≫ (b ≫ c) = p ≫ (a ≫ n) := by
  rw [← Category.assoc, hb]
  simp only [Category.assoc]
  rw [hc]

/-- Linear chart arrows remain opaque while their proved component
formulas are combined. This does not assume a descended comparison law. -/
theorem atlasLinearReadoutFromComponents {C : Type*} [Category C]
    {S T U V W L R : C} (m : S ⟶ T) (p : S ⟶ V)
    (lB : T ⟶ R) (lS : V ⟶ R) (b : T ⟶ U) (c : U ⟶ R)
    (a : V ⟶ W) (g : W ⟶ L) (h : L ⟶ U) (n : W ⟶ R)
    (hB : lB = b ≫ c) (hS : lS = a ≫ n)
    (hb : m ≫ b = p ≫ a ≫ g ≫ h) (hc : g ≫ h ≫ c = n) :
    m ≫ lB = p ≫ lS :=
  (congrArg (m ≫ ·) hB).trans
    ((atlasPostLinearReading m b c p a g h n hb hc).trans
      (congrArg (p ≫ ·) hS.symm))

end SHIGURE.SchemeDescent
