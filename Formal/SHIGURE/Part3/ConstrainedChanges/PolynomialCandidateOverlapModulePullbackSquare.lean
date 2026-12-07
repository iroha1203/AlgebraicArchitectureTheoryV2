import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPseudofunctor

/-! # An original module square through the prescribed composite pullbacks -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations

/-- The same two horizontal maps commute after all four module objects
are identified by their actual composition comparisons. -/
private theorem conjugateModuleSquare {C : Type*} [Category* C]
    {A B A' B' U V U' V' : C}
    (a : A ≅ U) (b : B ≅ V) (a' : A' ≅ U') (b' : B' ≅ V')
    (H : A ⟶ B) (K : A' ⟶ B') (L : U ⟶ V) (M : U' ⟶ V')
    (c : A ⟶ A') (d : B ⟶ B')
    (left : H ≫ b.hom = a.hom ≫ L) (right : K ≫ b'.hom = a'.hom ≫ M)
    (middle : H ≫ d = c ≫ K) :
    L ≫ (b.inv ≫ d ≫ b'.hom) = (a.inv ≫ c ≫ a'.hom) ≫ M := by
  have leftInv : L ≫ b.inv = a.inv ≫ H := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
      (congrArg (fun z => a.inv ≫ z ≫ b.inv) left).symm
  calc
    _ = a.inv ≫ (H ≫ d) ≫ b'.hom := by
      rw [← Category.assoc L b.inv, leftInv]
      simp only [Category.assoc]
    _ = a.inv ≫ (c ≫ K) ≫ b'.hom :=
      congrArg (fun z => a.inv ≫ z ≫ b'.hom) middle
    _ = _ := by
      simp only [Category.assoc]
      rw [right]

/-- An arbitrary prescribed test triangle transports the actual geometric
overlap square without changing its two original horizontal maps. -/
theorem modulePullbackSquare_along
    {X₁ X₂ Y Z : Scheme.{u}} (p : Y ⟶ X₁) (q : Y ⟶ X₂)
    (g : Z ⟶ Y) (gp : Z ⟶ X₁) (gq : Z ⟶ X₂) (hp : g ≫ p = gp) (hq : g ≫ q = gq)
    {A B : X₁.Modules} {A' B' : X₂.Modules} (H : A ⟶ B) (K : A' ⟶ B')
    (a : (Scheme.Modules.pullback p).obj A ⟶ (Scheme.Modules.pullback q).obj A')
    (b : (Scheme.Modules.pullback p).obj B ⟶ (Scheme.Modules.pullback q).obj B')
    (square : (Scheme.Modules.pullback p).map H ≫ b = a ≫ (Scheme.Modules.pullback q).map K) :
    (Scheme.Modules.pullback gp).map H ≫
        ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app B).inv ≫
        (Scheme.Modules.pullback g).map b ≫
        ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app B').hom =
      (((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app A).inv ≫
        (Scheme.Modules.pullback g).map a ≫
        ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app A').hom) ≫
        (Scheme.Modules.pullback gq).map K := by
  let c := Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp
  let d := Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq
  have left : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback p).map H) ≫ (c.app B).hom =
      (c.app A).hom ≫ (Scheme.Modules.pullback gp).map H := c.hom.naturality H
  have right : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback q).map K) ≫ (d.app B').hom =
      (d.app A').hom ≫ (Scheme.Modules.pullback gq).map K := d.hom.naturality K
  have middle := congrArg (fun f => (Scheme.Modules.pullback g).map f) square
  dsimp only at middle
  rw [Functor.map_comp, Functor.map_comp] at middle
  exact conjugateModuleSquare (c.app A) (c.app B) (d.app A') (d.app B')
    ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback p).map H))
    ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback q).map K))
    ((Scheme.Modules.pullback gp).map H) ((Scheme.Modules.pullback gq).map K)
    ((Scheme.Modules.pullback g).map a) ((Scheme.Modules.pullback g).map b)
    left right middle

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
