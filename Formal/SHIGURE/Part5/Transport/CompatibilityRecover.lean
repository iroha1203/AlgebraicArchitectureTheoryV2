import Formal.SHIGURE.Part5.Transport.CompatibilityNames

/-!
# 構成14.10c　全代数上の包含から保持図式の一致を得る

## Implementation notes

基底の理論射を揃えた後は点の包含が単射なので、各辺で実際の状態写像まで一意に復元できる。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open PolynomialIndexedPoints
/-- 理論への射影が等しい二つの図式の辺で、頂点の等式を介した正方形が理論上可換。 -/
theorem base_match {F G : J ⥤ TotalCategory (polynomialTotalSemantics R)}
    (h : F ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) =
      G ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R))
    (m : ∀ i, F.obj i = G.obj i) {i j : J} (f : i ⟶ j) :
    (F.map f ≫ eqToHom (m j)).base = (eqToHom (m i) ≫ G.map f).base := by
  let p := Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)
  change p.map (F.map f ≫ eqToHom (m j)) = p.map (eqToHom (m i) ≫ G.map f)
  rw [p.map_comp, p.map_comp, eqToHom_map, eqToHom_map]
  have q := (eqToHom h).naturality f
  simp only [eqToHom_app] at q
  exact q

/-- 名前を付けた後の点作用は同じ。 -/
theorem byName_points {A B : TotalCategory (polynomialTotalSemantics R)}
    (f : A ⟶ B) (L : Type u) [CommRing L] [Algebra R L] (x : Points L (named A)) :
    PolynomialIndexedPoints.map L ((byName R).map f) x = PolynomialIndexedPoints.map L f x := by
  change PolynomialIndexedPoints.map L ((naming A).inv ≫ f ≫ (naming B).hom) x = _
  simp only [PolynomialIndexedPoints.map_comp, Function.comp_apply, naming_inv_points,
    naming_hom_points]

/-- 二つの包含の可換性と指定理論の一致から図式の一致を証明する。 -/
theorem recover {F G Y Z : J ⥤ TotalCategory (polynomialTotalSemantics R)}
    (e : F = Y ⋙ byName R)
    (h : G ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) =
      Z ⋙ Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R))
    (a : ∀ i (L : Type u), Points L (G.obj i) → Points L (F.obj i))
    (c : ∀ i (L : Type u) [CommRing L] [Algebra R L], Points L (Z.obj i) → Points L (Y.obj i))
    (inj : ∀ i (L : Type u) [CommRing L] [Algebra R L], Function.Injective (c i L))
    (pa : ∀ {i j : J} (f : i ⟶ j) (L : Type u) [CommRing L] [Algebra R L] x,
      a j L (PolynomialIndexedPoints.map L (G.map f) x) =
        PolynomialIndexedPoints.map L (F.map f) (a i L x))
    (pc : ∀ {i j : J} (f : i ⟶ j) (L : Type u) [CommRing L] [Algebra R L] x,
      c j L (PolynomialIndexedPoints.map L (Z.map f) x) =
        PolynomialIndexedPoints.map L (Y.map f) (c i L x))
    (matchAt : ∀ i, ∃ m : G.obj i = Z.obj i, ∀ (L : Type u) [CommRing L] [Algebra R L] x,
      c i L (PolynomialIndexedPoints.map L (eqToHom m) x) =
        PolynomialIndexedPoints.map L (eqToHom (congrArg (fun T => T.obj i) e)) (a i L x)) :
    G = Z := by
  subst F
  choose m hm using matchAt
  refine CategoryTheory.Functor.ext m ?_
  intro i j f
  have q : G.map f ≫ eqToHom (m j) = eqToHom (m i) ≫ Z.map f := by
    apply total_hom_ext (base_match h m f)
    intro L _ _
    funext x
    apply inj j L
    rw [PolynomialIndexedPoints.map_comp, PolynomialIndexedPoints.map_comp,
      Function.comp_apply, Function.comp_apply, hm, pa, pc, hm]
    simp only [eqToHom_refl, PolynomialIndexedPoints.map_id, id_eq]
    exact byName_points (Y.map f) L (a i L x)
  rw [← Category.assoc, ← q, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end SHIGURE.Transport.Constraint.Compatibility.Supported
