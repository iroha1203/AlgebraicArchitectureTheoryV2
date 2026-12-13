import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticComparisonMap

/-! # Strict coefficient change on all arithmetic comparisons

The independently restricted points determine the two endpoints. After
reindexing, the four underlying linear families still determine the entire
arrow, including its inverse data and its commuting square.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)
  {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
  [Algebra R S] [Algebra R S'] [Algebra R S'']

local notation "P" => ArithmeticMovingPoint E₀ E₁ d₀ d₁ D L₀ L₁
local notation "C" => ArithmeticBased E₀ E₁ d₀ d₁ D L₀ L₁
local notation "B" => arithmeticComparisonMap E₀ E₁ d₀ d₁ D L₀ L₁

/-- The identity fixes the whole change, with both families of Laws retained. -/
theorem ArithmeticMovingPoint.mapTestAlgebra_id (p : P S) :
    p.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ (AlgHom.id R S) = p :=
  Subtype.ext (MovingTestSemanticPoint.mapTestAlgebra_id E₀ E₁ d₀ d₁ D p.val)

/-- The two ways to restrict a point agree after reindexing the prescribed data. -/
theorem ArithmeticMovingPoint.mapTestAlgebra_comp (p : P S) (g : S →ₐ[R] S') (h : S' →ₐ[R] S'') :
    (p.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ g).mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ h =
      p.mapTestAlgebra E₀ E₁ d₀ d₁ D L₀ L₁ (h.comp g) :=
  Subtype.ext (MovingTestSemanticPoint.mapTestAlgebra_comp E₀ E₁ d₀ d₁ D p.val g h)

/-- Compare arrows over propositionally equal endpoints using their native linear families. -/
private theorem arithmeticComparison_heq {p q p' q' : C S} (f : p ⟶ q) (f' : p' ⟶ q')
    (hp : p = p') (hq : q = q')
    (sh : f.hom.sourceIso.hom = f'.hom.sourceIso.hom)
    (si : f.hom.sourceIso.inv = f'.hom.sourceIso.inv)
    (th : f.hom.targetIso.hom = f'.hom.targetIso.hom)
    (ti : f.hom.targetIso.inv = f'.hom.targetIso.inv) : HEq f f' := by
  cases hp
  cases hq
  exact heq_of_eq (InducedCategory.hom_ext (NaturalLinearComparison.ext
    (NaturalLinearModelIso.ext sh si) (NaturalLinearModelIso.ext th ti)))

/-- The prescribed-data transport leaves each restricted linear family unchanged. -/
theorem arithmeticComparisonMap_components (g : S →ₐ[R] S') {p q : C S} (f : p ⟶ q) :
    ((B g).map f).hom.sourceIso.hom = f.hom.sourceIso.hom.semanticBaseChange g.toRingHom ∧
    ((B g).map f).hom.sourceIso.inv = f.hom.sourceIso.inv.semanticBaseChange g.toRingHom ∧
    ((B g).map f).hom.targetIso.hom = f.hom.targetIso.hom.semanticBaseChange g.toRingHom ∧
    ((B g).map f).hom.targetIso.inv = f.hom.targetIso.inv.semanticBaseChange g.toRingHom :=
  NaturalLinearComparison.reindex_components (MovingFixedData.baseChange_algebraMap E₀ E₁ D g)
    (NaturalLinearComparison.baseChange f.hom g.toRingHom)

/-- Proposition 7.9(4) on the full comparison groupoid, including singular state maps. -/
theorem arithmeticComparisonMap_id (S : Type u) [CommRing S] [Algebra R S] :
    B (AlgHom.id R S) = 𝟭 (C S) := by
  have e (p : C S) : (B (AlgHom.id R S)).obj p = p :=
    ArithmeticMovingPoint.mapTestAlgebra_id E₀ E₁ d₀ d₁ D L₀ L₁ p
  refine CategoryTheory.Functor.hext e ?_
  intro p q f
  obtain ⟨sh, si, th, ti⟩ :=
    arithmeticComparisonMap_components E₀ E₁ d₀ d₁ D L₀ L₁ (AlgHom.id R S) f
  exact arithmeticComparison_heq E₀ E₁ d₀ d₁ D L₀ L₁ ((B (AlgHom.id R S)).map f) f (e p) (e q)
    (sh.trans (NaturalLinearStateFamily.semanticBaseChange_id _))
    (si.trans (NaturalLinearStateFamily.semanticBaseChange_id _))
    (th.trans (NaturalLinearStateFamily.semanticBaseChange_id _))
    (ti.trans (NaturalLinearStateFamily.semanticBaseChange_id _))

/-- Restricting every native comparison twice gives the composite restriction on the nose. -/
theorem arithmeticComparisonMap_comp (g : S →ₐ[R] S') (h : S' →ₐ[R] S'') :
    B g ⋙ B h = B (h.comp g) := by
  have e (p : C S) : (B h).obj ((B g).obj p) = (B (h.comp g)).obj p :=
    ArithmeticMovingPoint.mapTestAlgebra_comp E₀ E₁ d₀ d₁ D L₀ L₁ p g h
  refine CategoryTheory.Functor.hext e ?_
  intro p q f
  obtain ⟨sh, si, th, ti⟩ := arithmeticComparisonMap_components E₀ E₁ d₀ d₁ D L₀ L₁ g f
  obtain ⟨sh', si', th', ti'⟩ :=
    arithmeticComparisonMap_components E₀ E₁ d₀ d₁ D L₀ L₁ h ((B g).map f)
  obtain ⟨sh'', si'', th'', ti''⟩ :=
    arithmeticComparisonMap_components E₀ E₁ d₀ d₁ D L₀ L₁ (h.comp g) f
  refine arithmeticComparison_heq E₀ E₁ d₀ d₁ D L₀ L₁ ((B h).map ((B g).map f))
    ((B (h.comp g)).map f) (e p) (e q) ?_ ?_ ?_ ?_
  · rw [sh', sh, sh'']
    exact NaturalLinearStateFamily.semanticBaseChange_comp _ g.toRingHom h.toRingHom
  · rw [si', si, si'']
    exact NaturalLinearStateFamily.semanticBaseChange_comp _ g.toRingHom h.toRingHom
  · rw [th', th, th'']
    exact NaturalLinearStateFamily.semanticBaseChange_comp _ g.toRingHom h.toRingHom
  · rw [ti', ti, ti'']
    exact NaturalLinearStateFamily.semanticBaseChange_comp _ g.toRingHom h.toRingHom

end SHIGURE.PolynomialRealizations
