import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisBundles

/-! # Detecting arrows of polynomial declaration data in Definition 10.4 -/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge
universe u v w t a b' c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- All structure-preserving linear maps are detected before testing the
declaration equations, provided the comparison detects quasi-coherent maps. -/
theorem baseChange_hom_ext {ι : Type t} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [(CoeffPairs.Nerve.compare quasiCoherentModulesPseudofunctor f).Faithful]
    {A B : (wholeContext r b S).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange r b K (f a)).apply.map m = (baseChange r b K (f a)).apply.map n) :
    m = n := by
  apply Transition.hom_ext
  funext i
  apply SheafPolynomialHom.ext
  funext s
  apply bundle_ext f ((A.obj i).carrierRank s).1 ((B.obj i).carrierRank s).1
  intro a
  rw [← baseChange_map_onSort r b K (f a) m, ← baseChange_map_onSort r b K (f a) n, h a]

/-- The fppf comparison of Theorem 10.6 detects morphisms of declaration data. -/
theorem fppf_hom_ext (C : FppfCover.{u,t} S)
    {A B : (wholeContext r b S).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange r b K (C.f a)).apply.map m =
      (baseChange r b K (C.f a)).apply.map n) : m = n := by
  letI := CoeffPairs.Nerve.fppf C
  exact baseChange_hom_ext r b K C.f h

/-- Detection on the given Zariski cover in Theorem 10.6. -/
theorem openCover_hom_ext (C : Scheme.OpenCover.{t} S)
    {A B : (wholeContext r b S).Raw K} {m n : A ⟶ B}
    (h : ∀ a, (baseChange r b K (C.f a)).apply.map m =
      (baseChange r b K (C.f a)).apply.map n) : m = n := by
  letI := CoeffPairs.Nerve.zariski C
  exact baseChange_hom_ext r b K C.f h

end SHIGURE.PolySupport
