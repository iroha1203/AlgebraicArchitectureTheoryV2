import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedCoefficientObjects
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedTotalCoefficientComposition
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedTotalCoefficientUnit

/-! # Coefficient composition and units on every original vertex -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialIndexedNativeComparisons PolynomialTotalTerminals

section Conjugation

variable {X Y Z : Type*} [Category X] [Category Y] [Category Z]
  (F : X ⥤ Y) (G : Y ⥤ Z) (H : X ⥤ Z)
  {a b : X} {a' b' : Y} {a'' b'' a₀ b₀ : Z}

/-- Conjugating through the two actual coefficient towers transports the
same arrow as the single direct map, using only endpoint equality data. -/
private theorem coefficientConjugationTower (tower : F ⋙ G = H)
    (lF : a' = F.obj a) (rF : b' = F.obj b)
    (lG : a'' = G.obj a') (rG : b'' = G.obj b')
    (lH : a₀ = H.obj a) (rH : b₀ = H.obj b)
    (l : a'' = a₀) (r : b'' = b₀) (m : a ⟶ b) :
    eqToHom lG ≫ G.map (eqToHom lF ≫ F.map m ≫ eqToHom rF.symm) ≫ eqToHom rG.symm =
      eqToHom l ≫ (eqToHom lH ≫ H.map m ≫ eqToHom rH.symm) ≫ eqToHom r.symm := by
  subst H
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- The equality between a staged comparison and the direct comparison
transported along the original source and target object equalities. -/
private def CoefficientComparisonTransport {C : Type*} [Category C]
    {a b a₀ b₀ : C} (l : a = a₀) (r : b = b₀) (staged : a ⟶ b) (direct : a₀ ⟶ b₀) : Prop :=
  staged = eqToHom l ≫ direct ≫ eqToHom r.symm

/-- Use the three native vertex readouts while their endpoint categories
are abstract, leaving only the resulting comparison equation to specialize. -/
private theorem coefficientConjugationTower_of_readouts (tower : F ⋙ G = H)
    (lF : a' = F.obj a) (rF : b' = F.obj b)
    (lG : a'' = G.obj a') (rG : b'' = G.obj b')
    (lH : a₀ = H.obj a) (rH : b₀ = H.obj b)
    (l : a'' = a₀) (r : b'' = b₀)
    (m : a ⟶ b) (once : a' ⟶ b') (staged : a'' ⟶ b'') (direct : a₀ ⟶ b₀)
    (hF : once = eqToHom lF ≫ F.map m ≫ eqToHom rF.symm)
    (hG : staged = eqToHom lG ≫ G.map once ≫ eqToHom rG.symm)
    (hH : direct = eqToHom lH ≫ H.map m ≫ eqToHom rH.symm) :
    CoefficientComparisonTransport l r staged direct := by
  unfold CoefficientComparisonTransport
  rw [hG, hF, hH]
  exact coefficientConjugationTower F G H tower lF rF lG rG lH rH l r m

/-- Conjugating the genuine coefficient unit is the same equality
transport on the two original objects of the arrow. -/
private theorem coefficientConjugationUnit {C : Type*} [Category C] (F : C ⥤ C)
    (unit : F = 𝟭 C) {a b a' b' : C}
    (lF : a' = F.obj a) (rF : b' = F.obj b) (l : a' = a) (r : b' = b) (m : a ⟶ b) :
    eqToHom lF ≫ F.map m ≫ eqToHom rF.symm = eqToHom l ≫ m ≫ eqToHom r.symm := by
  cases unit
  rfl

/-- The identity is read in the same abstract comparison proposition. -/
private theorem coefficientConjugationUnit_of_readout {C : Type*} [Category C] (F : C ⥤ C)
    (unit : F = 𝟭 C) {a b a' b' : C}
    (lF : a' = F.obj a) (rF : b' = F.obj b) (l : a' = a) (r : b' = b)
    (m : a ⟶ b) (staged : a' ⟶ b')
    (readout : staged = eqToHom lF ≫ F.map m ≫ eqToHom rF.symm) :
    CoefficientComparisonTransport l r staged m := by
  unfold CoefficientComparisonTransport
  rw [readout]
  exact coefficientConjugationUnit F unit lF rF l r m

end Conjugation

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra k S] [Algebra k U]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- Read the same literal vertex from each whole object, independently
of the indexed comparison category. -/
private def comparisonVertexObject (v : Q.Vertex) (D : IndexedSemanticDiagram P (R := U)) :
    TotalCategory (polynomialTotalSemantics U) :=
  totalAtShape (P D.1) Q (same D.1) D.2 v

/-- One original vertex of every whole diagram and comparison. -/
def comparisonOriginalVertex (v : Q.Vertex) :
    letI := indexedSemanticGroupoid (R := U) P Q same T
    IndexedSemanticDiagram P (R := U) ⥤ TotalCategory (polynomialTotalSemantics U) := by
  letI := indexedSemanticGroupoid (R := U) P Q same T
  exact {
    obj := comparisonVertexObject P Q same v
    map := fun γ => (γ.vertexIso v).hom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The stated conjugation formula is the exact composition of the
three original vertex readouts, with the original comparison as input. -/
theorem coefficientVertex_comp_readout (b : R →ₐ[k] S) (c : S →ₐ[k] U)
    {D E : IndexedSemanticDiagram P (R := R)}
    (γ : Comparison T.theory.toTheoryIndex (T.nativeData (R := R)) D E) (v : Q.Vertex) :
    CoefficientComparisonTransport
      (congrArg (comparisonVertexObject P Q same v) (object_comp P b c D))
      (congrArg (comparisonVertexObject P Q same v) (object_comp P b c E))
      (vertexIso P Q same T c (comparison P Q same T b γ) v).hom
      (vertexIso P Q same T (c.comp b) γ v).hom :=
  coefficientConjugationTower_of_readouts
    (X := TotalCategory (polynomialTotalSemantics R))
    (Y := TotalCategory (polynomialTotalSemantics S))
    (Z := TotalCategory (polynomialTotalSemantics U))
    (totalFunctor b.toRingHom) (totalFunctor c.toRingHom) (totalFunctor (c.comp b).toRingHom)
    (a := totalAtShape (P D.1) Q (same D.1) D.2 v)
    (b := totalAtShape (P E.1) Q (same E.1) E.2 v)
    (a' := totalAtShape (P D.1) Q (same D.1) (object P b D).2 v)
    (b' := totalAtShape (P E.1) Q (same E.1) (object P b E).2 v)
    (a'' := totalAtShape (P D.1) Q (same D.1) (object P c (object P b D)).2 v)
    (b'' := totalAtShape (P E.1) Q (same E.1) (object P c (object P b E)).2 v)
    (a₀ := totalAtShape (P D.1) Q (same D.1) (object P (c.comp b) D).2 v)
    (b₀ := totalAtShape (P E.1) Q (same E.1) (object P (c.comp b) E).2 v)
    (totalFunctor_comp b.toRingHom c.toRingHom)
    (vertexEquality P Q same b D v) (vertexEquality P Q same b E v)
    (vertexEquality P Q same c (object P b D) v) (vertexEquality P Q same c (object P b E) v)
    (vertexEquality P Q same (c.comp b) D v) (vertexEquality P Q same (c.comp b) E v)
    (congrArg (comparisonVertexObject P Q same v) (object_comp P b c D))
    (congrArg (comparisonVertexObject P Q same v) (object_comp P b c E))
    (γ.vertexIso v).hom (vertexIso P Q same T b γ v).hom
    (vertexIso P Q same T c (comparison P Q same T b γ) v).hom
    (vertexIso P Q same T (c.comp b) γ v).hom
    (vertexIso_hom P Q same T b γ v)
    (vertexIso_hom P Q same T c (comparison P Q same T b γ) v)
    (vertexIso_hom P Q same T (c.comp b) γ v)

/-- The original coefficient unit specializes its one vertex readout
before checking equality of the complete original comparison. -/
theorem coefficientVertex_id_readout
    {D E : IndexedSemanticDiagram P (R := U)}
    (γ : Comparison T.theory.toTheoryIndex (T.nativeData (R := U)) D E) (v : Q.Vertex) :
    CoefficientComparisonTransport
      (congrArg (comparisonVertexObject P Q same v) (object_id P D))
      (congrArg (comparisonVertexObject P Q same v) (object_id P E))
      (vertexIso P Q same T (AlgHom.id k U) γ v).hom (γ.vertexIso v).hom :=
  coefficientConjugationUnit_of_readout
    (C := TotalCategory (polynomialTotalSemantics U))
    (totalFunctor (RingHom.id U)) totalFunctor_id
    (a := totalAtShape (P D.1) Q (same D.1) D.2 v)
    (b := totalAtShape (P E.1) Q (same E.1) E.2 v)
    (a' := totalAtShape (P D.1) Q (same D.1) (object P (AlgHom.id k U) D).2 v)
    (b' := totalAtShape (P E.1) Q (same E.1) (object P (AlgHom.id k U) E).2 v)
    (vertexEquality P Q same (AlgHom.id k U) D v)
    (vertexEquality P Q same (AlgHom.id k U) E v)
    (congrArg (comparisonVertexObject P Q same v) (object_id P D))
    (congrArg (comparisonVertexObject P Q same v) (object_id P E))
    (γ.vertexIso v).hom (vertexIso P Q same T (AlgHom.id k U) γ v).hom
    (vertexIso_hom P Q same T (AlgHom.id k U) γ v)

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
