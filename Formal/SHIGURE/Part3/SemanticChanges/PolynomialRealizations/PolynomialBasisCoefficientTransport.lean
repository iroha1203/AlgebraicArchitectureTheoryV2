import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticTransport

/-! # Arbitrary coefficient transport of polynomial basis actions

Proposition 7.9(2,4)'s comparison is defined on the original natural maps over
restricted scalar algebras. Entrywise ring transport of general linear matrices
produces the transported bases; no flatness premise occurs.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open ConstrainedChanges.PolynomialNaturalMaps

variable {R S : Type u} [CommRing R] [CommRing S]

namespace PolynomialBasisFamily

/-- Entrywise coefficient transport on every independently chosen invertible basis. -/
def mapRing {σ : Type u} {m : σ → ℕ} (f : R →+* S) :
    PolynomialBasisFamily R m →* PolynomialBasisFamily S m where
  toFun G s := Matrix.GeneralLinearGroup.map f (G s)
  map_one' := by funext s; exact map_one _
  map_mul' G F := by funext s; exact map_mul _ _ _

/-- Extracted basis matrices transport entry by entry along the original ring map. -/
theorem mapRing_matrices {σ : Type u} {m : σ → ℕ}
    (f : R →+* S) (G : PolynomialBasisFamily R m) :
    (mapRing f G).matrices = G.matrices.map f := rfl

/-- The entrywise transported basis represents the original restricted natural family. -/
theorem mapRing_natural {σ : Type u} {m : σ → ℕ}
    (f : R →+* S) (G : PolynomialBasisFamily R m) :
    (mapRing f G).natural = G.natural.semanticBaseChange f := by
  apply NaturalLinearStateFamily.matrices_injective
  rw [natural_matrices, NaturalLinearStateFamily.matrices_semanticBaseChange,
    natural_matrices, mapRing_matrices]

/-- On every target algebra the transported basis is its original carrier map. -/
theorem mapRing_natural_app {σ : Type u} {m : σ → ℕ}
    (f : R →+* S) (G : PolynomialBasisFamily R m)
    (U : Type u) [CommRing U] [Algebra S U] (s : σ) (x : Fin (m s) → U) :
    letI : Algebra R U := Algebra.compHom U f
    (mapRing f G).natural.app U s x = G.natural.app U s x := by
  rw [mapRing_natural]
  rfl

variable {sig : Signature.{u}} {m : sig.SortType → ℕ}

/-- Typed input basis substitution commutes with all coefficient homomorphisms. -/
theorem mapRing_inputMap (f : R →+* S) (G : PolynomialBasisFamily R m)
    (Γ : List sig.SortType) (U : Type u) [CommRing U] [Algebra S U]
    (x : InputCoordinate m Γ → U) :
    letI : Algebra R U := Algebra.compHom U f
    (mapRing f G).inputMap Γ U x = G.inputMap Γ U x := by
  funext p
  exact congrFun (mapRing_natural_app f G U p.1.1 (fun j => x ⟨p.1, j⟩)) p.2

/-- Conjugation of an independent primitive commutes with scalar restriction. -/
theorem conjugatePrimitive_baseChange (f : R →+* S) (G : PolynomialBasisFamily R m)
    (Γ : List sig.SortType) (s : sig.SortType)
    (p : NaturalMap R (InputCoordinate m Γ) (ULift.{u} (Fin (m s)))) :
    restrictNaturalMap f (G.conjugatePrimitive Γ s p) =
      (mapRing f G).conjugatePrimitive Γ s (restrictNaturalMap f p) := by
  apply NaturalMap.ext
  intro U inst alg
  letI : Algebra R U := Algebra.compHom U f
  funext x j
  change G⁻¹.natural.app U s (fun k => p.app U (G.inputMap Γ U x) ⟨k⟩) j.down =
    (mapRing f G)⁻¹.natural.app U s
      (fun k => p.app U ((mapRing f G).inputMap Γ U x) ⟨k⟩) j.down
  rw [← map_inv (mapRing f) G, mapRing_natural_app, mapRing_inputMap]

end PolynomialBasisFamily

variable {sig : Signature.{u}} {m : sig.SortType → ℕ}

/-- Arbitrary coefficient change commutes with every original polynomial primitive's basis action. -/
theorem NaturalStructure.changeBasis_baseChange (A : NaturalStructure R sig m)
    (G : PolynomialBasisFamily R m) (f : R →+* S) :
    (A.changeBasis G).baseChange f =
      (A.baseChange f).changeBasis (PolynomialBasisFamily.mapRing f G) := by
  apply NaturalStructure.ext
  · funext t
    exact PolynomialBasisFamily.conjugatePrimitive_baseChange f G _ _ (A.total t)
  · funext q
    exact PolynomialBasisFamily.conjugatePrimitive_baseChange f G _ _ (A.quantity q)

/-- Lawful actual models retain the same entire conjugated structure after coefficient change. -/
theorem NaturalModel.changeBasis_baseChange {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {m : T.signature.SortType → ℕ}
    (A : NaturalModel R T m) (G : PolynomialBasisFamily R m) (f : R →+* S) :
    (A.changeBasis G).baseChange f =
      (A.baseChange f).changeBasis (PolynomialBasisFamily.mapRing f G) :=
  Subtype.ext (A.val.changeBasis_baseChange G f)

variable {T₀ T₁ : Theory.{u}} {i : Interpretation T₀ T₁}
  {a : T₀.signature.SortType → ℕ} {b : T₁.signature.SortType → ℕ}
  {K : Signature.{u}} {ρ : K.SortType → ℕ}

namespace MovingBasisGroup

/-- Both fixed-sort bases transport along every ring homomorphism as a group homomorphism. -/
def mapRing (D : MovingFixedData R i a b K ρ) (f : R →+* S) :
    MovingBasisGroup D →* MovingBasisGroup (D.baseChange f) where
  toFun g := ⟨⟨PolynomialBasisFamily.mapRing f g.val.1,
    PolynomialBasisFamily.mapRing f g.val.2⟩, by
      constructor
      · intro s
        change Matrix.GeneralLinearGroup.map f (g.val.1 (D.sourceNames.val.onSort s)) = 1
        rw [source_fixed D g s, map_one]
      · intro s
        change Matrix.GeneralLinearGroup.map f (g.val.2 (D.targetNames.val.onSort s)) = 1
        rw [target_fixed D g s, map_one]⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
  map_mul' g h := Subtype.ext (Prod.ext (map_mul _ _ _) (map_mul _ _ _))

/-- The source component of transported bases is the original entrywise transport. -/
@[simp] theorem mapRing_source (D : MovingFixedData R i a b K ρ) (f : R →+* S)
    (g : MovingBasisGroup D) :
    (mapRing D f g).val.1 = PolynomialBasisFamily.mapRing f g.val.1 := rfl

/-- The independently transported target component retains its original basis. -/
@[simp] theorem mapRing_target (D : MovingFixedData R i a b K ρ) (f : R →+* S)
    (g : MovingBasisGroup D) :
    (mapRing D f g).val.2 = PolynomialBasisFamily.mapRing f g.val.2 := rfl

end MovingBasisGroup

/-- The arbitrary state family and both independent bases commute with coefficient transport. -/
theorem NaturalLinearStateFamily.changeBasis_baseChange
    (H : NaturalLinearStateFamily R i.onSort a b)
    (G : PolynomialBasisFamily R a) (F : PolynomialBasisFamily R b) (f : R →+* S) :
    (H.changeBasis G F).semanticBaseChange f =
      (H.semanticBaseChange f).changeBasis
        (PolynomialBasisFamily.mapRing f G) (PolynomialBasisFamily.mapRing f F) := by
  apply NaturalLinearStateFamily.ext
  intro U inst alg s x
  letI : Algebra R U := Algebra.compHom U f
  change F⁻¹.natural.app U (i.onSort s) (H.app U s (G.natural.app U s x)) =
    (PolynomialBasisFamily.mapRing f F)⁻¹.natural.app U (i.onSort s)
      (H.app U s ((PolynomialBasisFamily.mapRing f G).natural.app U s x))
  rw [← map_inv (PolynomialBasisFamily.mapRing f) F, PolynomialBasisFamily.mapRing_natural_app,
    PolynomialBasisFamily.mapRing_natural_app]

variable {sig₀ sig₁ : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {j : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {a' : sig₀.SortType → ℕ} {b' : sig₁.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData R j a' b' K ρ}

/-- Proposition 7.9(2,4): the right basis action commutes with arbitrary coefficient changes
on the entire independent semantic point, including its original state arrow. -/
theorem MovingSemanticPoint.changeBasis_baseChange
    (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (g : MovingBasisGroup D) (f : R →+* S) :
    (p.changeBasis g).baseChange f =
      (p.baseChange f).changeBasis (MovingBasisGroup.mapRing D f g) := by
  apply MovingSemanticPoint.ext
  · exact p.source.val.changeBasis_baseChange g.val.1 f
  · exact p.target.val.changeBasis_baseChange g.val.2 f
  · exact congrArg NaturalLinearStateFamily.matrices
      (p.change.val.val.changeBasis_baseChange g.val.1 g.val.2 f)

end SHIGURE.PolynomialRealizations
