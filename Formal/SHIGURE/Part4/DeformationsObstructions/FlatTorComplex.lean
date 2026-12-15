import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorProduct

/-!
# Flat extension of the tensor complex (Theorem 12.9)

The chain isomorphism is defined degreewise by distributing scalar
extension. Its map on homology uses the exactness of scalar extension.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory HomologicalComplex
universe u

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] {X : ModuleCat.{u} R} (P : ProjectiveResolution X) (M : ModuleCat.{u} R)

/-- Comparison using the extended resolution, before changing resolutions. -/
def complexIso :
    ((extend R S).mapHomologicalComplex _).obj (model P M) ≅
      model (resolved S P) ((extend R S).obj M) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => distribute S (P.complex.X i) M)
    (fun i j _ => (distribute_first S (P.complex.d i j) M).symm)

/-- The component of the comparison is the canonical tensor identification. -/
theorem complexIso_hom (n : ℕ) :
    (complexIso S P M).hom.f n = (distribute S (P.complex.X n) M).hom := rfl

/-- Flatness identifies homology after extension with extended homology. -/
def homologyIso (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (extend R S).obj (K.homology n) ≅
      (((extend R S).mapHomologicalComplex _).obj K).homology n := by
  letI := finiteLimits (R := R) S
  exact ((K.sc n).mapHomologyIso (extend R S)).symm

/-- The base change isomorphism of (12.4) computed on a chosen resolution. -/
def torChange (n : ℕ) :
    (extend R S).obj (tor X M n) ≅ tor ((extend R S).obj X) ((extend R S).obj M) n :=
  (extend R S).mapIso (torIso P M n) ≪≫ homologyIso S (model P M) n ≪≫
    (homologyFunctor _ _ n).mapIso (complexIso S P M) ≪≫
    (torIso (resolved S P) ((extend R S).obj M) n).symm

end SHIGURE.DerivedTensor.FlatChange
