import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveComplex

/-!
# Two distinct lifts of the same point in Lemma C.1

Implementation notes. The differential basis detects the difference of
the two chain maps even though their actions on homology coincide.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory Algebra Algebra.Extension
universe u
variable (k : Type u) [CommRing k]

/-- The presentation k[X] → k sending X to zero. -/
def point : Generators k k PUnit.{u+1} :=
  Generators.ofSurjective (fun _ => 0) fun a => ⟨MvPolynomial.C a, by simp⟩

/-- A lift of the identity on the point sending X to zero. -/
def collapse : (point k).Hom (point k) :=
  ⟨fun _ => 0, fun i => by rw [map_zero]; rfl⟩

/-- For a nonzero ring, the zero substitution acts differently from the
identity on the actual two-term complex of the same presentation. -/
theorem collapse_ne [Nontrivial k] :
    map (collapse k).toExtensionHom ≠ 𝟙 (complex (point k).toExtension) := by
  intro he
  let i : PUnit.{u+1} := PUnit.unit
  let b := (point k).cotangentSpaceBasis
  have h := congrArg (fun f => b.repr (f.f 0 (b i)) i) he
  change b.repr (CotangentSpace.map (collapse k).toExtensionHom (b i)) i = b.repr (b i) i at h
  rw [Generators.repr_CotangentSpaceMap] at h
  change MvPolynomial.aeval (point k).val (MvPolynomial.pderiv i 0) = _ at h
  simp at h

/-- Despite the distinction, these two lifts induce homotopic maps. -/
def collapseHomotopy :
    Homotopy (map (collapse k).toExtensionHom) (𝟙 (complex (point k).toExtension)) := by
  rw [← map_id]
  exact homotopy _ _

/-- The two maps nevertheless agree on every homology object. -/
theorem collapse_homology (n : ℕ) :
    HomologicalComplex.homologyMap (map (collapse k).toExtensionHom) n =
      𝟙 ((complex (point k).toExtension).homology n) := by
  rw [(collapseHomotopy k).homologyMap_eq, HomologicalComplex.homologyMap_id]

end SHIGURE.Conormal
