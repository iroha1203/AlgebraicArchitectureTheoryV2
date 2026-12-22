import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSpectrumTests
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialInputNaturality

/-! # Typed inputs on arbitrary finite projective carriers

## Implementation notes

The inputs of a primitive are indexed by the actual variable positions,
including repeated sorts. Apply the scalar-extension equivalence at each
position before forming a point of the input module. Naturality on tests,
on the relative map to the spectrum of functions, and in all module maps
is then checked positionwise. The empty input is included.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] {ι : Type u} {X Y : Scheme.{u}}

/-- All the original variables are given values in the corresponding scalar extensions. -/
abbrev Arguments (M : ι → ModuleCat.{u} R) (Γ : List ι) (S : Type u) [CommRing S] [Algebra R S] :=
  Assignment (fun s => S ⊗[R] M s) Γ

/-- Extend scalars on all components of an input. -/
def pushArguments (M : ι → ModuleCat.{u} R) (Γ : List ι) (f : S →ₐ[R] T)
    (x : Arguments M Γ S) : Arguments M Γ T :=
  x.map fun s => push (M s) f

/-- An independent equivalence on each carrier identifies the complete input sets. -/
def slotsEquiv {P Q : ι → Type u} (e : ∀ s, P s ≃ Q s) (Γ : List ι) :
    Assignment P Γ ≃ Assignment Q Γ where
  toFun x := x.map fun s => e s
  invFun y := y.map fun s => (e s).symm
  left_inv x := Assignment.ext fun {s} i => (e s).symm_apply_apply (x i)
  right_inv y := Assignment.ext fun {s} i => (e s).apply_symm_apply (y i)

/-- The input sheaf from Part 3 for the family of associated modules. -/
abbrev inputModule (M : ι → ModuleCat.{u} R) (Γ : List ι) :=
  polynomialInputModule (fun s => sheaf (M s)) Γ

variable (M : ι → ModuleCat.{u} R) [∀ s, Module.Finite R (M s)] [∀ s, Module.Projective R (M s)]
  (Γ : List ι)

/-- Convert arbitrary tensors at all variable positions to one actual input point. -/
def pointInputs (g : X ⟶ Spec (.of R)) :
    Arguments M Γ (testAlgebra g) ≃ ModulePoint (inputModule M Γ) g :=
  (slotsEquiv (fun s => pointEquiv g (M s)) Γ).trans
    (polynomialInputPointEquiv (fun s => sheaf (M s)) Γ g).symm

/-- Over the spectrum of an algebra, use the original scalars of that test. -/
def spectrumInputs (S : Type u) [CommRing S] [Algebra R S] :
    Arguments M Γ S ≃ ModulePoint (inputModule M Γ) (affine R S) :=
  (slotsEquiv (fun s => spectrumPoints (M s) S) Γ).trans
    (polynomialInputPointEquiv (fun s => sheaf (M s)) Γ (affine R S)).symm

/-- An affine input uses the canonical map from the test algebra to its functions. -/
theorem spectrumInputs_apply (x : Arguments M Γ S) :
    spectrumInputs M Γ S x =
      pointInputs M Γ (affine R S) (pushArguments M Γ (spectrumMap R S) x) := rfl

/-- Encoding an arbitrary assignment commutes with every relative triangle. -/
theorem encode_over {Z : Scheme.{u}} (E : ι → Z.Modules) {g : X ⟶ Z} {q : Y ⟶ Z}
    (t : Over.mk q ⟶ Over.mk g) (a : Assignment (fun s => ModulePoint (E s) g) Γ) :
    modulePointPullbackOver t (polynomialInputModule E Γ)
        ((polynomialInputPointEquiv E Γ g).symm a) =
      (polynomialInputPointEquiv E Γ q).symm (a.map fun s => modulePointPullbackOver t (E s)) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change Y ⟶ X at f
  change f ≫ g = q at hf
  subst q
  have action (D : Z.Modules) :
      modulePointPullbackOver (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) D =
        modulePointPullback g f D :=
    funext (modulePointPullbackOver_homMk g f D)
  simp only [action]
  exact polynomialInputPointEquiv_symm_pullback E Γ g f a

/-- Changing an arbitrary scheme test extends scalars on every input variable. -/
theorem pointInputs_pullback (g : X ⟶ Spec (.of R)) (f : Y ⟶ X)
    (x : Arguments M Γ (testAlgebra g)) :
    modulePointPullback g f (inputModule M Γ) (pointInputs M Γ g x) =
      pointInputs M Γ (f ≫ g) (pushArguments M Γ
        (testMap (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)) x) := by
  simp only [pointInputs, Equiv.trans_apply, polynomialInputPointEquiv_symm_pullback]
  apply congrArg
  apply Assignment.ext
  intro s i
  exact pointEquiv_pullback g f (x i)

/-- The original input over a spectrum is natural in the test algebra. -/
theorem spectrumInputs_natural (f : S →ₐ[R] T) (x : Arguments M Γ S) :
    modulePointPullbackOver (affineMap f) (inputModule M Γ) (spectrumInputs M Γ S x) =
      spectrumInputs M Γ T (pushArguments M Γ f x) := by
  simp only [spectrumInputs, Equiv.trans_apply, encode_over]
  apply congrArg
  apply Assignment.ext
  intro s i
  exact spectrumPoints_natural f (x i)

/-- The spectrum of global functions supplies every original input point. -/
theorem spectrumInputs_global (g : X ⟶ Spec (.of R)) (x : Arguments M Γ (testAlgebra g)) :
    modulePointPullbackOver (globalPoint g) (inputModule M Γ)
        (spectrumInputs M Γ (testAlgebra g) x) =
      pointInputs M Γ g x := by
  simp only [spectrumInputs, pointInputs, Equiv.trans_apply, encode_over]
  apply congrArg
  apply Assignment.ext
  intro s i
  exact spectrumPoints_global g (x i)

/-- Every family of module maps acts on the inputs by its componentwise scalar extension. -/
theorem pointInputs_map {N : ι → ModuleCat.{u} R}
    [∀ s, Module.Finite R (N s)] [∀ s, Module.Projective R (N s)]
    (k : ∀ s, M s ⟶ N s) (g : X ⟶ Spec (.of R)) (x : Arguments M Γ (testAlgebra g)) :
    pointInputs M Γ g x ≫ (Scheme.Modules.pullback g).map
        (polynomialInputModuleMap (fun s => (tilde.functor (.of R)).map (k s)) Γ) =
      pointInputs N Γ g (x.map fun s => (k s).hom.baseChange (testAlgebra g)) := by
  apply (polynomialInputPointEquiv (fun s => sheaf (N s)) Γ g).injective
  rw [polynomialInputPointEquiv_map]
  simp only [pointInputs, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply Assignment.ext
  intro s i
  exact pointEquiv_map g (k s) (x i)

/-- On the original spectrum, a module comparison acts by the original algebra extension. -/
theorem spectrumPoints_map {P Q : ModuleCat.{u} R} [Module.Finite R P] [Module.Projective R P]
    [Module.Finite R Q] [Module.Projective R Q] (k : P ⟶ Q) (x : S ⊗[R] P) :
    spectrumPoints P S x ≫ (Scheme.Modules.pullback (affine R S)).map
        ((tilde.functor (.of R)).map k) =
      spectrumPoints Q S (k.hom.baseChange S x) := by
  rw [spectrumPoints_apply, spectrumPoints_apply, pointEquiv_map, push_map]

/-- The componentwise rule also holds directly over the given algebra. -/
theorem spectrumInputs_map {N : ι → ModuleCat.{u} R}
    [∀ s, Module.Finite R (N s)] [∀ s, Module.Projective R (N s)]
    (k : ∀ s, M s ⟶ N s) (x : Arguments M Γ S) :
    spectrumInputs M Γ S x ≫ (Scheme.Modules.pullback (affine R S)).map
        (polynomialInputModuleMap (fun s => (tilde.functor (.of R)).map (k s)) Γ) =
      spectrumInputs N Γ S (x.map fun s => (k s).hom.baseChange S) := by
  rw [spectrumInputs_apply, spectrumInputs_apply, pointInputs_map]
  apply congrArg
  apply Assignment.ext
  intro s i
  exact (push_map (spectrumMap R S) (k s) (x i)).symm

end

end SHIGURE.Reconstruction.ProjectiveTests
