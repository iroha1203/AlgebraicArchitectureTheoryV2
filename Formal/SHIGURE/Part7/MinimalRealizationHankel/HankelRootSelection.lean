import Formal.SHIGURE.Part5.Numbering.NumberRadical
import Formal.SHIGURE.Part5.Numbering.NumberSpectrum
import Formal.SHIGURE.Part5.Spectral.TestDescent

/-!
# Descending a root diagnostic and selecting one root

The note after Corollary 20.17 distinguishes the spectral observation
of Chapter 16 from a global selection. Proposition D.9 detects a selection
as a fixed point. Example D.10 has a global sheaf of observations with
two-element root sets and a monodromy element exchanging the two roots.

## Implementation notes

The sheaf in the example is the actual direct image for the square-root
cover of the punctured line. Its stalk computation and pullback comparison
are the same ones used in the spectral construction. The two roots carry
no prescribed global numbering.
-/

namespace SHIGURE.Diagnostic.RootQuery

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Numbering SHIGURE.SmallEtale

noncomputable section

universe u

attribute [local instance] hasSheafifyModule

/-- A spectral readout may use the support of a vertex, an edge or a
face of the same finite complex. -/
def cellSupport {K : Cells.{u}} {S : Type u} (U : Support K S) :
    K.V ⊕ K.E ⊕ K.F → Set S :=
  Sum.elim U.v (Sum.elim U.e U.f)

section Radical

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ]
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (b : LaurentPolynomial k →+* Ω)

local notation "q₂" => FiniteRoot.projection (radical (parameter k))
local notation "base" => Spec (CommRingCat.of (LaurentPolynomial k))

/-- The endomorphism sending the first vector to the second and the
second to the Laurent parameter times the first. -/
def squareRootOperator : Matrix (Fin 2) (Fin 2) (LaurentPolynomial k) :=
  Matrix.of fun i j => if i = j then 0 else if i = 0 then parameter k else 1

/-- The polynomial in Example D.10 comes from an actual spectral factor. -/
theorem squareRoot_charpoly : (squareRootOperator k).charpoly = radical (parameter k) := by
  simp [Matrix.charpoly, Matrix.det_fin_two, squareRootOperator, radical, sq]

omit [IsAlgClosed Ω] in
/-- The distinct roots at any field-valued point are precisely the
eigenvalues of the specialized operator. -/
theorem squareRoot_spectrum :
    FiniteRoot.values (radical (parameter k)) b =
      {μ | Module.End.HasEigenvalue ((squareRootOperator k).map b).toLin' μ} := by
  ext μ
  rw [FiniteRoot.mem_values, Set.mem_setOf_eq,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_map, squareRoot_charpoly, Polynomial.IsRoot.def]

/-- The square-root family supplies a global diagnostic on the punctured
line, compatible with every change of base. On the same line the split
quadratic has two global selections while this diagnostic has none. -/
theorem radical_global :
    (∀ {B Z : Scheme.{u}} {g : B ⟶ base} {q : Z ⟶ B}
      {j : Z ⟶ Spec (CommRingCat.of (AdjoinRoot (radical (parameter k))))}
      (sq : IsPullback j q q₂ g), IsIso (SmallEtale.compare sq Λ)) ∧
    (∃ s t : Section (FiniteRoot.projection (separated (parameter k))), s ≠ t) ∧
    IsEmpty (Section q₂) := by
  refine ⟨?_, section_test k⟩
  intro B Z g q j sq
  exact isIso_root_compare (IsPullback.id_horiz q₂) sq (radical_monic (parameter k)) Λ

/-- At a geometric point, the stalk of this one sheaf reads functions on
the two roots, and one group element exchanges the two points of the same
fiber. The inversion of two is required only on the geometric base. -/
theorem radical_fiber (h2 : (2 : k) ≠ 0) :
    let x := Spec.map (CommRingCat.ofHom b)
    letI := (radical_finite_surjective (parameter k)).1
    letI := etale_radical_parameter k h2
    (∃ w : Ω, w ^ 2 = b (parameter k) ∧ w ≠ -w ∧
      {μ | Module.End.HasEigenvalue ((squareRootOperator k).map b).toLin' μ} = {w, -w} ∧
      Nonempty (stalk x (direct q₂ Λ).val ≃ₗ[Λ] (↥({w, -w} : Set Ω) → Λ))) ∧
    (∃ (e : Fin 2 ≃ Fiber x q₂) (γ : group q₂ 2 x e),
      ∀ y : Fiber x q₂, monodromy q₂ 2 x e γ y ≠ y) := by
  let x := Spec.map (CommRingCat.ofHom b)
  letI := (radical_finite_surjective (parameter k)).1
  letI := etale_radical_parameter k h2
  constructor
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b (parameter k)) zero_lt_two
    refine ⟨w, hw, radical_ne_neg b h2 hw,
      (squareRoot_spectrum k b).symm.trans (values_radical b hw), ?_⟩
    rw [← values_radical b hw]
    exact ⟨rootStalk (b := b) (IsPullback.id_horiz q₂) x (Category.comp_id x).symm
      (radical_monic (parameter k)) Λ⟩
  · obtain ⟨⟨e⟩, ⟨d⟩⟩ := nonempty_radical_order k x h2
    obtain ⟨γ, hγ⟩ := monodromy_radical k x h2 2 e d
    refine ⟨e, γ, ?_⟩
    intro y hy
    obtain ⟨j, rfl⟩ := d.surjective y
    have hj := d.injective ((hγ j).symm.trans hy)
    cases j <;> contradiction

/-- The geometric fiber of the square-root scheme is exactly the
eigenvalue set of this specialized matrix. -/
def radicalEigenvalues :
    Fiber (Spec.map (CommRingCat.ofHom b)) q₂ ≃
      {μ : Ω // Module.End.HasEigenvalue ((squareRootOperator k).map b).toLin' μ} := by
  have f : Fiber (Spec.map (CommRingCat.ofHom b)) q₂ ≃
      ↥(FiniteRoot.values (radical (parameter k)) b) :=
    (affinePoints (radical (parameter k)) b _ rfl).trans
      (Equiv.subtypeEquiv (Equiv.refl _) fun v => by
        rw [FiniteRoot.mem_values, Polynomial.eval_map]
        rfl)
  exact f.trans (Equiv.setCongr (squareRoot_spectrum k b))

/-- Proposition D.9 for the actual cover of Example D.10. Transport the
numbering action to the two eigenvalues. A global section would give
a fixed eigenvalue, whereas the demonstrated interchange moves both. -/
theorem radical_fixed (h2 : (2 : k) ≠ 0) :
    let x := Spec.map (CommRingCat.ofHom b)
    letI := (radical_finite_surjective (parameter k)).1
    letI := etale_radical_parameter k h2
    let E := radicalEigenvalues k b
    ∃ e : Fin 2 ≃ Fiber x q₂,
      (Nonempty (Section q₂) ↔ ∃ μ, ∀ γ : group q₂ 2 x e,
        E.permCongr (monodromy q₂ 2 x e γ) μ = μ) ∧
      (∃ γ : group q₂ 2 x e, ∀ μ, E.permCongr (monodromy q₂ 2 x e γ) μ ≠ μ) ∧
      IsEmpty (Section q₂) := by
  let x := Spec.map (CommRingCat.ofHom b)
  letI := (radical_finite_surjective (parameter k)).1
  letI := etale_radical_parameter k h2
  let E := radicalEigenvalues k b
  obtain ⟨e, γ, hγ⟩ := (radical_fiber k k b h2).2
  have transport (γ : group q₂ 2 x e) (y : Fiber x q₂) :
      E.permCongr (monodromy q₂ 2 x e γ) (E y) = E (monodromy q₂ 2 x e γ y) := by
    rw [Equiv.permCongr_apply, E.symm_apply_apply]
  have criterion : Nonempty (Section q₂) ↔ ∃ μ, ∀ γ : group q₂ 2 x e,
      E.permCongr (monodromy q₂ 2 x e γ) μ = μ := by
    rw [nonempty_section_iff q₂ 2 x e]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨E y, fun γ => (transport γ y).trans (congrArg E (hy γ))⟩
    · rintro ⟨μ, hμ⟩
      obtain ⟨y, rfl⟩ := E.surjective μ
      exact ⟨y, fun γ => E.injective ((transport γ y).symm.trans (hμ γ))⟩
  have moves (μ) : E.permCongr (monodromy q₂ 2 x e γ) μ ≠ μ := by
    obtain ⟨y, rfl⟩ := E.surjective μ
    intro h
    exact hγ y (E.injective ((transport γ y).symm.trans h))
  refine ⟨e, criterion, ⟨γ, moves⟩, ⟨fun s => ?_⟩⟩
  obtain ⟨μ, hμ⟩ := criterion.mp ⟨s⟩
  exact moves μ (hμ γ)

end Radical

section Descent

open SHIGURE.RealizationFamilies SHIGURE.RealizationFamilies.Quotient
open SHIGURE.StackGeometry CategoryTheory.Pseudofunctor Tests
open scoped Pseudofunctor.StrongTrans RootFamily

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ) [Finite sig.SortType]
  {L S : Type u} [Finite S] {r : L → S → sig.SortType}
  (t : ∀ l s, Spectral.Unary k sig (r l s) (r l s))
  (Λ : Type u) [Ring Λ] [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)
  (Y : Tests.Site (basedAction P rank)) (l : L) (c : K.V ⊕ K.E ⊕ K.F)
  {T Z R : Scheme.{u}} (g : T ⟶ Y.obj.base)
  {a : Z ⟶ RootFamily.scheme Y.obj.base.toSpecΓ
    (Tests.coefficients P rank t Y l (cellSupport U c))}
  {p : Z ⟶ T} (hp : IsPullback a p
    (Spectral.projection t (Tests.unpack (Tests.data P rank Y.obj)) l (cellSupport U c)) g)
  (q : R ⟶ T) [IsFinite q] (i : R ⟶ Z) [IsClosedImmersion i]
  (hi : i ≫ p = q) (hn : IsNilpotent i.ker)
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ T)
  [Etale q] [ConnectedSpace T] (n : ℕ) (e : Fin n ≃ Fiber x q)

/-- The note to Corollary 20.17. The spectral complex descends. A global
choice at a specified cell on the given finite étale part of the root scheme
is equivalent to a fixed eigenvalue of the same test realization. -/
theorem descended_and_selection :
    Nonempty (((Tests.evaluation (Tests.smooth_restrict (basedAction P rank)) Y Λ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (Tests.descended P rank t Λ U h) ≅
      Spectral.complex t (Tests.unpack (Tests.data P rank Y.obj)) Λ U h) ∧
    (Nonempty (Section q) ↔ ∃ μ : Spectral.eigenvalues t (Tests.unpack (Tests.data P rank Y.obj))
        (x ≫ g) l (cellSupport U c), ∀ γ : group q n x e,
        eigenMonodromy t (Tests.unpack (Tests.data P rank Y.obj)) l (cellSupport U c)
          g hp q i hi hn x n e γ μ = μ) :=
  ⟨⟨Tests.descendedIso P rank t Λ U h Y⟩,
    spectral_section_iff t (Tests.unpack (Tests.data P rank Y.obj)) l (cellSupport U c)
      g hp q i hi hn x n e⟩

end Descent

end

end SHIGURE.Diagnostic.RootQuery
