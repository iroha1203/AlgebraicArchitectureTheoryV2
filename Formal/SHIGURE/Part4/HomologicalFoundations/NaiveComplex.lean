import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy

/-!
# The two-term conormal complex of (C.1)

Implementation notes. We use the order A ⊗ Ω of mathlib for base change.
Homological degrees 1 and 0 correspond to cohomological degrees -1 and 0.
The construction works for any extension. Polynomial presentations will
supply free differentials and lifts between any two presentations.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits Algebra Algebra.Extension

universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  (P : Extension.{u} k A)

/-- The two terms of (C.1), with a zero module above degree one. -/
def term : ℕ → ModuleCat.{u} A
  | 0 => ModuleCat.of A P.CotangentSpace
  | 1 => ModuleCat.of A P.Cotangent
  | _+2 => ModuleCat.of A PUnit.{u+1}

/-- The conormal differential in (C.1). -/
def differential : ∀ n, term P (n+1) ⟶ term P n
  | 0 => ModuleCat.ofHom P.cotangentComplex
  | _+1 => 0

/-- In (C.1) the higher of any two consecutive differentials is zero. -/
private theorem square (n : ℕ) : differential P (n+1) ≫ differential P n = 0 := by
  rw [differential, zero_comp]

/-- Formula (C.1) as a chain complex of A-modules. -/
def complex : ChainComplex (ModuleCat.{u} A) ℕ :=
  ChainComplex.of (term P) (differential P) (square P)

/-- The differential on a relation is the base change of its differential. -/
theorem complex_d : (complex P).d 1 0 = ModuleCat.ofHom P.cotangentComplex :=
  ChainComplex.of_d _ _ _ 0

/-- The differential on a representative of the conormal quotient in (C.1). -/
theorem complex_d_mk (x : P.ker) :
    (complex P).d 1 0 (Cotangent.mk x) =
      TensorProduct.tmul P.Ring (1 : A) (KaehlerDifferential.D k P.Ring x.val) := by
  rw [complex_d]
  exact P.cotangentComplex_mk x

variable {P} {Q T : Extension.{u} k A}

/-- A lift over A acts by the conormal and differential maps of Lemma C.1. -/
def component (f : P.Hom Q) : ∀ n, term P n ⟶ term Q n
  | 0 => ModuleCat.ofHom (CotangentSpace.map f)
  | 1 => ModuleCat.ofHom (Cotangent.map f)
  | _+2 => 0

/-- The induced morphism of (C.1) for a chosen lift. -/
def map (f : P.Hom Q) : complex P ⟶ complex Q :=
  ChainComplex.ofHom _ _ _ _ _ _ (component f) (by
    intro n
    cases n with
    | zero => exact ModuleCat.hom_ext (CotangentSpace.map_comp_cotangentComplex f).symm
    | succ n => rw [differential, differential, zero_comp, comp_zero])

/-- Formula on differentials in the comparison of Lemma C.1. -/
theorem map_f_zero (f : P.Hom Q) : (map f).f 0 = ModuleCat.ofHom (CotangentSpace.map f) := rfl

/-- Formula on relations in the comparison of Lemma C.1. -/
theorem map_f_one (f : P.Hom Q) : (map f).f 1 = ModuleCat.ofHom (Cotangent.map f) := rfl

/-- Maps from a two-term complex agree if they agree in both degrees. -/
theorem ext {K : ChainComplex (ModuleCat.{u} A) ℕ} {f g : complex P ⟶ K}
    (h₀ : f.f 0 = g.f 0) (h₁ : f.f 1 = g.f 1) : f = g := by
  ext n : 1
  obtain _ | _ | n := n
  · exact h₀
  · exact h₁
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hs : Subsingleton ((complex P).X (n+2)) := inferInstanceAs (Subsingleton PUnit)
      rw [hs.elim x 0, map_zero, map_zero])

/-- On identical presentations, the identity induces the identity of (C.1). -/
theorem map_id (P : Extension.{u} k A) : map (.id P) = 𝟙 (complex P) := by
  apply ext
  · rw [map_f_zero, CotangentSpace.map_id]; rfl
  · rw [map_f_one, Cotangent.map_id]; rfl

/-- Compatibility of the chain maps of (C.1) with composition. -/
theorem map_comp (f : P.Hom Q) (g : Q.Hom T) : map (g.comp f) = map f ≫ map g := by
  apply ext
  · rw [map_f_zero, CotangentSpace.map_comp]; rfl
  · rw [map_f_one, Cotangent.map_comp]; rfl

/-- On a generator dp, the homotopy uses the class of f(p) − g(p) modulo
the square of the target kernel. -/
theorem difference_formula (f g : P.Hom Q) (p : P.Ring) :
    f.sub g (TensorProduct.tmul P.Ring (1 : A) (KaehlerDifferential.D k P.Ring p)) =
      Cotangent.mk (f.subToKer g p) :=
  f.sub_one_tmul g p

/-- The difference of lifts gives a derivation, hence a homotopy in Lemma C.1. -/
def homotopy (f g : P.Hom Q) : Homotopy (map f) (map g) := by
  refine Homotopy.equivSubZero.symm ?_
  refine Homotopy.mkInductive _ (ModuleCat.ofHom (f.sub g)) ?_ 0 ?_ ?_
  · rw [complex_d]
    exact ModuleCat.hom_ext (CotangentSpace.map_sub_map f g)
  · rw [complex_d, zero_comp, add_zero]
    exact ModuleCat.hom_ext (Cotangent.map_sub_map f g)
  · intro n _
    refine ⟨0, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hs : Subsingleton ((complex P).X (n+2)) := inferInstanceAs (Subsingleton PUnit)
    rw [hs.elim x 0, map_zero, map_zero]

/-- The two composites are homotopic to the corresponding identity maps. -/
def equiv (f : P.Hom Q) (g : Q.Hom P) : HomotopyEquiv (complex P) (complex Q) where
  hom := map f
  inv := map g
  homotopyHomInvId := by rw [← map_comp, ← map_id]; exact homotopy _ _
  homotopyInvHomId := by rw [← map_comp, ← map_id]; exact homotopy _ _

/-- Any two polynomial presentations of A yield homotopy equivalent complexes. -/
def presentationEquiv {ι κ : Type u} (S : Generators k A ι) (T : Generators k A κ) :
    HomotopyEquiv (complex S.toExtension) (complex T.toExtension) :=
  equiv (Generators.defaultHom S T).toExtensionHom (Generators.defaultHom T S).toExtensionHom

end SHIGURE.Conormal
