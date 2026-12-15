import Formal.SHIGURE.Part4.HomologicalFoundations.SquareCorrection
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareDescent

/-!
# The specified class in the cokernel of (12.1)

Implementation notes. Use the map of conormal modules for an ambient
lift. It lands in the actual kernel via the square-zero identification.
Independence and change of presentation hold even for classes valued
in the conormal module of an arbitrary extension.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra Algebra.Extension Conormal
universe u
variable {k R A ι κ : Type u} [CommRing k] [CommRing A] [CommRing R]
  [Algebra k R] [Algebra k A] [Algebra A R] [IsScalarTower k A R]
  {E : Extension.{u} k R} {P Q : Extension.{u} k A}

omit [IsScalarTower k A R] in
/-- The conormal map evaluated on a relation is the primitive residual. -/
theorem residual_mk (h : E.ker ^ 2 = ⊥) (f : P.Hom E) (x : P.ker) :
    includeCoeff h (Cotangent.map f (Cotangent.mk x)) = f.toAlgHom x.val := by
  rw [Cotangent.map_mk, includeCoeff_mk]

omit [IsScalarTower k A R] in
/-- Lemma C.1 transports the residual itself along a compatible lift. -/
theorem residual_comp (e : P.Hom Q) (f : Q.Hom E) :
    Cotangent.map (f.comp e) = (Cotangent.map f).comp (Cotangent.map e) :=
  by rw [Cotangent.map_comp]; rfl

/-- Two choices of ambient lift define the same class in (12.1). -/
theorem class_eq (f g : P.Hom E) :
    obstruction P E.Cotangent (Cotangent.map f) =
      obstruction P E.Cotangent (Cotangent.map g) := by
  rw [← sub_eq_zero, ← map_sub, obstruction_zero_iff, Cotangent.map_sub_map]
  exact ⟨f.sub g, rfl⟩

variable (S : Generators k A ι)

/-- The specified obstruction in the explicit cokernel of (12.1). -/
def specified (E : Extension.{u} k R) : Obstruction S.toExtension E.Cotangent :=
  obstruction S.toExtension E.Cotangent (Cotangent.map (ambient S E))

/-- Compute the specified class using any ambient lift. -/
theorem specified_eq (f : S.toExtension.Hom E) :
    specified S E = obstruction S.toExtension E.Cotangent (Cotangent.map f) :=
  class_eq (ambient S E) f

/-- Comparison in Lemma C.1 carries the specified class to the specified class. -/
theorem specified_natural (U : Generators k A κ) (E : Extension.{u} k R) :
    presentationPullEquiv E.Cotangent S U (specified U E) = specified S E := by
  let e := (Generators.defaultHom S U).toExtensionHom
  rw [specified_eq U (ambient U E), presentationPullEquiv_obstruction _ S U e,
    ← residual_comp, ← specified_eq]

/-- Theorem 12.2. Vanishing is equivalent to an actual algebra lift. -/
theorem specified_zero_iff (h : E.ker ^ 2 = ⊥) :
    specified S E = 0 ↔ Nonempty (Lift A E) := by
  constructor
  · intro hz
    let f := ambient S E
    rw [specified_eq S f, obstruction_zero_iff] at hz
    obtain ⟨t, ht⟩ := hz
    let g := correct h S f (fun i => (-t) (S.cotangentSpaceBasis i))
    refine ⟨descend h g ?_⟩
    have he : g.sub f = -t := correct_sub h S f (-t)
    have hd := Cotangent.map_sub_map g f
    rw [he, LinearMap.neg_comp, ht] at hd
    exact sub_left_injective (hd.trans (zero_sub _).symm)
  · rintro ⟨g⟩
    rw [specified_eq S (induced _ g), induced_zero, map_zero]

end SHIGURE.SquareZero
