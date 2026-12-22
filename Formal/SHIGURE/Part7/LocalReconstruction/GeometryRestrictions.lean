import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCharts

/-! # Restriction on the points of a reconstructed chart (Example 22.2b)

## Implementation notes

The input consists of the actual raw coefficient rows. One can test
stability by evaluation at every solution, using the point with values in
the quotient ring for the converse. The unit and composition tests still
compare the raw polynomials themselves, on each variable separately.
Passing to sections and then to ring maps gives the same transitions
as evaluating the declared polynomial tuple.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Geometry

open MvPolynomial

namespace Chart

variable {R : Type v} [CommRing R] {I J : Type u} (p : J → MvPolynomial I R)
  {S : Type w} [CommRing S]

/-- Evaluation of a class uses the supplied coefficient map and the original tuple. -/
theorem evaluate_project (z : Point p S) (a : MvPolynomial I R) :
    evaluate p z (project p a) = eval₂Hom z.val.1 z.val.2 a := rfl

/-- All solution tests detect membership in the actual ideal, including
nilpotent information. The universal test uses the class of each variable. -/
theorem mem_iff_points (a : MvPolynomial I R) :
    a ∈ relations p ↔ ∀ (T : Type (max u v)) [CommRing T] (z : Point p T),
      eval₂Hom z.val.1 z.val.2 a = 0 := by
  constructor
  · intro h T _ z
    rw [← evaluate_project, show project p a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h,
      map_zero]
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have e := h (Ring p) (point p (RingHom.id _))
    rw [← evaluate_project] at e
    have id_test : evaluate p (point p (RingHom.id _)) = RingHom.id _ :=
      (pointEquiv p _).apply_symm_apply _
    rw [id_test] at e
    exact e

end Chart

namespace Raw

variable {L C : Type u} {E : C → C → Type u} {N : C → Names L}
  {R : Type v} [CommRing R] {S : Type w} [CommRing S]
  (p : Raw E N R) {s : Composition E}

/-- Substitution followed by evaluation is evaluation at the tuple of
declared images, with the coefficient map unchanged. -/
theorem eval_substitute {i j} (f : E i j) (k : R →+* S) (x : (N i).Coord → S) :
    (eval₂Hom k x).comp (p.substitute f) =
      eval₂Hom k (fun a => eval₂Hom k x (p.image f a)) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun a => ?_)
  · rw [RingHom.comp_apply, p.substitute_C, eval₂Hom_C, eval₂Hom_C]
  · rw [RingHom.comp_apply, p.substitute_X, eval₂Hom_X']

/-- An assignment of images preserves a given relation exactly when all
the resulting tuples satisfy that relation. -/
theorem stable_iff_points {i j} (f : E i j) (q : (N j).Relation) :
    p.substitute f (p.relation j q) ∈ Chart.relations (p.relation i) ↔
      ∀ (T : Type (max u v)) [CommRing T] (z : Chart.Point (p.relation i) T),
        eval₂Hom z.val.1 (fun a => eval₂Hom z.val.1 z.val.2 (p.image f a))
          (p.relation j q) = 0 := by
  rw [Chart.mem_iff_points]
  simp only [← p.eval_substitute, RingHom.comp_apply]

/-- Complete row tests. Stability uses points while identity and composition
are checked on the image of each variable in the full polynomial ring. -/
theorem valid_iff (s : Composition E) :
    p.Valid s ↔
      (∀ {i j} (f : E i j) (q : (N j).Relation) (T : Type (max u v)) [CommRing T]
        (z : Chart.Point (p.relation i) T),
        eval₂Hom z.val.1 (fun a => eval₂Hom z.val.1 z.val.2 (p.image f a))
          (p.relation j q) = 0) ∧
      (∀ i x, p.image (s.unit i) x = X x) ∧
      (∀ {i j k} (f : E i j) (g : E j k) x,
        p.image (s.mul f g) x = p.substitute f (p.image g x)) := by
  constructor
  · intro h
    refine ⟨fun f q => (p.stable_iff_points f q).mp (h.stable f q), ?_, ?_⟩
    · intro i x
      exact (p.substitute_X _ _).symm.trans (h.unit i (X x))
    · intro i j k f g x
      rw [← p.substitute_X, h.mul, p.substitute_X]
  · rintro ⟨stable, unit, mul⟩
    refine ⟨fun f q => (p.stable_iff_points f q).mpr (stable f q), ?_, ?_⟩
    · intro i
      have e : p.substitute (s.unit i) = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · exact p.substitute_C _
        · exact fun x => (p.substitute_X _ _).trans (unit i x)
      exact RingHom.congr_fun e
    · intro i j k f g
      have e : p.substitute (s.mul f g) = (p.substitute f).comp (p.substitute g) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          rw [RingHom.comp_apply, p.substitute_C, p.substitute_C, p.substitute_C]
        · intro x
          rw [RingHom.comp_apply, p.substitute_X, p.substitute_X, mul f g]
      exact RingHom.congr_fun e

variable (h : p.Valid s)

/-- Compute a solution on the next context by evaluating the specified
polynomial images. The test ring can be in an arbitrary universe. -/
def sendPoint {i j} (f : E i j) (z : Chart.Point (p.relation i) S) :
    Chart.Point (p.relation j) S :=
  ⟨(z.val.1, fun a => eval₂Hom z.val.1 z.val.2 (p.image f a)), by
    intro q
    change eval₂Hom z.val.1 _ (p.relation j q) = 0
    rw [← p.eval_substitute, RingHom.comp_apply, ← Chart.evaluate_project,
      (p.stable_iff f q).mp (h.stable f q), map_zero]⟩

/-- The explicit transition on points is dual to the actual restriction
of quotient classes, on every input and every coefficient map. -/
theorem evaluate_sendPoint {i j} (f : E i j) (z : Chart.Point (p.relation i) S) :
    Chart.evaluate _ (p.sendPoint h f z) =
      (Chart.evaluate _ z).comp (p.restrict h f) := by
  apply Chart.hom_ext
  intro a
  rw [RingHom.comp_apply, p.restrict_project, Chart.evaluate_project, Chart.evaluate_project]
  exact (RingHom.congr_fun (p.eval_substitute f z.val.1 z.val.2) a).symm

/-- The point action recovers the original tuple at the identity. -/
theorem sendPoint_unit (i : C) (z : Chart.Point (p.relation i) S) :
    p.sendPoint h (s.unit i) z = z := by
  apply (Chart.pointEquiv _ S).injective
  change Chart.evaluate _ _ = Chart.evaluate _ _
  rw [p.evaluate_sendPoint]
  exact RingHom.ext fun a => congrArg (Chart.evaluate _ z) (p.restrict_unit h i a)

/-- Evaluation of composed variable images is successive point evaluation. -/
theorem sendPoint_mul {i j k} (f : E i j) (g : E j k) (z : Chart.Point (p.relation i) S) :
    p.sendPoint h (s.mul f g) z = p.sendPoint h g (p.sendPoint h f z) := by
  apply (Chart.pointEquiv _ S).injective
  change Chart.evaluate _ _ = Chart.evaluate _ _
  rw [p.evaluate_sendPoint, p.evaluate_sendPoint, p.evaluate_sendPoint]
  exact RingHom.ext fun a => congrArg (Chart.evaluate _ z) (p.restrict_mul h f g a)

end Raw

end SHIGURE.Reconstruction.Geometry
