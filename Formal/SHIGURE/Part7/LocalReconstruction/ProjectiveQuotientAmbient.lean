import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientTests

/-! # Retaining the ambient substitution together with its restriction

## Implementation notes

When the original data include an ambient operation we record the finite
graph on all tensors independently of the solution graph. The comparison
is with actual homomorphisms of symmetric algebras preserving the named
ideals. A linear comparison is an extra condition on the ambient graph,
and arbitrary coefficient change extends both homomorphisms in the square.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {P Q : Presentation R}

/-- An ambient algebra substitution preserves solutions precisely when
it pulls every stated target equation into the source ideal. -/
def Admissible (P Q : Presentation R) (k : Sym R Q.ambient →ₐ[R] Sym R P.ambient) : Prop :=
  Q.ideal ≤ P.ideal.comap k

/-- Every independently observed factorization implies ideal preservation. -/
theorem Graph.Factors.admissible {G : Graph P Q}
    {F : ProjectiveTests.Graph P.ambient Q.ambient} (h : G.Factors F) :
    Admissible P Q (ambientPull P Q F) := by
  intro q hq
  have e := DFunLike.congr_fun ((G.factors_iff F).mp h) q
  rw [AlgHom.comp_apply, AlgHom.comp_apply, show Q.classOf q = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero] at e
  change ambientPull P Q F q ∈ P.ideal
  exact Ideal.Quotient.eq_zero_iff_mem.mp e.symm

/-- Retain the operation and the separately tested solution graph. -/
structure Ambient (P Q : Presentation R) where
  /-- An operation on the entire original scalar extension. -/
  operation : ProjectiveTests.Graph P.ambient Q.ambient
  /-- Its restriction to the two equation subfunctors. -/
  restricted : Graph P Q
  /-- The restriction is checked on actual values. -/
  factor : restricted.Factors operation

namespace Ambient

/-- A fixed ambient operation determines its restriction on all solutions. -/
@[ext] theorem ext {F H : Ambient P Q} (h : F.operation = H.operation) : F = H := by
  obtain ⟨f, g, hf⟩ := F
  obtain ⟨h', k, hk⟩ := H
  change f = h' at h
  subst h'
  cases hf.unique hk
  rfl

/-- Retained ambient and restricted operations are exactly ideal-preserving
symmetric algebra homomorphisms. The operation itself is never quotiented. -/
def equiv (P Q : Presentation R) :
    Ambient P Q ≃ {k : Sym R Q.ambient →ₐ[R] Sym R P.ambient // Admissible P Q k} where
  toFun F := ⟨ambientPull P Q F.operation, F.factor.admissible⟩
  invFun k := {
    operation := readAmbient P Q k.val
    restricted := Graph.read (Ideal.quotientMapₐ P.ideal k.val k.property)
    factor := by
      rw [Graph.factors_iff, Graph.pull_read,
        show ambientPull P Q (readAmbient P Q k.val) = k.val from
          (ambientEquiv P Q).apply_symm_apply _]
      rfl }
  left_inv F := ext ((ambientEquiv P Q).symm_apply_apply F.operation)
  right_inv k := Subtype.ext ((ambientEquiv P Q).apply_symm_apply k.val)

/-- The entire admissible linear-comparison class, allowing arbitrary kernels. -/
def Linear (P Q : Presentation R) :=
  {k : P.ambient ⟶ Q.ambient //
    Admissible P Q (symmetricMap (Module.Dual R Q.ambient) k.hom.dualMap)}

/-- The linearity test on a retained ambient operation uses all algebras. -/
def LinearTests (P Q : Presentation R) :=
  {F : Ambient P Q // ∃ L : ProjectiveTests.LinearGraph P.ambient Q.ambient,
    F.operation = L.graph}

/-- Actual ambient linear maps with the ideal condition recover precisely
the linearly admissible graph comparisons. -/
def linearEquiv (P Q : Presentation R) : Linear P Q ≃ LinearTests P Q := by
  let j : Linear P Q → LinearTests P Q := fun k =>
    ⟨(equiv P Q).symm ⟨_, k.property⟩, ProjectiveTests.LinearGraph.read k.val, by
      apply (ambientEquiv P Q).injective
      change ambientPull P Q (readAmbient P Q _) = ambientPull P Q _
      rw [ambientPull_linear]
      exact (ambientEquiv P Q).apply_symm_apply _⟩
  have act (k : Linear P Q) :
      (j k).val.operation = (ProjectiveTests.LinearGraph.read k.val).graph := by
    apply (ambientEquiv P Q).injective
    change ambientPull P Q (readAmbient P Q _) = ambientPull P Q _
    rw [ambientPull_linear]
    exact (ambientEquiv P Q).apply_symm_apply _
  refine Equiv.ofBijective j ⟨?_, ?_⟩
  · intro k l h
    apply Subtype.ext
    apply (ProjectiveTests.LinearGraph.equiv P.ambient Q.ambient).injective
    exact ProjectiveTests.LinearGraph.ext ((act k).symm.trans (h ▸ act l))
  · rintro ⟨F, L, e⟩
    let k := L.assemble
    have hef : (ProjectiveTests.LinearGraph.read k).graph = F.operation :=
      (congrArg ProjectiveTests.LinearGraph.graph L.read_assemble).trans e.symm
    have h := F.factor.admissible
    rw [← hef, ambientPull_linear] at h
    exact ⟨⟨k, h⟩, Subtype.ext (ext ((act _).trans hef))⟩

end Ambient

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Scalar extension acts directly on the original symmetric substitutions. -/
def extendAmbient (k : Sym R Q.ambient →ₐ[R] Sym R P.ambient) :
    Sym S (Q.change S).ambient →ₐ[S] Sym S (P.change S).ambient :=
  (P.symEquiv S).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id S S) k).comp (Q.symEquiv S).symm.toAlgHom)

/-- Every original ambient function has its prescribed transported image. -/
theorem extendAmbient_apply (k : Sym R Q.ambient →ₐ[R] Sym R P.ambient)
    (q : Sym R Q.ambient) :
    extendAmbient (P := P) (Q := Q) S k (Q.extendSym S q) = P.extendSym S (k q) := by
  change P.symEquiv S (Algebra.TensorProduct.map (AlgHom.id S S) k
    ((Q.symEquiv S).symm (Q.symEquiv S (1 ⊗ₜ[R] q)))) = _
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rfl

/-- The actual image ideal ensures preservation after any scalar extension. -/
theorem Admissible.change {k : Sym R Q.ambient →ₐ[R] Sym R P.ambient}
    (h : Admissible P Q k) :
    Admissible (P.change S) (Q.change S) (extendAmbient (P := P) (Q := Q) S k) := by
  unfold Admissible
  change Q.ideal.map (Q.extendSym S).toRingHom ≤ _
  rw [Ideal.map_le_iff_le_comap]
  intro q hq
  change extendAmbient (P := P) (Q := Q) S k (Q.extendSym S q) ∈ (P.change S).ideal
  rw [extendAmbient_apply]
  exact Ideal.mem_map_of_mem _ (show k q ∈ P.ideal from h hq)

/-- Change both independently retained maps, without choosing any representatives. -/
def Ambient.change (F : Ambient P Q) : Ambient (P.change S) (Q.change S) :=
  (Ambient.equiv _ _).symm ⟨_, Admissible.change S F.factor.admissible⟩

/-- Specialization of the retained operation is the full extended substitution. -/
theorem Ambient.change_operation (F : Ambient P Q) :
    ambientPull (P.change S) (Q.change S) (F.change S).operation =
      extendAmbient (P := P) (Q := Q) S (ambientPull P Q F.operation) :=
  (ambientEquiv _ _).apply_symm_apply _

/-- Restricting to solutions after changing the ambient operation computes
exactly the original table restricted to the new tests. -/
theorem Ambient.change_restricted (F : Ambient P Q) :
    (F.change S).restricted = F.restricted.change S := by
  apply (Graph.equiv _ _).symm.injective
  change (F.change S).restricted.pull = (F.restricted.change S).pull
  apply Q.mapCoord_ext
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (F.change S).restricted.pull (Q.mapCoord S (Q.classOf q)) =
    (F.restricted.change S).pull (Q.mapCoord S (Q.classOf q))
  have e := DFunLike.congr_fun (((F.change S).restricted.factors_iff _).mp (F.change S).factor)
    (Q.extendSym S q)
  have h := DFunLike.congr_fun ((F.restricted.factors_iff _).mp F.factor) q
  change (F.change S).restricted.pull ((Q.change S).classOf (Q.extendSym S q)) =
    (P.change S).classOf (ambientPull (P.change S) (Q.change S)
      (F.change S).operation (Q.extendSym S q)) at e
  rw [change_operation, extendAmbient_apply] at e
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  rw [Graph.pull_change_mapCoord, h, Q.mapCoord_classOf, P.mapCoord_classOf]
  exact e

end

end SHIGURE.Reconstruction.ProjectiveEquation
