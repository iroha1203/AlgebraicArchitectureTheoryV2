import Formal.SHIGURE.Part2.AffineFoundations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidates

/-! # Relative scheme points of the ledger in Example 8.7

## Implementation notes

The point equivalence composes the relative Γ–Spec adjunction with the affine
sections isomorphism and the existing classification by the six generators.
The two relations therefore need only their original quotient-ring proof.
On the semantic side, changing coefficients restricts each of the three
natural linear operations to the new test algebras. The coordinate equation
for this restriction is computed by the matrix readout in Lemma 8.4.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.SemanticChanges

namespace LedgerData

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

/-- Change the coefficients of the three original natural operations. -/
def changeBase (A : LedgerData S) (g : S →+* T) : LedgerData T where
  projection := A.projection.changeBase g
  inclusion := A.inclusion.changeBase g
  compaction := A.compaction.changeBase g

private theorem linear_changeBase_run {m n : ℕ} [Algebra T U]
    (F : NaturalLinearMap S m n) (g : S →+* T) (x : Fin m → U) :
    letI : Algebra S U := ((algebraMap T U).comp g).toAlgebra
    (F.changeBase g).run x = F.run x := by
  letI : Algebra S U := ((algebraMap T U).comp g).toAlgebra
  rw [NaturalLinearMap.run_eq_mulVec, NaturalLinearMap.run_eq_mulVec,
    NaturalLinearMap.matrix_changeBase]
  rfl

/-- The changed maps act as the original projection, inclusion and compaction
on every test algebra, with scalars restricted through the coefficient map. -/
theorem changeBase_run [Algebra T U] (A : LedgerData S) (g : S →+* T)
    (x : Fin 2 → U) (y z : Fin 1 → U) :
    letI : Algebra S U := ((algebraMap T U).comp g).toAlgebra
    (A.changeBase g).projection.run x = A.projection.run x ∧
      (A.changeBase g).inclusion.run y = A.inclusion.run y ∧
      (A.changeBase g).compaction.run z = A.compaction.run z :=
  ⟨linear_changeBase_run A.projection g x, linear_changeBase_run A.inclusion g y,
    linear_changeBase_run A.compaction g z⟩

/-- The six actual matrix entries are carried by the coefficient map. -/
theorem coefficients_changeBase (A : LedgerData S) (g : S →+* T) (i : Fin 6) :
    (A.changeBase g).coefficients i = g (A.coefficients i) := by
  fin_cases i <;> simp [coefficients, changeBase, NaturalLinearMap.matrix_changeBase,
    Matrix.map_apply]

/-- Preservation survives restriction to the new coefficient algebras. -/
theorem Preserves.changeBase {A : LedgerData S} (h : A.Preserves) (g : S →+* T) :
    (A.changeBase g).Preserves := by
  intro U _ _ x y z
  letI : Algebra S U := ((algebraMap T U).comp g).toAlgebra
  obtain ⟨hp, hi, hc⟩ := A.changeBase_run g x y z
  have happly := A.changeBase_run g (x + A.inclusion.run y) y z
  have hcompact := A.changeBase_run g (x + A.compaction.run z) y z
  change ((A.changeBase g).projection.run (x + (A.changeBase g).inclusion.run y) =
      (A.changeBase g).projection.run x + y) ∧
    ((A.changeBase g).projection.run (x + (A.changeBase g).compaction.run z) =
      (A.changeBase g).projection.run x)
  rw [hi, hc, happly.1, hcompact.1, hp]
  exact h U x y z

end LedgerData

/-- Transport a lawful ledger by restricting each natural linear operation. -/
def LedgerSemantic.changeBase {S T : Type u} [CommRing S] [CommRing T]
    (A : LedgerSemantic S) (g : S →+* T) : LedgerSemantic T :=
  ⟨A.val.changeBase g, A.property.changeBase g⟩

variable (R : Type u) [CommRing R]

/-- The actual ledger spectrum with its structural map to the coefficient scheme. -/
def ledgerSchemeOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (LedgerRing R))) :
    ledgerScheme R ⟶ Spec (CommRingCat.of R))

/-- The relative spectrum has exactly the underlying scheme defined in Example 8.7. -/
@[simp] theorem ledgerSchemeOver_left : (ledgerSchemeOver R).left = ledgerScheme R := rfl

private theorem specGlobalHom_affine_identity (S : CommRingCat.{u}) :
    specGlobalHom (𝟙 (Spec S)) = (Scheme.ΓSpecIso S).inv := by
  change ((ΓSpec.adjunction.homEquiv (Spec S) (op S)).symm (𝟙 (Spec S))).unop = _
  rw [Adjunction.homEquiv_counit, (Scheme.Γ.rightOp).map_id (Spec S), Category.id_comp,
    ΓSpec.adjunction_counit_app]
  rfl

private def ledgerAffineSections (S : Type u) [CommRing S] [Algebra R S] :
    letI := globalSectionsAlgebra (specOver (k := R) S)
    Γ((specOver (k := R) S).left, ⊤) ≃ₐ[R] S := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  refine { (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv with
    commutes' := fun r => ?_ }
  change (Scheme.ΓSpecIso (CommRingCat.of S)).hom
    ((specGlobalHom (Spec.map (CommRingCat.ofHom (algebraMap R S)))).hom r) = algebraMap R S r
  rw [← Category.id_comp (Spec.map (CommRingCat.ofHom (algebraMap R S))),
    specGlobalHom_postcomp, specGlobalHom_affine_identity]
  exact (Scheme.ΓSpecIso (CommRingCat.of S)).inv_hom_id_apply (algebraMap R S r)

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

private def ledgerAffinePointHom :
    (specOver (k := R) S ⟶ ledgerSchemeOver R) ≃ (LedgerRing R →ₐ[R] S) := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  let a := ledgerAffineSections R S
  exact (specOverPointEquiv (specOver (k := R) S) (LedgerRing R)).trans {
    toFun := fun f => a.toAlgHom.comp f
    invFun := fun f => a.symm.toAlgHom.comp f
    left_inv := by intro f; ext z; exact a.symm_apply_apply (f z)
    right_inv := by intro f; ext z; exact a.apply_symm_apply (f z) }

private theorem ledgerAffinePointHom_specOverMap (f : LedgerRing R →ₐ[R] S) :
    ledgerAffinePointHom R (specOverMap f) = f := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  have e := specOverPointEquiv_postcomp (specOver (k := R) S)
    (𝟙 (specOver (k := R) S)) f
  rw [Category.id_comp] at e
  ext z
  change ledgerAffineSections R S (specOverPointEquiv (specOver (k := R) S) (LedgerRing R)
    (specOverMap f) z) = f z
  rw [e, AlgHom.comp_apply, specOverPointEquiv_apply]
  change (Scheme.ΓSpecIso (CommRingCat.of S)).hom
    ((specGlobalHom (𝟙 (Spec (CommRingCat.of S)))).hom (f z)) = f z
  rw [specGlobalHom_affine_identity]
  exact (Scheme.ΓSpecIso (CommRingCat.of S)).inv_hom_id_apply (f z)

private theorem ledgerAffinePointHom_natural (g : S →ₐ[R] T)
    (p : specOver (k := R) S ⟶ ledgerSchemeOver R) :
    ledgerAffinePointHom R (specOverMap g ≫ p) = g.comp (ledgerAffinePointHom R p) := by
  letI := globalSectionsAlgebra (specOver (k := R) S)
  letI := globalSectionsAlgebra (specOver (k := R) T)
  ext z
  change ledgerAffineSections R T
    (specOverPointEquiv (specOver (k := R) T) (LedgerRing R) (specOverMap g ≫ p) z) = _
  rw [specOverPointEquiv_precomp, AlgHom.comp_apply, globalSectionsMap_apply]
  let v := specOverPointEquiv (specOver (k := R) S) (LedgerRing R) p z
  change (Scheme.ΓSpecIso (CommRingCat.of T)).hom ((Spec.map (CommRingCat.ofHom g.toRingHom)).appTop v) =
    g ((Scheme.ΓSpecIso (CommRingCat.of S)).hom v)
  exact congrArg (fun H : Γ(Spec (CommRingCat.of S), ⊤) ⟶ CommRingCat.of T => H v)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g.toRingHom))

/-- The `S`-points of the actual relative ledger scheme classify all lawful
natural ledgers over every commutative test algebra `S`. -/
def ledgerSchemePoints : (specOver (k := R) S ⟶ ledgerSchemeOver R) ≃ LedgerSemantic S :=
  (ledgerAffinePointHom R).trans (ledgerRing_points R (S := S)).choose

/-- The coordinates of a geometric point read the actual global functions
corresponding to the six generators of the quotient ring. -/
theorem ledgerSchemePoints_coefficients
    (p : specOver (k := R) S ⟶ ledgerSchemeOver R) (i : Fin 6) :
    (ledgerSchemePoints R p).val.coefficients i =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom
        ((specGlobalHom p.left).hom (ledgerGenerator R i)) :=
  (ledgerRing_points R (S := S)).choose_spec (ledgerAffinePointHom R p) i

/-- The relative point induced by an algebra map reads that map on each generator. -/
theorem ledgerSchemePoints_specOverMap (f : LedgerRing R →ₐ[R] S) (i : Fin 6) :
    (ledgerSchemePoints R (specOverMap f)).val.coefficients i = f (ledgerGenerator R i) := by
  change ((ledgerRing_points R (S := S)).choose (ledgerAffinePointHom R (specOverMap f))).val.coefficients i = _
  rw [ledgerAffinePointHom_specOverMap]
  exact (ledgerRing_points R (S := S)).choose_spec f i

/-- Pulling a scheme point back along a test algebra map restricts its three
natural linear operations along that same map. -/
theorem ledgerSchemePoints_natural (g : S →ₐ[R] T)
    (p : specOver (k := R) S ⟶ ledgerSchemeOver R) :
    ledgerSchemePoints R (specOverMap g ≫ p) = (ledgerSchemePoints R p).changeBase g.toRingHom := by
  apply Subtype.ext
  let A := (ledgerSchemePoints R (specOverMap g ≫ p)).val
  let B := ((ledgerSchemePoints R p).changeBase g.toRingHom).val
  change A = B
  have h : A.coefficients = B.coefficients := by
    funext i
    change ((ledgerRing_points R (S := T)).choose
      (ledgerAffinePointHom R (specOverMap g ≫ p))).val.coefficients i =
      ((ledgerSchemePoints R p).val.changeBase g.toRingHom).coefficients i
    rw [(ledgerRing_points R (S := T)).choose_spec, ledgerAffinePointHom_natural,
      LedgerData.coefficients_changeBase]
    change g (ledgerAffinePointHom R p (ledgerGenerator R i)) =
      g (((ledgerRing_points R (S := S)).choose (ledgerAffinePointHom R p)).val.coefficients i)
    rw [(ledgerRing_points R (S := S)).choose_spec]
  calc
    A = ledgerDataOfCoefficients T A.coefficients := (ledger_coefficients_complete T A).symm
    _ = ledgerDataOfCoefficients T B.coefficients := congrArg (ledgerDataOfCoefficients T) h
    _ = B := ledger_coefficients_complete T B

end SHIGURE.ConstrainedChanges.PolynomialCandidates
