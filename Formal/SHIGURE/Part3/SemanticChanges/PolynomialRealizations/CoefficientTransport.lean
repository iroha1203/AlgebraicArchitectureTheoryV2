import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalModels

/-! # Coefficient transport for natural polynomial structures

Coefficient change acts on every primitive polynomial by `MvPolynomial.map`.
Independently, a natural semantic family is restricted along a ring homomorphism:
an algebra over the target ring is regarded as an algebra over the source ring.
Generic coefficient extraction identifies these two constructions.

## Implementation notes

`Algebra.compHom` specifies the restricted algebra explicitly. The restricted
algebra homomorphism is built from its original `commutes` equation, so neither
flatness nor a chosen polynomial presentation is needed by semantic transport.
The Laws are inherited by applying the original natural model to this restricted
algebra. All trial algebras have the universe of the signature and coefficients.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
  {sig : Signature.{u}} {rank : sig.SortType → ℕ}

/-- Restrict an independent semantic family along a coefficient homomorphism.
This auxiliary construction uses the original functions on restricted algebras.
-/
def restrictNaturalMap {ι κ : Type u} (f : R →+* R') (F : NaturalMap R ι κ) :
    NaturalMap R' ι κ where
  app S _ _ := by
    letI : Algebra R S := Algebra.compHom S f
    exact F.app S
  naturality {S T} _ _ _ _ g x i := by
    letI : Algebra R S := Algebra.compHom S f
    letI : Algebra R T := Algebra.compHom T f
    let gR : S →ₐ[R] T :=
      { g.toRingHom with
        commutes' := fun r => by
          change g (algebraMap R' S (f r)) = algebraMap R' T (f r)
          exact g.commutes (f r) }
    exact F.naturality gR x i

/-- Polynomial evaluation commutes with independently defined scalar restriction.
This API lemma compares `Algebra.compHom` with `MvPolynomial.map`.
-/
theorem restrictNaturalMap_evaluate {ι κ : Type u} (f : R →+* R')
    (p : κ → MvPolynomial ι R) :
    restrictNaturalMap f (evaluate p) = evaluate (fun i => MvPolynomial.map f (p i)) := by
  apply NaturalMap.ext
  intro S inst alg
  funext x i
  change eval₂ ((algebraMap R' S).comp f) x (p i) =
    eval₂ (algebraMap R' S) x (MvPolynomial.map f (p i))
  exact (eval₂_map f x (algebraMap R' S) (p i)).symm

/-- Generic extraction transports the coefficients of the independent family.
The comparison follows from the generic-input theorem, rather than defining the
restricted family using its coefficient presentation.
-/
theorem extract_restrictNaturalMap {ι κ : Type u} (f : R →+* R')
    (F : NaturalMap R ι κ) :
    extract (restrictNaturalMap f F) = fun i => MvPolynomial.map f (extract F i) := by
  conv_lhs => rw [← evaluate_extract F, restrictNaturalMap_evaluate, extract_evaluate]

/-- Apply a coefficient homomorphism to every primitive polynomial. -/
def CoefficientStructure.map (A : CoefficientStructure R sig rank) (f : R →+* R') :
    CoefficientStructure R' sig rank where
  total op j := MvPolynomial.map f (A.total op j)
  quantity q j := MvPolynomial.map f (A.quantity q j)

/-- Total-operation coefficients are transported by mathlib's polynomial map. -/
@[simp] theorem CoefficientStructure.map_total (A : CoefficientStructure R sig rank)
    (f : R →+* R') (op : sig.Total) (j : Fin (rank (sig.totalArity op).output)) :
    (A.map f).total op j = MvPolynomial.map f (A.total op j) := rfl

/-- Quantity coefficients use the same coefficient homomorphism. -/
@[simp] theorem CoefficientStructure.map_quantity (A : CoefficientStructure R sig rank)
    (f : R →+* R') (q : sig.Quantity) (j : Fin (rank (sig.quantityArity q).output)) :
    (A.map f).quantity q j = MvPolynomial.map f (A.quantity q j) := rfl

/-- Identity coefficient transport fixes the complete primitive presentation. -/
@[simp] theorem CoefficientStructure.map_id (A : CoefficientStructure R sig rank) :
    A.map (RingHom.id R) = A := by
  apply CoefficientStructure.ext
  · funext op j
    exact MvPolynomial.map_id _
  · funext q j
    exact MvPolynomial.map_id _

/-- Composed coefficient transport agrees on all primitive presentations. -/
theorem CoefficientStructure.map_comp (A : CoefficientStructure R sig rank)
    (f : R →+* R') (g : R' →+* R'') : (A.map f).map g = A.map (g.comp f) := by
  apply CoefficientStructure.ext
  · funext op j
    exact MvPolynomial.map_map f g _
  · funext q j
    exact MvPolynomial.map_map f g _

/-- Base change of semantic primitives, defined on the original natural families. -/
def NaturalStructure.baseChange (A : NaturalStructure R sig rank) (f : R →+* R') :
    NaturalStructure R' sig rank where
  total op := restrictNaturalMap f (A.total op)
  quantity q := restrictNaturalMap f (A.quantity q)

/-- Total semantic primitives are restricted along the coefficient map. -/
@[simp] theorem NaturalStructure.baseChange_total (A : NaturalStructure R sig rank)
    (f : R →+* R') (op : sig.Total) :
    (A.baseChange f).total op = restrictNaturalMap f (A.total op) := rfl

/-- Quantity semantic primitives are restricted along the coefficient map. -/
@[simp] theorem NaturalStructure.baseChange_quantity (A : NaturalStructure R sig rank)
    (f : R →+* R') (q : sig.Quantity) :
    (A.baseChange f).quantity q = restrictNaturalMap f (A.quantity q) := rfl

/-- Evaluation intertwines coefficient transport and independent semantic base change. -/
theorem CoefficientStructure.toNatural_map (A : CoefficientStructure R sig rank)
    (f : R →+* R') : (A.map f).toNatural = A.toNatural.baseChange f := by
  apply NaturalStructure.ext
  · funext op
    change evaluate
      (fun i : ULift.{u} (Fin (rank (sig.totalArity op).output)) =>
        MvPolynomial.map f (A.total op i.down)) =
      restrictNaturalMap f (evaluate
        (fun i : ULift.{u} (Fin (rank (sig.totalArity op).output)) => A.total op i.down))
    exact (restrictNaturalMap_evaluate f
      (fun i : ULift.{u} (Fin (rank (sig.totalArity op).output)) => A.total op i.down)).symm
  · funext q
    change evaluate
      (fun i : ULift.{u} (Fin (rank (sig.quantityArity q).output)) =>
        MvPolynomial.map f (A.quantity q i.down)) =
      restrictNaturalMap f (evaluate
        (fun i : ULift.{u} (Fin (rank (sig.quantityArity q).output)) => A.quantity q i.down))
    exact (restrictNaturalMap_evaluate f
      (fun i : ULift.{u} (Fin (rank (sig.quantityArity q).output)) => A.quantity q i.down)).symm

/-- Extraction intertwines independent base change with polynomial coefficient maps. -/
theorem NaturalStructure.coefficients_baseChange (A : NaturalStructure R sig rank)
    (f : R →+* R') : (A.baseChange f).coefficients = A.coefficients.map f := by
  apply CoefficientStructure.ext
  · funext op j
    exact congrFun (extract_restrictNaturalMap f (A.total op)) ⟨j⟩
  · funext q j
    exact congrFun (extract_restrictNaturalMap f (A.quantity q)) ⟨j⟩

/-- Generic extraction detects equality of the independent semantic structures. -/
theorem NaturalStructure.coefficients_injective :
    Function.Injective (NaturalStructure.coefficients (R := R) (sig := sig) (rank := rank)) := by
  intro A B h
  calc
    A = A.coefficients.toNatural := A.toNatural_coefficients.symm
    _ = B.coefficients.toNatural := congrArg CoefficientStructure.toNatural h
    _ = B := B.toNatural_coefficients

/-- Identity base change fixes the original semantic structure. -/
@[simp] theorem NaturalStructure.baseChange_id (A : NaturalStructure R sig rank) :
    A.baseChange (RingHom.id R) = A := by
  apply NaturalStructure.coefficients_injective
  rw [NaturalStructure.coefficients_baseChange, CoefficientStructure.map_id]

/-- Base change respects composition without assumptions on the coefficient maps. -/
theorem NaturalStructure.baseChange_comp (A : NaturalStructure R sig rank)
    (f : R →+* R') (g : R' →+* R'') :
    (A.baseChange f).baseChange g = A.baseChange (g.comp f) := by
  apply NaturalStructure.coefficients_injective
  rw [NaturalStructure.coefficients_baseChange, NaturalStructure.coefficients_baseChange,
    NaturalStructure.coefficients_baseChange, CoefficientStructure.map_comp]

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The actual Part I total operation reads the original family on the restricted algebra. -/
theorem NaturalStructure.toStructure_baseChange_total (A : NaturalStructure R sig rank)
    (f : R →+* R') (S : Type u) [CommRing S] [Algebra R' S] (op : sig.Total)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.totalArity op).inputs) :
    letI : Algebra R S := Algebra.compHom S f
    ((A.baseChange f).toStructure S).total op xs = (A.toStructure S).total op xs := rfl

/-- The actual Part I quantity reads the original family on the restricted algebra. -/
theorem NaturalStructure.toStructure_baseChange_quantity (A : NaturalStructure R sig rank)
    (f : R →+* R') (S : Type u) [CommRing S] [Algebra R' S] (q : sig.Quantity)
    (xs : Assignment (fun s => Fin (rank s) → S) (sig.quantityArity q).inputs) :
    letI : Algebra R S := Algebra.compHom S f
    ((A.baseChange f).toStructure S).quantity q xs = (A.toStructure S).quantity q xs := rfl

/-- The complete actual structure is evaluation on the restricted coefficient algebra. -/
theorem NaturalStructure.toStructure_baseChange (A : NaturalStructure R sig rank)
    (f : R →+* R') (S : Type u) [CommRing S] [Algebra R' S] :
    letI : Algebra R S := Algebra.compHom S f
    (A.baseChange f).toStructure S = A.toStructure S := rfl

namespace NaturalModel

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {modelRank : T.signature.SortType → ℕ}

/-- Every original Law is preserved by independently restricting the coefficient algebras. -/
def baseChange (A : NaturalModel R T modelRank) (f : R →+* R') :
    NaturalModel R' T modelRank :=
  ⟨A.val.baseChange f, fun S _ _ => by
    letI : Algebra R S := Algebra.compHom S f
    exact A.property S⟩

/-- The model transport uses exactly the independently base-changed natural structure. -/
@[simp] theorem baseChange_val (A : NaturalModel R T modelRank) (f : R →+* R') :
    (A.baseChange f).val = A.val.baseChange f := rfl

/-- Identity transport fixes a natural model together with all its Laws. -/
@[simp] theorem baseChange_id (A : NaturalModel R T modelRank) :
    A.baseChange (RingHom.id R) = A := by
  apply Subtype.ext
  exact A.val.baseChange_id

/-- Composed scalar restriction preserves the same actual natural model. -/
theorem baseChange_comp (A : NaturalModel R T modelRank)
    (f : R →+* R') (g : R' →+* R'') :
    (A.baseChange f).baseChange g = A.baseChange (g.comp f) := by
  apply Subtype.ext
  exact A.val.baseChange_comp f g

end NaturalModel

end SHIGURE.PolynomialRealizations
