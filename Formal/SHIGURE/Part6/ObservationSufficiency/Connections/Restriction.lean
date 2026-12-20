import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Evaluation

/-! # Descent along arrows of the base of Construction 20.5

## Implementation notes

If both inputs belong to a single family, its primitive naturality equation
is the evaluation square. Transport on solutions agrees with restriction,
including over a change of coefficients. Descent therefore applies to the
actual action of the pseudofunctor, without requiring a separately specified
comparison of the two transports.
-/

universe b h v u w m k

noncomputable section

namespace SHIGURE.SolutionFamily.Evaluation

open CategoryTheory

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (A : Evaluation.{b,h,v,u,w,m,k} R) {a b : U} (τ : a ⟶ b)

/-- The primitive restriction induced by an arrow of inputs. -/
def along : Restriction A A a b where
  records := (R.changes.map τ.toLoc).toFunctor
  models := (R.models.map τ.toLoc).toFunctor
  endpoint := R.endpoint.naturality τ
  mark := (R.mark τ).symm
  values := A.values.map τ
  allowed _ hx := A.allowed.map τ hx
  read := A.natural τ

/-- The two-stage restriction is the conditional-fiber map from Chapter 8. -/
theorem along_solutions : (A.along τ).solutions = A.chapterEightMap τ := rfl

/-- The natural comparison to Construction 20.5 retains all record arrows. -/
def alongComparison :
    (A.family.map τ.toLoc).toFunctor ≅ (A.along τ).solutions :=
  A.chapterEightTransport τ

/-- An input isomorphism automatically gives locality on the value side. -/
theorem along_localValues [IsIso τ] : (A.along τ).LocalValues := by
  apply (A.along τ).localValues_iff.mpr
  let e := (A.values.mapIso (asIso τ)).toEquiv
  refine ⟨e.bijective, ?_⟩
  intro x
  change x ∈ A.allowed.obj a ↔ A.values.map τ x ∈ A.allowed.obj b
  rw [← A.image_allowed τ]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, h⟩
    have hyx : y = x := e.injective h
    exact hyx ▸ hy

/-- If this arrow is a descent comparison on records, models and values,
the actual solution transport is an equivalence. -/
theorem transport_effective [(R.changes.map τ.toLoc).toFunctor.IsEquivalence]
    [(R.models.map τ.toLoc).toFunctor.Full] [(R.models.map τ.toLoc).toFunctor.Faithful]
    (k : (A.along τ).LocalValues) : (A.family.map τ.toLoc).toFunctor.IsEquivalence := by
  letI : (A.along τ).records.IsEquivalence :=
    inferInstanceAs (R.changes.map τ.toLoc).toFunctor.IsEquivalence
  letI : (A.along τ).models.Full := inferInstanceAs (R.models.map τ.toLoc).toFunctor.Full
  letI : (A.along τ).models.Faithful :=
    inferInstanceAs (R.models.map τ.toLoc).toFunctor.Faithful
  exact (Functor.isEquivalence_iff_of_iso (A.alongComparison τ)).mpr ((A.along τ).effective k)

end SHIGURE.SolutionFamily.Evaluation
