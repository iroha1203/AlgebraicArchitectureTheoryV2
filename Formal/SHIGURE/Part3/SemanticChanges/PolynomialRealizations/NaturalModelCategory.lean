import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearStateComposition

/-! # The actual category of independent natural polynomial models

Setting 7.1 and Proposition 7.9(4) use all natural linear maps preserving the
original primitives. Objects retain their entire rank family and independent
all-algebra model. The Hom type is the existing primitive-change subtype at the
identity interpretation; it includes rectangular and noninvertible maps.

## Implementation notes

An explicit sigma retains ranks instead of identifying models by their
coefficient presentations. Identity and composition use the existing natural
linear families. Their preservation is obtained from actual Part I model
arrows on every algebra. Evaluation is a functor to native models; no fullness
of evaluation at an individual coefficient algebra is asserted.
-/

universe u
noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges ConstrainedChanges.PolynomialNaturalMaps

/-- Independent natural models, with their original finite-free rank at every sort. -/
abbrev NaturalModels (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :=
  Σ rank : T.signature.SortType → ℕ, NaturalModel R T rank

namespace NaturalModels

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Every independent natural linear primitive-preserving change is a morphism. -/
abbrev Hom (A B : NaturalModels R T) :=
  NaturalLinearPrimitiveChange (Interpretation.identity T) A.2 B.2

/-- Construct the existing primitive-change subtype from native model arrows
whose complete carrier readout is the independently supplied natural linear family. -/
def homOfNative {A B : NaturalModels R T}
    (H : NaturalLinearStateFamily R id A.1 B.1)
    (maps : ∀ (K : Type u) [CommRing K] [Algebra R K], A.2.evaluate K ⟶ B.2.evaluate K)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
      (x : Fin (A.1 s) → K), (maps K).hom.onSort s x = H.app K s x) : Hom A B :=
  ⟨H, fun K _ _ => by
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨maps K ≫ eqToHom (congrArg (fun F : Model T ⥤ Model T =>
      F.obj (B.2.evaluate K)) (Interpretation.pullback_identity T).symm), ?_⟩
    intro s x
    simpa only [Model.comp_apply, Model.eqToHom_apply] using values K s x⟩

/-- The constructor retains the whole independently supplied linear family. -/
@[simp] theorem homOfNative_val {A B : NaturalModels R T}
    (H : NaturalLinearStateFamily R id A.1 B.1)
    (maps : ∀ (K : Type u) [CommRing K] [Algebra R K], A.2.evaluate K ⟶ B.2.evaluate K)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
      (x : Fin (A.1 s) → K), (maps K).hom.onSort s x = H.app K s x) :
    (homOfNative H maps values).val = H := rfl

/-- The native point map is the entire original model arrow used to construct the Hom. -/
theorem homOfNative_realModelHom {A B : NaturalModels R T}
    (H : NaturalLinearStateFamily R id A.1 B.1)
    (maps : ∀ (K : Type u) [CommRing K] [Algebra R K], A.2.evaluate K ⟶ B.2.evaluate K)
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
      (x : Fin (A.1 s) → K), (maps K).hom.onSort s x = H.app K s x)
    (K : Type u) [CommRing K] [Algebra R K] :
    (homOfNative H maps values).realModelHom K = maps K := by
  apply Model.hom_ext
  intro s x
  rw [NaturalLinearPrimitiveChange.realModelHom_apply]
  exact (values K s x).symm

/-- Identity is the existing independent identity family and the native identity model arrow. -/
def identity (A : NaturalModels R T) : Hom A A :=
  homOfNative (identityLinearStateFamily R A.1) (fun K _ _ => 𝟙 (A.2.evaluate K))
    (fun _ _ _ _ _ => rfl)

/-- Compose every natural linear primitive-preserving map in the native order. -/
def compose {A B C : NaturalModels R T} (f : Hom A B) (g : Hom B C) : Hom A C :=
  homOfNative (g.val.comp f.val) (fun K _ _ => f.realModelHom K ≫ g.realModelHom K)
    (fun K _ _ s x => by
      rw [Model.comp_apply, NaturalLinearPrimitiveChange.realModelHom_apply,
        NaturalLinearPrimitiveChange.realModelHom_apply]
      rfl)

/-- The category laws are the laws of the original all-algebra linear families. -/
instance : Category (NaturalModels R T) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp f := Subtype.ext (NaturalLinearStateFamily.comp_identity f.val)
  comp_id f := Subtype.ext (NaturalLinearStateFamily.identity_comp f.val)
  assoc f g h := Subtype.ext (NaturalLinearStateFamily.comp_assoc h.val g.val f.val).symm

/-- Equality of arrows is determined by every original natural linear component. -/
@[ext] theorem hom_ext {A B : NaturalModels R T} {f g : A ⟶ B}
    (values : ∀ (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
      (x : Fin (A.1 s) → K), f.val.app K s x = g.val.app K s x) : f = g := by
  apply Subtype.ext
  exact NaturalLinearStateFamily.ext values

/-- The categorical identity retains the literal identity on each original carrier. -/
@[simp] theorem id_apply (A : NaturalModels R T)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) : (𝟙 A : A ⟶ A).val.app K s x = x := rfl

/-- Categorical composition reads the two original linear functions in order. -/
@[simp] theorem comp_apply {A B C : NaturalModels R T} (f : A ⟶ B) (g : B ⟶ C)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (f ≫ g).val.app K s x = g.val.app K s (f.val.app K s x) := rfl

/-- Equality transport of model objects uses exactly the induced original-rank carrier cast. -/
theorem eqToHom_apply {A B : NaturalModels R T} (same : A = B)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (eqToHom same).val.app K s x = cast (congrArg (fun X : NaturalModels R T => Fin (X.1 s) → K) same) x := by
  cases same
  rfl

/-- On every coefficient algebra, recover the original entire Part I model and its actual model arrows. -/
def evaluate (K : Type u) [CommRing K] [Algebra R K] : NaturalModels R T ⥤ Model T where
  obj A := A.2.evaluate K
  map f := f.realModelHom K
  map_id A := by
    apply Model.hom_ext
    intro s x
    rw [NaturalLinearPrimitiveChange.realModelHom_apply]
    rfl
  map_comp f g := by
    apply Model.hom_ext
    intro s x
    rw [Model.comp_apply, NaturalLinearPrimitiveChange.realModelHom_apply,
      NaturalLinearPrimitiveChange.realModelHom_apply, NaturalLinearPrimitiveChange.realModelHom_apply]
    rfl

/-- The point functor retains the independently supplied model, including every original Law. -/
@[simp] theorem evaluate_obj (K : Type u) [CommRing K] [Algebra R K] (A : NaturalModels R T) :
    (evaluate K).obj A = A.2.evaluate K := rfl

/-- Every mapped arrow reads the original independent natural-linear state family. -/
@[simp] theorem evaluate_map_apply (K : Type u) [CommRing K] [Algebra R K]
    {A B : NaturalModels R T} (f : A ⟶ B) (s : T.signature.SortType) (x : Fin (A.1 s) → K) :
    ((evaluate K).map f).hom.onSort s x = f.val.app K s x :=
  f.realModelHom_apply K s x

/-- Joint evaluation detects equality; an individual point functor is not assumed full or faithful. -/
theorem jointly_faithful {A B : NaturalModels R T} {f g : A ⟶ B}
    (same : ∀ (K : Type u) [CommRing K] [Algebra R K], (evaluate K).map f = (evaluate K).map g) :
    f = g := by
  apply hom_ext
  intro K inst alg s x
  simpa only [evaluate_map_apply] using congrArg (fun k => k.hom.onSort s x) (same K)

end NaturalModels

end SHIGURE.PolynomialRealizations
