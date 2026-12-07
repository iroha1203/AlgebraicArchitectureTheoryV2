import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedNormalForms

/-! # Polynomial raw edges in evaluated diagram strictification

Theorem 8.12 uses the actual polynomial model category before taking a core:
ordinary edges are arbitrary natural linear primitive changes. The polynomial
coefficient/context rows supply the original interchange, with no flatness
condition. The finite Hpoly reader below retains CAN-0's entire independent
record and CAN-1's original shared comparison, including all relation and unit
data, while generating its actual ordinary path diagram from the original H.

Implementation notes: native model arrows and the D2 all-Hom classifier are
reused. No completed evaluation, diagram equivalence or interchange is an input.
The arbitrary-length path induction is proved on the original model/H
variables. Their typed relation equations then produce actual total-arrow
equality and descent to the genuine named-relation quotient.
-/

universe u j hj k hk evu c hc b hb
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section AbstractPointReflection
variable {R : Type u} [CommRing R]
  {C : Type c} [Category.{hc} C] {B : Type b} [Category.{hb} B]
  (projection : C ⥤ B)
  (tests : ∀ (S : Type u) [CommRing S] [Algebra R S], C ⥤ Type u)

/-- Reflect an identity before substituting the actual polynomial category.
The public application discharges detect with CAN-1's existing total-Hom classifier. -/
theorem reflectPointwiseIdentity
    (detect : ∀ {X Y : C} (f g : X ⟶ Y), projection.map f = projection.map g →
      (∀ (S : Type u) [CommRing S] [Algebra R S], (tests S).map f = (tests S).map g) → f = g) {X : C} (h : X ⟶ X)
    (base : projection.map h = 𝟙 (projection.obj X))
    (points : ∀ (S : Type u) [CommRing S] [Algebra R S], (tests S).map h = id) : h = 𝟙 X := by
  refine detect h (𝟙 X) (base.trans (projection.map_id X).symm) ?_
  intro S inst alg
  exact (points S).trans ((tests S).map_id X).symm

/-- Reflect composition while category, projection and all point functors
are fvars. No mapId/mapComp term of the actual polynomial family is unfolded. -/
theorem reflectPointwiseComposition
    (detect : ∀ {X Y : C} (f g : X ⟶ Y), projection.map f = projection.map g →
      (∀ (S : Type u) [CommRing S] [Algebra R S], (tests S).map f = (tests S).map g) → f = g) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (base : projection.map f ≫ projection.map g = projection.map h)
    (points : ∀ (S : Type u) [CommRing S] [Algebra R S],
      (tests S).map h = (tests S).map g ∘ (tests S).map f) : f ≫ g = h := by
  refine detect (f ≫ g) h ((projection.map_comp f g).trans base) ?_
  intro S inst alg
  exact ((tests S).map_comp f g).trans (points S).symm

end AbstractPointReflection

section AbstractPathReadout
variable {V : Type j} [Quiver.{hj} V] {C : Type c} [Category.{hc} C]
  (objects : V → C)
  (edges : ∀ {a b : V}, (a ⟶ b) → (objects a ⟶ objects b))
  (pathHom : ∀ {a b : V}, Quiver.Path a b → (objects a ⟶ objects b))

/-- A path reader with its original unit and append equations agrees with
the free path functor. The entire induction is proved with category, vertices,
generators and path reader as independent fvars, before any model substitution. -/
theorem pathLift_readout
    (unit : ∀ a, pathHom (Quiver.Path.nil : Quiver.Path a a) = 𝟙 (objects a))
    (append : ∀ {a b d : V} (p : Quiver.Path a b) (e : b ⟶ d),
      pathHom (p.cons e) = pathHom p ≫ edges e)
    {a b : V} (p : Quiver.Path a b) :
    (Paths.lift { obj := objects, map := edges }).map p = pathHom p := by
  induction p with
  | nil => exact (unit _).symm
  | @cons b d p e ih =>
    exact (congrArg (fun f : objects a ⟶ objects b => f ≫ edges e) ih).trans (append p e).symm

end AbstractPathReadout

section OriginalPolynomialTotalH
variable {R : Type u} [CommRing R] {T W Q : PolynomialTheory.{u}}
  {m : T.obj.signature.SortType → ℕ} {n : W.obj.signature.SortType → ℕ}
  {p : Q.obj.signature.SortType → ℕ}
  {A : NaturalModel R T.obj m} {B : NaturalModel R W.obj n} {C : NaturalModel R Q.obj p}

/-- Theorem 8.12's actual total arrow is generated from the original
all-algebra primitive H and its original typed interpretation. -/
def polynomialNativeTotalH (i : Interpretation T.obj W.obj)
    (H : NaturalLinearPrimitiveChange i A B) :
    (⟨T, ⟨m, A⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) ⟶
      ⟨W, ⟨n, B⟩⟩ :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i), naturalChangeHomEquiv i A B H⟩

/-- Changing the original typed interpretation along equality commutes
with the native all-Hom constructor. The proof is entirely on interpretation
and original H variables; no actual path or model is unfolded. -/
theorem polynomialNativeTotalH_cast
    {i j : Interpretation T.obj W.obj} (same : i = j)
    (H : NaturalLinearPrimitiveChange i A B) :
    polynomialNativeTotalH (T := T) (W := W) j
      (cast (congrArg (fun q : Interpretation T.obj W.obj => NaturalLinearPrimitiveChange q A B) same) H) =
        polynomialNativeTotalH (T := T) (W := W) i H := by
  cases same
  rfl

/-- The original all-algebra H reads as the same sort-labelled state
map under CAN-1's existing actual total-point functor. No total-row unitor
or compositor is expanded after substituting the independent model. -/
theorem polynomialNativeTotalH_points (i : Interpretation T.obj W.obj)
    (H : NaturalLinearPrimitiveChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.obj.signature.SortType)
    (x : Fin (m s) → S) :
    PolynomialIndexedPoints.map S (polynomialNativeTotalH i H) ⟨s, x⟩ =
      (⟨i.onSort s, H.val.app S s x⟩ :
        PolynomialIndexedPoints.Points S
          (⟨W, ⟨n, B⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))) :=
  PolynomialIndexedPoints.map_representative S
    (⟨m, A⟩ : NaturalModels R T.obj) (⟨n, B⟩ : NaturalModels R W.obj)
    i (naturalChangeHomEquiv i A B H) s x

/-- The original H gives a function on labelled states independently
of the total-category composition and its pseudofunctor structure. -/
def polynomialRawPointFunction (i : Interpretation T.obj W.obj)
    (H : NaturalLinearPrimitiveChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] :
    PolynomialIndexedPoints.Points S
      (⟨T, ⟨m, A⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) →
    PolynomialIndexedPoints.Points S
      (⟨W, ⟨n, B⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))
  | ⟨s, x⟩ => ⟨i.onSort s, H.val.app S s x⟩

/-- Whole point-function readout uses the original representative theorem,
without asking the kernel to normalize a total-category composite. -/
theorem polynomialNativeTotalH_pointFunction (i : Interpretation T.obj W.obj)
    (H : NaturalLinearPrimitiveChange i A B)
    (S : Type u) [CommRing S] [Algebra R S] :
    (PolynomialIndexedPoints.functor S).map (polynomialNativeTotalH i H) =
      polynomialRawPointFunction i H S :=
  funext (fun ⟨s, x⟩ => polynomialNativeTotalH_points i H S s x)

/-- The independent raw point function of the original identity is id;
this calculation contains no total-category mapId or mapComp. -/
theorem polynomialRawPointFunction_identity (T : PolynomialTheory.{u})
    {m : T.obj.signature.SortType → ℕ} (A : NaturalModel R T.obj m)
    (S : Type u) [CommRing S] [Algebra R S] :
    polynomialRawPointFunction (Interpretation.identity T.obj)
      (NaturalModels.identity (⟨m, A⟩ : NaturalModels R T.obj)) S = id := by
  funext ⟨s, x⟩
  rfl

/-- Independent raw point functions compose by the existing all-algebra
linear-family composition readout, before any actual model is substituted. -/
theorem polynomialRawPointFunction_composition
    (i : Interpretation T.obj W.obj) (j : Interpretation W.obj Q.obj)
    (H : NaturalLinearPrimitiveChange i A B) (G : NaturalLinearPrimitiveChange j B C)
    (S : Type u) [CommRing S] [Algebra R S] :
    polynomialRawPointFunction (j.comp i) (G.comp H) S =
      polynomialRawPointFunction j G S ∘ polynomialRawPointFunction i H S := by
  funext ⟨s, x⟩
  change (⟨j.onSort (i.onSort s), (G.val.comp H.val).app S s x⟩ :
      PolynomialIndexedPoints.Points S
        (⟨Q, ⟨p, C⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))) =
    ⟨j.onSort (i.onSort s), G.val.app S (i.onSort s) (H.val.app S s x)⟩
  exact congrArg (fun v : Fin (p (j.onSort (i.onSort s))) → S =>
    (⟨j.onSort (i.onSort s), v⟩ : PolynomialIndexedPoints.Points S
      (⟨Q, ⟨p, C⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))))
        (NaturalLinearStateFamily.comp_app G.val H.val S s x)

/-- Generic identity readout is proved on independent native models,
before substituting any finite whole-diagram fixture. -/
theorem polynomialNativeTotalH_identity (T : PolynomialTheory.{u})
    {m : T.obj.signature.SortType → ℕ} (A : NaturalModel R T.obj m) :
    polynomialNativeTotalH (Interpretation.identity T.obj)
      (NaturalModels.identity (⟨m, A⟩ : NaturalModels R T.obj)) =
        𝟙 (⟨T, ⟨m, A⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) := by
  refine reflectPointwiseIdentity
    (Pseudofunctor.CoGrothendieck.forget (PolynomialTotalTerminals.polynomialTotalSemantics R))
    (fun S _ _ => PolynomialIndexedPoints.functor S)
    (fun {_ _} f g hb hp => PolynomialIndexedCoefficients.total_hom_ext hb hp)
    (polynomialNativeTotalH (Interpretation.identity T.obj)
      (NaturalModels.identity (⟨m, A⟩ : NaturalModels R T.obj))) rfl ?_
  intro S inst alg
  exact (polynomialNativeTotalH_pointFunction (Interpretation.identity T.obj)
    (NaturalModels.identity (⟨m, A⟩ : NaturalModels R T.obj)) S).trans
      (polynomialRawPointFunction_identity T A S)

/-- Generic composition reads the same two original H families. The
actual polynomial-row compositor is retained until its native transport
readout, and the proof is on all coefficient algebras and all source sorts. -/
theorem polynomialNativeTotalH_composition
    (i : Interpretation T.obj W.obj) (j : Interpretation W.obj Q.obj)
    (H : NaturalLinearPrimitiveChange i A B) (G : NaturalLinearPrimitiveChange j B C) :
    polynomialNativeTotalH i H ≫ polynomialNativeTotalH j G =
      polynomialNativeTotalH (j.comp i) (G.comp H) := by
  refine reflectPointwiseComposition
    (Pseudofunctor.CoGrothendieck.forget (PolynomialTotalTerminals.polynomialTotalSemantics R))
    (fun S _ _ => PolynomialIndexedPoints.functor S)
    (fun {_ _} f g hb hp => PolynomialIndexedCoefficients.total_hom_ext hb hp)
    (polynomialNativeTotalH i H) (polynomialNativeTotalH j G)
    (polynomialNativeTotalH (j.comp i) (G.comp H)) rfl ?_
  intro S inst alg
  exact (polynomialNativeTotalH_pointFunction (j.comp i) (G.comp H) S).trans
    ((polynomialRawPointFunction_composition i j H G S).trans
      (congrArg₂ (fun
        (g : PolynomialIndexedPoints.Points S
          (⟨W, ⟨n, B⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) →
            PolynomialIndexedPoints.Points S
              (⟨Q, ⟨p, C⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)))
        (f : PolynomialIndexedPoints.Points S
          (⟨T, ⟨m, A⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)) →
            PolynomialIndexedPoints.Points S
              (⟨W, ⟨n, B⟩⟩ : TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))) => g ∘ f)
        (polynomialNativeTotalH_pointFunction j G S).symm
        (polynomialNativeTotalH_pointFunction i H S).symm))

end OriginalPolynomialTotalH

section OriginalRawPathRecursion
variable {k R : Type u} [CommRing k] [CommRing R]

/-- The original pathChange recursion reads one append step with raw
models/H as fvars. No SemanticDiagram, total category or whole model-family
conversion occurs while establishing this definitional equation. -/
theorem originalPathChange_cons (P : PolynomialDiagramSpec k) (D : NaturalDiagramData P R)
    {a b d : P.shape.Vertex} (p : Quiver.Path a b) (e : b ⟶ d) :
    D.pathChange (p.cons e) =
      cast (congrArg (fun i : Interpretation (P.theory a) (P.theory d) =>
        NaturalLinearPrimitiveChange i (D.models a) (D.models d))
          (P.pathInterpretation_cons p e).symm)
        ((D.edge ⟨b, d, e⟩).comp (D.pathChange p)) := rfl

end OriginalRawPathRecursion

end SHIGURE.ConstrainedChanges
