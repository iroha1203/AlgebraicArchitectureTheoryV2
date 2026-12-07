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

universe u j hj c hc
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open scoped CategoryTheory.Pseudofunctor.StrongTrans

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

end OriginalPolynomialTotalH

end SHIGURE.ConstrainedChanges
