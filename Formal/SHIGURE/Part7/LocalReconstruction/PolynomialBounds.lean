import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialCoefficients
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialDegrees
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedRestriction

/-! # Degree and carrier conditions on the free polynomial category

## Implementation notes

A separate upper degree applies to each declaration, including each
quantity. The local tests use the vanishing of high coefficients at the
generic tuple. We compare these tests with the bounded natural structures
of Part 3, then restrict both inverse functors to full subcategories.
The rank condition is arbitrary. In particular one may fix every rank
or allow all rank families, keeping all allowed comparison maps.
-/

universe u v w z

namespace SHIGURE.Reconstruction.Polynomial

open CategoryTheory PolynomialRealizations MvPolynomial

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

namespace Primitives

variable {σ : Signature.{u}} {rank : σ.SortType → ℕ}

/-- The high-coefficient conditions of Theorem 22.2a(3) at all primitive slots. -/
def Bounded (G : Primitives R σ rank) (d : PrimitiveDegreeBounds σ) : Prop :=
  (∀ f, (G.total f).Bounded (d.total f)) ∧ (∀ q, (G.quantity q).Bounded (d.quantity q))

/-- The local conditions are equivalent to the original generic polynomial bounds. -/
theorem bounded_iff (G : Primitives R σ rank) (d : PrimitiveDegreeBounds σ) :
    G.Bounded d ↔ G.assemble.HasDegreeBounds d := by
  constructor
  · intro h
    constructor
    · intro f i
      exact (mem_restrictTotalDegree _ _ _).mpr (((G.total f).bounded_iff _).mp (h.1 f) ⟨i⟩)
    · intro q i
      exact (mem_restrictTotalDegree _ _ _).mpr (((G.quantity q).bounded_iff _).mp (h.2 q) ⟨i⟩)
  · intro h
    constructor
    · intro f
      exact ((G.total f).bounded_iff _).mpr fun i =>
        (mem_restrictTotalDegree _ _ _).mp (h.1 f i.down)
    · intro q
      exact ((G.quantity q).bounded_iff _).mpr fun i =>
        (mem_restrictTotalDegree _ _ _).mp (h.2 q i.down)

/-- Reading a natural structure preserves and reflects its prescribed degrees. -/
theorem bounded_read_iff (A : NaturalStructure R σ rank) (d : PrimitiveDegreeBounds σ) :
    (read A).Bounded d ↔ A.HasDegreeBounds d := by
  rw [bounded_iff, assemble_read]

/-- All local degree tests persist under arbitrary coefficient change. -/
theorem Bounded.change {G : Primitives R σ rank} {d : PrimitiveDegreeBounds σ}
    (h : G.Bounded d) (φ : R →+* S) : (G.change φ).Bounded d :=
  ⟨fun f => (h.1 f).change φ, fun q => (h.2 q).change φ⟩

end Primitives

/-- Equality after forgetting an object condition detects equality of the entire
lifted functor. Proof fields do not change any component of a morphism. -/
theorem fullSubcategory_ext {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
    {P : ObjectProperty D} {F G : C ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) :
    F = G := by
  have e {M N : C ⥤ D} (same : M = N) (hm : ∀ X, P (M.obj X)) (hn : ∀ X, P (N.obj X)) :
      P.lift M hm = P.lift N hn := by
    subst N
    rfl
  exact e h (fun X => (F.obj X).property) (fun X => (G.obj X).property)

namespace ModelTable

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The rank and degree condition on Part 3 models. -/
def nativeCondition (R : Type u) [CommRing R] (T : Theory.{u}) [IsEmpty T.signature.Rel]
    [IsEmpty T.signature.Partial] (c : (T.signature.SortType → ℕ) → Prop)
    (d : PrimitiveDegreeBounds T.signature) : ObjectProperty (NaturalModels R T) :=
  fun A => c A.1 ∧ A.2.val.HasDegreeBounds d

/-- The corresponding rank and high-coefficient conditions on local tables. -/
def tableCondition (R : Type u) [CommRing R] (T : Theory.{u}) [IsEmpty T.signature.Rel]
    [IsEmpty T.signature.Partial] (c : (T.signature.SortType → ℕ) → Prop)
    (d : PrimitiveDegreeBounds T.signature) : ObjectProperty (ModelTable R T) :=
  fun X => c X.rank ∧ X.data.Bounded d

variable (R T) (c : (T.signature.SortType → ℕ) → Prop)
  (d : PrimitiveDegreeBounds T.signature)

/-- Restrict reading to the admissible ranks and degrees. -/
def boundedReading : (nativeCondition R T c d).FullSubcategory ⥤
    (tableCondition R T c d).FullSubcategory :=
  (tableCondition R T c d).lift ((nativeCondition R T c d).ι ⋙ reading R T) fun A =>
    ⟨A.property.1, (Primitives.bounded_read_iff _ _).mpr A.property.2⟩

/-- Restrict assembly to the admissible ranks and degrees. -/
def boundedAssembly : (tableCondition R T c d).FullSubcategory ⥤
    (nativeCondition R T c d).FullSubcategory :=
  (nativeCondition R T c d).lift ((tableCondition R T c d).ι ⋙ assembly R T) fun X =>
    ⟨X.property.1, (Primitives.bounded_iff _ _).mp X.property.2⟩

/-- The Part 3 round trip fixes all admissible objects and the original full Hom sets. -/
theorem boundedReading_assembly :
    boundedReading R T c d ⋙ boundedAssembly R T c d =
      𝟭 (nativeCondition R T c d).FullSubcategory := by
  apply fullSubcategory_ext
  change (nativeCondition R T c d).ι ⋙ reading R T ⋙ assembly R T =
    (nativeCondition R T c d).ι
  rw [reading_assembly, Functor.comp_id]

/-- All high-coefficient constrained local tables and comparison slots are recovered. -/
theorem boundedAssembly_reading :
    boundedAssembly R T c d ⋙ boundedReading R T c d =
      𝟭 (tableCondition R T c d).FullSubcategory := by
  apply fullSubcategory_ext
  change (tableCondition R T c d).ι ⋙ assembly R T ⋙ reading R T =
    (tableCondition R T c d).ι
  rw [assembly_reading, Functor.comp_id]

/-- Theorem 22.2a(3). The full category equivalence with prescribed ranks and degrees. -/
def boundedEquivalence : (nativeCondition R T c d).FullSubcategory ≌
    (tableCondition R T c d).FullSubcategory :=
  CategoryTheory.Equivalence.mk (boundedReading R T c d) (boundedAssembly R T c d)
    (eqToIso (boundedReading_assembly R T c d).symm)
    (eqToIso (boundedAssembly_reading R T c d))

variable {R}

/-- Change coefficients on the constrained local models, keeping every comparison. -/
def boundedCoefficients (φ : R →+* S) :
    (tableCondition R T c d).FullSubcategory ⥤ (tableCondition S T c d).FullSubcategory :=
  (tableCondition S T c d).lift ((tableCondition R T c d).ι ⋙ coefficients T φ) fun X => by
    refine ⟨X.property.1, ?_⟩
    change ((coefficients T φ).obj X.obj).data.Bounded d
    rw [coefficients_data]
    exact X.property.2.change φ

/-- The original coefficient functor restricts to the constrained Part 3 models. -/
def boundedNativeCoefficients (φ : R →+* S) :
    (nativeCondition R T c d).FullSubcategory ⥤ (nativeCondition S T c d).FullSubcategory :=
  (nativeCondition S T c d).lift
    ((nativeCondition R T c d).ι ⋙ NaturalModels.coefficientChange T φ) fun A =>
    ⟨A.property.1, NaturalStructure.HasDegreeBounds.baseChange d A.property.2 φ⟩

/-- The restricted assembly square commutes on the full subcategories. -/
theorem boundedCoefficients_assembly (φ : R →+* S) :
    boundedCoefficients T c d φ ⋙ boundedAssembly S T c d =
      boundedAssembly R T c d ⋙ boundedNativeCoefficients T c d φ := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R T c d).ι ⋙ F) (coefficients_assembly T φ)

/-- The restricted reading square commutes on the full subcategories. -/
theorem boundedReading_coefficients (φ : R →+* S) :
    boundedReading R T c d ⋙ boundedCoefficients T c d φ =
      boundedNativeCoefficients T c d φ ⋙ boundedReading S T c d := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (nativeCondition R T c d).ι ⋙ F) (reading_coefficients T φ)

/-- The constrained local comparison for the identity coefficient map. -/
theorem boundedCoefficients_id (R : Type u) [CommRing R] :
    boundedCoefficients T c d (RingHom.id R) = 𝟭 (tableCondition R T c d).FullSubcategory := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R T c d).ι ⋙ F) (coefficients_id T R)

/-- The constrained composition comparison after arbitrary consecutive changes. -/
theorem boundedCoefficients_comp {U : Type u} [CommRing U] (φ : R →+* S) (ψ : S →+* U) :
    boundedCoefficients T c d φ ⋙ boundedCoefficients T c d ψ =
      boundedCoefficients T c d (ψ.comp φ) := by
  apply fullSubcategory_ext
  exact congrArg (fun F => (tableCondition R T c d).ι ⋙ F) (coefficients_comp T φ ψ)

end ModelTable

end

end SHIGURE.Reconstruction.Polynomial
