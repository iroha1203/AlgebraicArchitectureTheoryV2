import Formal.SHIGURE.Part7.FiniteDetermination.RootTests
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-!
# Primitive readings distinguish the two realizations of Example 23.5

## Implementation notes

Both structures use the same Part 1 signature, with addition,
multiplication, every coefficient, and all the named roots. Its theory
contains the infinite family of square equations. A Law extension
appends exactly the written equation `t₀ = 0`. The actual field, local
ring and quotient supply the carriers and the algebra operations.

Theorem 22.2 evaluates the added equation on the singleton readings.
Its comparison of morphisms also detects the asymmetry of the quotient:
the forward map descends, while the reverse map would identify two
marked values that are distinct in the source of the quotient.

Comparing the underlying rings alone would hide which named value
distinguishes the models. Reading the operation and quantity slots on
a common signature makes the added Law testable in the same syntax.
-/

noncomputable section
namespace SHIGURE.InfiniteRoots.Reading

open CategoryTheory Reconstruction

universe u v
variable (k : Type u) [Field k]

/-- The one-sorted signature includes the two binary ring operations,
all coefficient values, and the full countable family of primitive values. -/
def signature (k : Type u) : Signature.{u} where
  SortType := PUnit
  Total := ULift.{u} Bool
  Rel := PEmpty
  Partial := PEmpty
  Quantity := k ⊕ ULift.{u} ℕ
  totalArity _ := ⟨[PUnit.unit, PUnit.unit], PUnit.unit⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity _ := ⟨[], PUnit.unit⟩

/-- All operations in the chosen signature are total. -/
instance partial_empty : IsEmpty (signature k).Partial := inferInstanceAs (IsEmpty PEmpty)

/-- Closed term naming a scalar or a primitive root. -/
def name (q : k ⊕ ULift.{u} ℕ) : Term (signature k) [] PUnit.unit :=
  .app (.quantity q) (@Term.argsNil (signature k) [])

/-- Closed term for a product of two named expressions. -/
def product (x y : Term (signature k) [] PUnit.unit) : Term (signature k) [] PUnit.unit :=
  Term.app (sig := signature k) (.total ⟨true⟩) (x.argsCons (y.argsCons Term.argsNil))

/-- The individual written equation `tᵢ = tᵢ₊₁ · tᵢ₊₁`. -/
def equation (i : ℕ) : Law (signature k) :=
  let y := name k (.inr ⟨i + 1⟩)
  Law.equality (name k (.inr ⟨i⟩)) (product k y y)

/-- All the original equations, with the original names preserved. -/
def theory : Theory.{u} := ⟨signature k, ULift.{u} ℕ, fun i => equation k i.down⟩

/-- The additional Law equates the initial primitive with the scalar zero. -/
def added : Law (signature k) := Law.equality (name k (.inr ⟨0⟩)) (name k (.inl 0))

/-- The family of equations after imposing the extra Law, in Part 1. -/
def extension : LawExtension (theory k) where
  LawName := Option (ULift.{u} ℕ)
  law i := i.elim (added k) (fun j => equation k j.down)
  includes i := ⟨some i, rfl⟩

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The actual algebra operations with the selected sequence of marked values. -/
def data (z : ℕ → R) : Structure (signature k) where
  carrier _ := R
  total op x := if op.down then x.head * x.tail.head else x.head + x.tail.head
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q _ := Sum.elim (algebraMap k R) (fun i => z i.down) q

/-- The original Laws are the square relations in the given algebra. -/
theorem equation_iff (z : ℕ → R) (i : ℕ) :
    (equation k i).Holds (data k z) ↔ z i = z (i + 1) ^ 2 := by
  rw [equation, Law.holds_equality_totalValue_iff, sq]
  exact ⟨fun h => h Assignment.empty, fun h _ => h⟩

/-- The local test of the added Law reads the actual primitive value.
This applies to either algebra, with its own carrier. -/
theorem added_iff (z : ℕ → R) :
    Primitive.satisfies (Primitive.read (data k z)) (added k) ↔ z 0 = 0 := by
  rw [Primitive.satisfies_read, added, Law.holds_equality_totalValue_iff]
  change (∀ _ : Assignment (data k z).carrier [], z 0 = algebraMap k R 0) ↔ _
  rw [map_zero]
  exact ⟨fun h => h Assignment.empty, fun h _ => h⟩

/-- The constant zero sequence realizes all the equations and passes the
local test of the extra Law. -/
theorem zero_reading :
    (theory k).modelProperty (data k (0 : ℕ → k)) ∧
      Primitive.satisfies (Primitive.read (data k (0 : ℕ → k))) (added k) :=
  ⟨fun i => (equation_iff k _ i.down).mpr (zero_pow two_ne_zero).symm,
    (added_iff k _).mpr rfl⟩

/-- The constant one sequence satisfies every original equation and fails
the same local test of the extra Law. -/
theorem one_reading :
    (theory k).modelProperty (data k (1 : ℕ → k)) ∧
      ¬ Primitive.satisfies (Primitive.read (data k (1 : ℕ → k))) (added k) :=
  ⟨fun i => (equation_iff k _ i.down).mpr (one_pow _).symm,
    fun h => one_ne_zero ((added_iff k _).mp h)⟩

/-- Any full sequence satisfying the original relations gives a native model. -/
def model (z : ℕ → R) (hz : ∀ i, z i = z (i + 1) ^ 2) : Model (theory k) :=
  ⟨data k z, fun i => (equation_iff k z i.down).mpr (hz i.down)⟩

/-- A sequence with the extra equation produces an actual extended model. -/
def extendedModel (z : ℕ → R) (hz : ∀ i, z i = z (i + 1) ^ 2)
    (h : z 0 = 0) : Model (extension k).theory := by
  refine ⟨data k z, fun i => ?_⟩
  cases i with
  | none => exact (Primitive.satisfies_read _ _).mp ((added_iff k z).mpr h)
  | some i => exact (equation_iff k z i.down).mpr (hz i.down)

/-- On the one-slot table for the original name, Theorem 22.2 reads the
prescribed value even in a nonreduced algebra. -/
theorem read_value (z : ℕ → R) (hz : ∀ i, z i = z (i + 1) ^ 2) (i : ℕ) :
    ((LocalModel.objectEquiv _ (model k z hz)).tables.value
      (.quantity (.inr ⟨i⟩) Assignment.empty)) = z i := rfl

/-- The marked algebra maps really give morphisms in the Part 1 model category. -/
def map (z : ℕ → R) (w : ℕ → S) (f : R →ₐ[k] S) (h : ∀ i, f (z i) = w i) :
    StructureMap (data k z) (data k w) where
  onSort _ := f
  total_comm op x := by
    obtain ⟨b⟩ := op
    cases b
    · exact map_add f (show R from x.head) (show R from x.tail.head)
    · exact map_mul f (show R from x.head) (show R from x.tail.head)
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q _ := by
    cases q with
    | inl c => exact f.commutes c
    | inr i => exact h i.down

/-- Every native map preserves the critical equation because it preserves
the two individually marked values on its two sides. -/
theorem zero_preserved {z : ℕ → R} {w : ℕ → S}
    (f : StructureMap (data k z) (data k w)) (hz : z 0 = 0) : w 0 = 0 := by
  have he : f.onSort PUnit.unit (z 0) = w 0 :=
    f.quantity_comm (.inr ⟨0⟩) Assignment.empty
  have hc : f.onSort PUnit.unit (algebraMap k R 0) = algebraMap k S 0 :=
    f.quantity_comm (.inl 0) Assignment.empty
  rw [map_zero, map_zero] at hc
  rw [← he, hz, hc]

/-- The local realization before the additional Law. -/
def before : Model (theory k) := model k (t k) (t_square k)

/-- The images of all the quantities in the quotient still satisfy
every primitive relation. -/
theorem images_square (i : ℕ) :
    impose k (t k i) = impose k (t k (i + 1)) ^ 2 :=
  (congrArg (impose k) (t_square k i)).trans (map_pow _ _ _)

/-- The realization with the new Law is a model of the extended theory. -/
def quotientModel : Model (extension k).theory :=
  extendedModel k (fun i => impose k (t k i)) (images_square k) (impose_zero k)

/-- Compare the quotient on exactly the original declaration, by the
inclusion of the extended theory from Proposition 2.3. -/
def after : Model (theory k) := (extension k).forget.obj (quotientModel k)

/-- Both readings remember all the primitive values, including the
initial quantity and its nonzero square root in the quotient. -/
theorem primitive_values (i : ℕ) :
    (LocalModel.read (before k)).tables.value (.quantity (.inr ⟨i⟩) Assignment.empty) =
      t k i ∧
    (LocalModel.read (after k)).tables.value (.quantity (.inr ⟨i⟩) Assignment.empty) =
      impose k (t k i) := ⟨rfl, rfl⟩

/-- Theorem 22.2 evaluates the same Law differently on the two actual
families of finite tables in Example 23.5. -/
theorem distinguish :
    ¬ Primitive.satisfies (LocalModel.read (before k)).tables (added k) ∧
      Primitive.satisfies (LocalModel.read (after k)).tables (added k) :=
  ⟨fun h => t_ne_zero k 0 ((added_iff k (t k)).mp h),
    (added_iff k (fun i => impose k (t k i))).mpr (impose_zero k)⟩

/-- The quotient preserves all the indicated symbols and hence gives
a genuine native arrow on the original signature. -/
def quotientArrow : before k ⟶ after k :=
  ObjectProperty.homMk (map k (t k) (fun i => impose k (t k i)) (impose k) (fun _ => rfl))

/-- The local arrow from Theorem 22.2 has precisely the quotient map
as its underlying function on all ring elements. -/
theorem quotient_read (x : Local k) :
    (LocalModel.readHom (quotientArrow k)).table.apply PUnit.unit x = impose k x :=
  LocalModel.readHom_apply (quotientArrow k) _ x

/-- Even the existence of a local arrow in the opposite direction would
make the two original marked values equal by equation (22.2). -/
theorem no_reverse :
    ¬ Nonempty (LocalModel.read (after k) ⟶ LocalModel.read (before k)) := by
  rintro ⟨g⟩
  obtain ⟨f, _, _⟩ := LocalModel.extension g
  exact t_ne_zero k 0 (zero_preserved k (z := fun i => impose k (t k i))
    (w := t k) f.hom (impose_zero k))

/-- Example 23.5. Every finite Artin comparison is bijective, yet the
primitive reconstruction distinguishes the objects even up to isomorphism. -/
theorem finite_tests_and_reading :
    (∀ (R : Type v) [CommRing R] [Algebra k R] [IsLocalRing R] [IsArtinianRing R],
      Function.Bijective (InfiniteRoots.restrict k (R := R))) ∧
    ¬ Nonempty (LocalModel.read (before k) ≅ LocalModel.read (after k)) :=
  ⟨fun R _ _ _ _ => artin_bijective k R, fun ⟨e⟩ => no_reverse k ⟨e.inv⟩⟩

end SHIGURE.InfiniteRoots.Reading
