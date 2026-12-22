import Formal.SHIGURE.Part7.LocalReconstruction.PrincipalEqualizer
import Formal.SHIGURE.Part7.LocalReconstruction.DensePrimitiveLogic
import Formal.SHIGURE.Part7.LocalReconstruction.SheafChange

/-! # Reconstruction from all test algebras (Theorem 22.2a)

## Implementation notes

The test site is the opposite of the under category of the coefficient
ring. A presheaf acts covariantly on all algebra homomorphisms. Its finite
transport tables need only satisfy the principal equalizers proved above.
The same reduction applies to relation and partial domain membership.

There are two steps in reading. Restrict to the test spectra, then read
finite tables. In the opposite direction reconstruct the primitive
structure on the affine site, then extend by density to arbitrary relative
test schemes. The equivalence covers all structure morphisms.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory AlgebraicGeometry Opposite SheafTables

universe u

noncomputable section

variable (R : CommRingCat.{u})

/-- The precise carrier input on the ring side, using only the finite
principal equalizers and the transport equations. -/
abbrev AlgebraCarrier :=
  Σ X : (Site R)ᵒᵖ → Type u, {d : Transport X // PrincipalMatching d.presheaf}

/-- General site assembly imposes exactly the finite principal equalizers
on transport tables at the test algebras. -/
def carrierEquiv : AlgebraCarrier R ≃ Carrier.{u} (topology R) :=
  Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun d =>
    (matching_principal_iff d.presheaf).symm

/-- Membership tables in the same presentation also need only the finite
principal checks, in addition to preservation by transport. -/
def membershipEquiv (F : Sheaf (topology R) (Type u)) :
    {d : MembershipTable F // PrincipalMembership (F := F) d} ≃ Subtable F :=
  Equiv.subtypeEquivRight fun d => principalMembership_iff (F := F) d

/-- A carrier on all test schemes is determined up to unique comparison by
its algebra table, and every such table assembles. -/
def carrierExtension : Sheaf (Scheme.zariskiTopology.over (Spec R)) (Type u) ≌
    Sheaf (topology R) (Type u) :=
  DenseTests.sheafEquivalence (spectrum R) _ _ (small_cover R)

/-- The actual semantic site for these coefficients. -/
abbrev relative := Scheme.zariskiTopology.over (Spec R)

/-- The first step of reading, with the existence and uniqueness of a
structure extending the test interpretation. -/
def comparison (σ : Signature.{u}) :
    SheafStructure σ (relative R) ≌ SheafStructure σ (topology R) :=
  DenseTests.structureEquivalence (spectrum R) _ _ (small_cover R) σ

/-- Theorem 22.2a. The local category uses all algebra transports, finite
principal equalizers, finite graphs on their specified domains, and natural
structure-preserving graphs for its arrows. -/
def reconstruction (σ : Signature.{u}) :
    SheafStructure σ (relative R) ≌ Diagram σ (topology R) :=
  (comparison R σ).trans (Cat.equivOfIso (Diagram.iso σ (topology R)))

variable {σ : Signature.{u}}

/-- The underlying carrier table on a test algebra comes from the relative
structure on that test's actual spectrum. -/
theorem reading_sort (M : SheafStructure σ (relative R)) (s : σ.SortType) (A : Under R) :
    (((reconstruction R σ).functor.obj M).sorts s).1 (op (op A)) =
      (M.carrier s).val.obj (op ((spectrum R).obj (op A))) := rfl

/-- The original carrier action on every algebra map is the singleton
transport value in the table. -/
theorem reading_transport (M : SheafStructure σ (relative R)) (s : σ.SortType)
    {A B : Under R} (g : A ⟶ B)
    (x : (M.carrier s).val.obj (op ((spectrum R).obj (op A)))) :
    (((reconstruction R σ).functor.obj M).sorts s).2.val.value g.op.op x =
      (M.carrier s).val.map ((spectrum R).map g.op).op x :=
  Transport.value_read ((comparison R σ).functor.obj M |>.carrier s).val g.op.op x

/-- A natural graph between these test tables gives a unique ambient structure map. -/
def homEquivOfReading (M N : SheafStructure σ (relative R)) :
    (M ⟶ N) ≃ ((reconstruction R σ).functor.obj M ⟶ (reconstruction R σ).functor.obj N) :=
  (reconstruction R σ).fullyFaithfulFunctor.homEquiv

/-- On assembly over the algebra site, the whole graph of an arrow gives
the actual restriction with only the specified endpoint transports. -/
theorem reading_map {M N : SheafStructure σ (relative R)} (f : M ⟶ N) :
    Diagram.assembleHom ((reconstruction R σ).functor.map f) =
      eqToHom (Diagram.assemble_read ((comparison R σ).functor.obj M)) ≫
        (comparison R σ).functor.map f ≫
          eqToHom (Diagram.assemble_read ((comparison R σ).functor.obj N)).symm :=
  Diagram.assembly_reading_map ((comparison R σ).functor.map f)

/-- Assembly on the test site recovers the entire primitive interpretation
there, before extending the object to general test schemes. -/
theorem reading_assemble (M : SheafStructure σ (relative R)) :
    ((reconstruction R σ).functor.obj M).assemble =
      DenseTests.obj (spectrum R) (topology R) (relative R) M :=
  Diagram.assemble_read _

/-- The original interpretation of every formula is read from the finite
table entries and local clauses on the algebra site. -/
theorem reading_formula (M : SheafStructure σ (relative R)) {Γ : List σ.SortType}
    (p : Formula σ Γ) (U : Site R)
    (x : (sheafTuple M.carrier Γ).val.obj (op ((spectrum R).obj U))) :
    ((reconstruction R σ).functor.obj M).formula p (op U) x ↔
      x ∈ (M.interpretFormula p).carrier.obj (op ((spectrum R).obj U)) :=
  (Diagram.read_formula ((comparison R σ).functor.obj M) p _ x).trans
    (DenseTests.formula_iff _ _ _ M p U x)

/-- Law inclusion for every formula is checked by local table evaluation on
the algebra tests alone. In particular this reflects inclusion on general schemes. -/
theorem reading_holds_iff (M : SheafStructure σ (relative R)) (l : Law σ) :
    ((reconstruction R σ).functor.obj M).holds l ↔ M.holdsLaw l := by
  rw [Diagram.holds_iff, reading_assemble]
  exact DenseTests.holds_iff _ _ _ _ _

/-- Theorem 22.2a for an arbitrary theory and all model morphisms. -/
def modelEquivalence (T : Theory.{u}) :
    (Diagram.semanticLaws T (relative R)).FullSubcategory ≌
      (Diagram.laws T (topology R)).FullSubcategory :=
  (DenseTests.restrictedEquivalence (spectrum R) (topology R) (relative R)
    (Diagram.semanticLaws T (relative R)) (Diagram.semanticLaws T (topology R))
    (small_cover R)
    (fun M => forall_congr' fun n => DenseTests.holds_iff _ _ _ M (T.law n))
    (fun e h n => SheafStructure.holdsLaw_of_iso e _ (h n))).trans
    (Cat.equivOfIso (Diagram.modelIso T (topology R)))

open SHIGURE.Copying SheafExamples

/-- The algebra table itself exhibits the two different local disjuncts
on the identity algebra of the product of two nonzero rings. -/
theorem product_disjunction (k : Type u) [CommRing k] [Nontrivial k] :
    let R := CommRingCat.of (k × k)
    let U : Site R := op (Under.mk (𝟙 R))
    let M := constantStructure (productSpectrum k) twoValueStructure
    let A := (reconstruction R _).functor.obj M
    ∃ x : A.Sections [PUnit.unit] (op U), A.formula twoValueLaw.conclusion (op U) x ∧
      ∀ b, ¬ A.formula (equalDesignated b) (op U) x := by
  intro R U M A
  have hu : op ((spectrum R).obj U) = whole k :=
    congrArg (fun g : Spec R ⟶ Spec R => op (Over.mk g)) (Spec.map_id R)
  have h : ∃ x : (sheafTuple M.carrier [PUnit.unit]).val.obj (op ((spectrum R).obj U)),
      x ∈ (M.interpretFormula twoValueLaw.conclusion).carrier.obj (op ((spectrum R).obj U)) ∧
      ∀ b, x ∉ (M.interpretFormula (equalDesignated b)).carrier.obj (op ((spectrum R).obj U)) := by
    rw [hu]
    exact ⟨_, local_disjunction k⟩
  obtain ⟨x, hx, hn⟩ := h
  exact ⟨x, (reading_formula R M _ U x).mpr hx,
    fun b hb => hn b ((reading_formula R M _ U x).mp hb)⟩

end

end SHIGURE.Reconstruction.AffineTests
