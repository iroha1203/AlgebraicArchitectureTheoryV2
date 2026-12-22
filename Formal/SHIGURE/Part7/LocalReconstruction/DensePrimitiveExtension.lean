import Formal.SHIGURE.Part2.Recovery.SheafStructureIso
import Formal.SHIGURE.Part7.LocalReconstruction.DenseSmallSheaf
import Formal.SHIGURE.Part7.LocalReconstruction.DensePrimitiveRestriction

/-! # Extending the primitive structure from its tests (Theorem 22.2a)

## Implementation notes

First extend the carrier sheaves and compare them with the given test
carriers. For each primitive predicate, use the inverse image under this
comparison and extend by local membership. Full faithfulness on Hom now
extends each operation. For partial values we first restrict the comparison
to the extended domain. The resulting carrier isomorphisms respect all
declarations simultaneously.
-/

namespace SHIGURE.Reconstruction.DenseTests

open CategoryTheory

universe u

noncomputable section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (G : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsDenseSubsite J K]
  {σ : Signature.{u}}

section

variable (M : SheafStructure σ J) (X : σ.SortType → Sheaf K (Type u))
  (e : ∀ s, (res G J K).obj (X s) ≅ M.carrier s)
  {Γ : List σ.SortType} {s : σ.SortType}

/-- Apply the carrier comparison to every input of a primitive. -/
def compareInputs (Γ : List σ.SortType) :
    (res G J K).obj (sheafTuple X Γ) ⟶ sheafTuple M.carrier Γ :=
  sheafTupleMap (fun s => (e s).hom) Γ

/-- Each total operation, or quantity, is extended on the Hom of its full inputs. -/
def extendOperation (f : sheafTuple M.carrier Γ ⟶ M.carrier s) :
    sheafTuple X Γ ⟶ X s :=
  (res G J K).preimage (compareInputs G J K M X e Γ ≫ f ≫ (e s).inv)

/-- The extension has the prescribed values on every test. -/
theorem extendOperation_comp (f : sheafTuple M.carrier Γ ⟶ M.carrier s) :
    (res G J K).map (extendOperation G J K M X e f) ≫ (e s).hom =
      compareInputs G J K M X e Γ ≫ f := by
  simp only [extendOperation, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Extend either a relation or an input domain after comparing test sections. -/
def extendMembership (P : SheafPredicate (sheafTuple M.carrier Γ)) :
    SheafPredicate (sheafTuple X Γ) :=
  extendPredicate G J K (P.preimage (compareInputs G J K M X e Γ))

variable [G.Full]

/-- The restricted predicate has exactly the prescribed membership under the comparison. -/
theorem extendMembership_eq (P : SheafPredicate (sheafTuple M.carrier Γ)) :
    (predicate G J K (extendMembership G J K M X e P)).carrier =
      (P.preimage (compareInputs G J K M X e Γ)).carrier :=
  congrArg SheafPredicate.carrier (restrict_extend G J K _)

/-- Restrict the comparison of tuples to satisfying sections. -/
def compareDomain (P : SheafPredicate (sheafTuple M.carrier Γ)) :
    (res G J K).obj (extendMembership G J K M X e P).toSheaf ⟶ P.toSheaf :=
  SheafPredicate.mapAlong (compareInputs G J K M X e Γ) (le_of_eq (extendMembership_eq G J K M X e P))

/-- Extend a partial value using exactly the extended domain sheaf. -/
def extendValue (P : SheafPredicate (sheafTuple M.carrier Γ)) (f : P.toSheaf ⟶ M.carrier s) :
    (extendMembership G J K M X e P).toSheaf ⟶ X s :=
  (res G J K).preimage (compareDomain G J K M X e P ≫ f ≫ (e s).inv)

/-- The partial output agrees on each defined test input. -/
theorem extendValue_comp (P : SheafPredicate (sheafTuple M.carrier Γ)) (f : P.toSheaf ⟶ M.carrier s) :
    (res G J K).map (extendValue G J K M X e P f) ≫ (e s).hom =
      compareDomain G J K M X e P ≫ f := by
  simp only [extendValue, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Recover the whole structure on the extended carriers. -/
def extendStructure : SheafStructure σ K where
  carrier := X
  total f := extendOperation G J K M X e (M.total f)
  relation r := extendMembership G J K M X e (M.relation r)
  partialDomain p := extendMembership G J K M X e (M.partialDomain p)
  partialValue p := extendValue G J K M X e (M.partialDomain p) (M.partialValue p)
  quantity q := extendOperation G J K M X e (M.quantity q)

/-- All the carrier identifications form a single isomorphism of primitive
structures on the given tests. -/
def extensionIso : obj G J K (extendStructure G J K M X e) ≅ M :=
  SheafStructure.isoOfCarrier e
    (fun f => extendOperation_comp G J K M X e (M.total f))
    (fun q => extendOperation_comp G J K M X e (M.quantity q))
    (fun r => extendMembership_eq G J K M X e (M.relation r))
    (fun p => extendMembership_eq G J K M X e (M.partialDomain p))
    (fun p => extendValue_comp G J K M X e (M.partialDomain p) (M.partialValue p))

end

/-- Any comparison between the test presentations of two extensions admits
a unique lift, even without invertibility. -/
theorem unique_arrow {A B : SheafStructure σ K} (f : obj G J K A ⟶ obj G J K B) :
    ∃! g : A ⟶ B, arrow G J K g = f := by
  obtain ⟨g, hg⟩ := restriction_surjective G J K f
  exact ⟨g, hg, fun _ hh => restriction_injective G J K (hh.trans hg.symm)⟩

/-- Extensions with the same test presentation have a specified comparison
isomorphism, obtained by lifting the isomorphism on the test site. -/
def compareExtensions {A B : SheafStructure σ K} {M : SheafStructure σ J}
    (e : obj G J K A ≅ M) (d : obj G J K B ≅ M) : A ≅ B :=
  (restrictionFullyFaithful G J K σ).preimageIso (e ≪≫ d.symm)

variable [G.Full]

/-- The small sections on test objects suffice to extend the whole structure. -/
theorem structure_surjective (h : SmallCovers G K) (M : SheafStructure σ J) :
    ∃ A : SheafStructure σ K, Nonempty (obj G J K A ≅ M) := by
  choose X hX using fun s => exists_extension G J K h (M.carrier s)
  let e := fun s => Classical.choice (hX s)
  exact ⟨extendStructure G J K M X e, ⟨extensionIso G J K M X e⟩⟩

/-- Theorem 22.2a on a dense site with small covers. Structures and all
structure maps are recovered from the tests. -/
def structureEquivalence (h : SmallCovers G K) (σ : Signature.{u}) :
    SheafStructure σ K ≌ SheafStructure σ J := by
  let F := restriction G J K σ
  letI : F.Full := (restrictionFullyFaithful G J K σ).full
  letI : F.Faithful := (restrictionFullyFaithful G J K σ).faithful
  letI : F.EssSurj := ⟨structure_surjective G J K h⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

end

end SHIGURE.Reconstruction.DenseTests
