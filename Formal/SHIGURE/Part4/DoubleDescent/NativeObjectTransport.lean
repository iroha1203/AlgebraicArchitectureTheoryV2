import Formal.SHIGURE.Part1.Contexts

/-! # Transport a native model to chosen carriers in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (A : Models U) (X : P.signature.SortType → Type u)
  (e : ∀ s, Declaration.sort s ∈ U.declarations → X s ≃ A.obj.carrier s)

/-- Go from the selected carriers of X to the local carriers of A. -/
def readCarrier : CarrierMap U (selectedCarrier U X) A.obj.carrier :=
  fun s hs x => e s hs (selectedMap U X s hs x)

/-- Every retained sort is represented in full. -/
theorem readCarrier_bijective (s : P.signature.SortType)
    (hs : Declaration.sort s ∈ U.declarations) :
    Function.Bijective (readCarrier A X e s hs) :=
  (e s hs).bijective.comp (selectedMap_bijective X s hs)

/-- Transport preserves and reflects all supported Laws, not just the required ones. -/
theorem transport_law (p : Law P.signature) (hp : Declaration.lawBody p ⊆ U.declarations) :
    (A.obj.evaluation.pullback (le_refl U) (readCarrier A X e)).satisfies p hp ↔
      A.obj.evaluation.satisfies p hp :=
  A.obj.evaluation.satisfies_pullback_iff _ _ (readCarrier_bijective A X e) _ _

/-- The local model transported to the common family of carriers. -/
def transported : Models U :=
  ⟨⟨selectedCarrier U X, fun _ => selectedCarrier_omitted _,
    A.obj.evaluation.pullback (le_refl U) (readCarrier A X e),
    A.obj.evaluation.structural_pullback _ _ (readCarrier_bijective A X e) A.obj.structural⟩,
    fun n => (transport_law A X e _ _).mpr (A.satisfies_required n)⟩

/-- The transported primitive interpretation gives back the original one. -/
def forward : transported A X e ⟶ A :=
  ObjectProperty.homMk (show ContextStructure.Hom (transported A X e).obj A.obj from
    { onSort := readCarrier A X e
      relation_mem := fun _ _ _ p => p
      domain_mem := fun _ _ _ p => p
      graph_mem := fun _ _ _ _ p => p })

end SHIGURE.Inclusion.Native
