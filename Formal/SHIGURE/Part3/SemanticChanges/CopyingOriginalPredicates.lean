import Formal.SHIGURE.Part2.Realizations.CopyingMode
import Formal.SHIGURE.Part3.SemanticChanges.OriginalProgramAlgebra

/-!
# Generalized inputs of the original copying predicates

The copying mode of Definition 4.1 uses actual subsheaves. Their satisfying
families at a sheaf stage are precisely the maps factoring through their
inclusions. A named partial graph uses both legs of its actual span; its
local image recovers the subsheaf defined by the original atom.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u v w

namespace SHIGURE.SemanticChanges.CopyingPrograms

open ProgramTerm OriginalProgram

variable {D : Type v} [Category.{w} D] {J : GrothendieckTopology D}
variable {F G H : Sheaf J (Type u)}

/-- The generalized inputs of a subsheaf carry satisfying sections on every test. -/
def sectionSieve (P : SheafPredicate F) : Sieve F where
  arrows _ x := ∀ (U : Dᵒᵖ) (z : _), x.val.app U z ∈ P.carrier.obj U
  downward_closed hx k U z := hx U (k.val.app U z)

/-- The inclusion of the original subsheaf presents its sectionwise satisfaction sieve. -/
def sectionPresentation (P : SheafPredicate F) :
    StageValue.DomainPresentation (sectionSieve P) := by
  letI : Mono P.inclusion.val := inferInstanceAs (Mono P.carrier.ι)
  letI : Mono P.inclusion := Sheaf.Hom.mono_of_presheaf_mono J (Type u) P.inclusion
  refine ⟨MonoOver.mk P.inclusion, ?_, ?_⟩
  · change ∀ (U : Dᵒᵖ) (z : P.toSheaf.val.obj U), P.inclusion.val.app U z ∈ P.carrier.obj U
    exact fun _ z => z.property
  · intro _ x hx
    refine ⟨⟨{ app := fun U => ↾fun z => ⟨x.val.app U z, hx U z⟩
               naturality := ?_ }⟩, ?_⟩
    · intro U V i
      ext z
      exact Subtype.ext (FunctorToTypes.naturality _ _ x.val i z)
    · exact Sheaf.Hom.ext rfl

/-- Sheafification of the actual section subfunctor agrees with the indicated subsheaf. -/
private theorem ofLocal_eq {Q : Subfunctor F.val} (P : SheafPredicate F) (h : Q = P.carrier) :
    SheafPredicate.ofLocal Q = P := by
  subst Q
  have carrier_injective : Function.Injective (fun Q : SheafPredicate F => Q.carrier) := by
    rintro ⟨Q₁, _⟩ ⟨Q₂, _⟩ he
    change Q₁ = Q₂ at he
    subst Q₂
    rfl
  apply carrier_injective
  exact (P.carrier.eq_sheafify ((isSheaf_iff_isSheaf_of_type J F.val).mp F.cond) P.isSheaf).symm

/-- Pull a displayed mono back along the actual tuple of positions and take its sheaf image. -/
def testMono (args : H ⟶ F) (m : MonoOver F) : SheafPredicate H :=
  (SheafPredicate.existsAlong m.arrow SheafPredicate.truth).preimage args

/-- The image of the inclusion of a subsheaf is that same subsheaf. -/
private theorem image_inclusion (P : SheafPredicate F) :
    SheafPredicate.existsAlong P.inclusion SheafPredicate.truth = P := by
  apply ofLocal_eq
  ext U a
  constructor
  · rintro ⟨b, rfl⟩
    exact b.val.property
  · intro h
    let b : P.toSheaf.val.obj U := ⟨a, h⟩
    exact ⟨⟨b, SheafPredicate.mem_truth U b⟩, rfl⟩

/-- Local section witnesses for the actual two legs of a primitive span. -/
def graphSections (args : H ⟶ F) (out : H ⟶ G) (p : AmbientPartial F G) : Subfunctor H.val where
  obj U := {a | ∃ z : (p.dom : Sheaf J (Type u)).val.obj U,
    p.dom.arrow.val.app U z = args.val.app U a ∧ p.val.val.app U z = out.val.app U a}
  map := by
    rintro U V i a ⟨z, h, k⟩
    refine ⟨(p.dom : Sheaf J (Type u)).val.map i z, ?_, ?_⟩
    · rw [FunctorToTypes.naturality _ _ p.dom.arrow.val, FunctorToTypes.naturality _ _ args.val, h]
    · rw [FunctorToTypes.naturality _ _ p.val.val, FunctorToTypes.naturality _ _ out.val, k]

/-- Read a graph atom as its subsheaf of locally witnessed values. -/
def testGraph (args : H ⟶ F) (out : H ⟶ G) (p : AmbientPartial F G) : SheafPredicate H :=
  SheafPredicate.ofLocal (graphSections args out p)

variable {sig : Signature.{u}} {S : Scheme.{u}}
variable (A : SheafStructure sig (Scheme.zariskiTopology.over S))
variable {Γ : List sig.SortType}

/-- Testing the actual relation mono at the written positions recovers its Part II atom. -/
theorem test_named_relation (j : sig.Rel) (ρ : Renaming (sig.relInputs j) Γ) :
    testMono (sheafTupleRename A.carrier (@ρ))
      (actualPredicate (Copying.copyingStructureRule sig S) A (.relation j)) =
      A.interpretAtom (.rel j (@ρ)) :=
  congrArg (fun P => SheafPredicate.preimage P (sheafTupleRename A.carrier (@ρ))) (image_inclusion (A.relation j))

/-- Testing the actual partial domain at the written positions recovers its Part II guard. -/
theorem test_named_domain (j : sig.Partial) (ρ : Renaming (sig.partialArity j).inputs Γ) :
    testMono (sheafTupleRename A.carrier (@ρ))
      (actualPredicate (Copying.copyingStructureRule sig S) A (.domain j)) =
      A.interpretAtom (.domain j (@ρ)) :=
  congrArg (fun P => SheafPredicate.preimage P (sheafTupleRename A.carrier (@ρ))) (image_inclusion (A.partialDomain j))

/-- The sheaf span read by the original graph node is the actual positive atom,
including for the originally specified partial domain. -/
theorem test_named_graph (op : Operation sig) (ρ : Renaming op.arity.inputs Γ)
    (out : Var Γ op.arity.output) :
    testGraph (sheafTupleRename A.carrier (@ρ)) (sheafTupleProj A.carrier out)
      (actualHead (Copying.copyingStructureRule sig S) A op) = A.interpretAtom (.graph op (@ρ) out) := by
  apply ofLocal_eq
  ext U a
  cases op with
  | total j =>
    change (∃ z, z = _ ∧ (A.total j).val.app U z = _) ↔
      (A.total j).val.app U _ = _
    simp
  | quantity j =>
    change (∃ z, z = _ ∧ (A.quantity j).val.app U z = _) ↔
      (A.quantity j).val.app U _ = _
    simp
  | partialOp j =>
    have h := A.mem_partialGraph_iff j (@ρ) out U a
    dsimp only at h
    rw [SheafStructure.interpretAtom, h]
    constructor
    · rintro ⟨⟨z, hz⟩, he, hv⟩
      change z = (sheafTupleRename A.carrier (@ρ)).val.app U a at he
      subst z
      exact ⟨hz, hv⟩
    · rintro ⟨hz, hv⟩
      exact ⟨⟨_, hz⟩, rfl, hv⟩

end SHIGURE.SemanticChanges.CopyingPrograms
