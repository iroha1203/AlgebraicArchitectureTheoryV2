import Formal.SHIGURE.Part3.SemanticChanges.NativeStagePrograms

/-!
# Native readings along actual input maps

A family of inputs is assigned its original Part I environment by an actual
comparison arrow. This directly reads the term and positive formula on the
family. For an isomorphism of native profiles the displayed guard can be
chosen with exactly the same domain object as on the target profile.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm

variable {T : Theory.{u}} (B : Model T) {Γ : List T.signature.SortType} {s : T.signature.SortType}
variable {X Z : Type u}

/-- Read a term on the assignment supplied by a comparison of actual inputs. -/
def termAlong (f : X ⟶ Assignment B.obj.carrier Γ) (t : Term T.signature Γ s) :
    StageValue X (B.obj.carrier s) where
  holds x y := ∀ z, t.Evaluates B.obj (f (x z)) (y z)
  restrict h k z := h (k z)
  functional h h' := ConcreteCategory.hom_ext (C := Type u) _ _ fun z =>
    t.evaluates_unique B.obj _ (h z) (h' z)

/-- The source family satisfies its formula when its native assignment does. -/
abbrev formulaAlong (f : X ⟶ Assignment B.obj.carrier Γ) (p : Formula T.signature Γ) : Sieve X :=
  (predicateStages B p).pullback f

/-- Read the displayed target guard over the actual source via its input isomorphism.
The domain object retains the original target guard's assignments and witnesses. -/
noncomputable def presentationAlong (e : X ≅ Assignment B.obj.carrier Γ) (p : Formula T.signature Γ) :
    StageValue.DomainPresentation (formulaAlong B e.hom p) where
  mono := reindexPredicate e.symm (predicatePresentation B p).mono
  generic a := by
    change p.Holds B.obj (e.hom (e.inv a.val))
    rw [inv_hom_id_apply]
    exact a.property
  factor {U} x hx := by
    let k : U ⟶ {a : Assignment B.obj.carrier Γ // p.Holds B.obj a} :=
      ↾fun z => ⟨e.hom (x z), hx z⟩
    exact ⟨k, ConcreteCategory.hom_ext (C := Type u) _ _ fun z => hom_inv_id_apply e (x z)⟩

/-- Both guard derivations hold on the actual source before any use of the word quotient. -/
theorem guardedAlong_iff {p : Formula T.signature Γ} (t : GuardedTerm T p s)
    (f : X ⟶ Assignment B.obj.carrier Γ) (x : Z ⟶ X) :
    (termAlong B f t.term).domain x ↔ formulaAlong B f p x :=
  guarded_domain_iff B t (x ≫ f)

/-- Totality is discharged by the written derivation at the actual source assignment. -/
theorem totalAlong_defined (f : X ⟶ Assignment B.obj.carrier Γ) (t : (language T).Term Γ s) :
    (termAlong B f t.1).domain (𝟙 _) :=
  (termStages_domain_iff B t.1 f).2 fun z => t.2.sound B.obj B.property (f z) True.intro

end SHIGURE.SemanticChanges.NativeCartesian
