import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Structural support for law-free derivations under original Law naming -/

universe u

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient

open DeclarationContext

variable {P : PrimitivePresentation.{u}} {L : Type u}
  (original : L → Law P.signature) (names : L → P.theory.LawName)
  (name_eq : ∀ n, original n = P.theory.law (names n))

/-- Retype the actual law-free proof first at the original Laws, then at
the same original named presentation. -/
def reindexLawFree {Γ : List P.signature.SortType} {p q : Formula P.signature Γ}
    (d : Derivation P.signature.emptyTheory p q) : Derivation P.theory p q :=
  reindexDerivationCore original P.theory.law names name_eq
    (reindexDerivationCore P.signature.emptyTheory.law original (fun e => nomatch e)
      (fun e => nomatch e) d)

variable {U : DeclarationContext P}

open Set in
/-- Original Law naming preserves a law-free proof's structural support:
each node has only its sequent body and the support of its actual children. -/
theorem reindexLawFree_supported
    (body_kept : ∀ law : Law P.signature, Declaration.lawBody (P := P) law ⊆ U.declarations) :
    {Γ : List P.signature.SortType} → {p q : Formula P.signature Γ} →
    (d : Derivation P.signature.emptyTheory p q) →
      Declaration.derivation (reindexLawFree original names name_eq d) ⊆ U.declarations
  | _, _, _, .required noLaw => nomatch noLaw
  | _, _, _, @Derivation.cut _ Γ p q r d e => by
    change (Declaration.lawBody ⟨Γ, p, r⟩ ∪
      (Declaration.derivation (reindexLawFree original names name_eq d) ∪
        Declaration.derivation (reindexLawFree original names name_eq e))) ⊆ U.declarations
    exact union_subset (body_kept ⟨Γ, p, r⟩)
      (union_subset (reindexLawFree_supported body_kept d) (reindexLawFree_supported body_kept e))
  | _, _, _, @Derivation.andIntro _ Γ p q r d e => by
    change (Declaration.lawBody ⟨Γ, r, p.conj q⟩ ∪
      (Declaration.derivation (reindexLawFree original names name_eq d) ∪
        Declaration.derivation (reindexLawFree original names name_eq e))) ⊆ U.declarations
    exact union_subset (body_kept ⟨Γ, r, p.conj q⟩)
      (union_subset (reindexLawFree_supported body_kept d) (reindexLawFree_supported body_kept e))
  | _, _, _, @Derivation.orElim _ Γ p q r c d e => by
    change (Declaration.lawBody ⟨Γ, c.conj (p.disj q), r⟩ ∪
      (Declaration.derivation (reindexLawFree original names name_eq d) ∪
        Declaration.derivation (reindexLawFree original names name_eq e))) ⊆ U.declarations
    exact union_subset (body_kept ⟨Γ, c.conj (p.disj q), r⟩)
      (union_subset (reindexLawFree_supported body_kept d) (reindexLawFree_supported body_kept e))
  | _, _, _, @Derivation.rename _ Γ Δ p q ρ d => by
    change (Declaration.lawBody ⟨Δ, p.rename ρ, q.rename ρ⟩ ∪
      Declaration.derivation (reindexLawFree original names name_eq d)) ⊆ U.declarations
    exact union_subset (body_kept ⟨Δ, p.rename ρ, q.rename ρ⟩) (reindexLawFree_supported body_kept d)
  | _, _, _, @Derivation.existsElim _ Γ s p c q d => by
    change (Declaration.lawBody ⟨Γ, c.conj p.ex, q⟩ ∪
      Declaration.derivation (reindexLawFree original names name_eq d)) ⊆ U.declarations
    exact union_subset (body_kept ⟨Γ, c.conj p.ex, q⟩) (reindexLawFree_supported body_kept d)
  | _, _, _, @Derivation.refl _ Γ p =>
    union_subset (body_kept ⟨Γ, p, p⟩) (empty_subset _)
  | _, _, _, .graph ax =>
    union_subset (body_kept ax.toLaw) (empty_subset _)
  | _, _, _, @Derivation.truth _ Γ p =>
    union_subset (body_kept ⟨Γ, p, .truth⟩) (empty_subset _)
  | _, _, _, @Derivation.falsehood _ Γ q =>
    union_subset (body_kept ⟨Γ, .falsehood, q⟩) (empty_subset _)
  | _, _, _, @Derivation.andLeft _ Γ p q =>
    union_subset (body_kept ⟨Γ, p.conj q, p⟩) (empty_subset _)
  | _, _, _, @Derivation.andRight _ Γ p q =>
    union_subset (body_kept ⟨Γ, p.conj q, q⟩) (empty_subset _)
  | _, _, _, @Derivation.orLeft _ Γ p q =>
    union_subset (body_kept ⟨Γ, p, p.disj q⟩) (empty_subset _)
  | _, _, _, @Derivation.orRight _ Γ p q =>
    union_subset (body_kept ⟨Γ, q, p.disj q⟩) (empty_subset _)
  | _, _, _, @Derivation.existsIntro _ Γ _ p x =>
    union_subset (body_kept ⟨Γ, p.rename (Renaming.openHead x), p.ex⟩) (empty_subset _)
  | _, _, _, @Derivation.eqRefl _ Γ _ x =>
    union_subset (body_kept ⟨Γ, .truth, .atom (.eq x x)⟩) (empty_subset _)
  | _, _, _, @Derivation.eqSubst _ Γ _ p x y =>
    union_subset (body_kept ⟨Γ, (Formula.atom (.eq x y)).conj (p.rename (Renaming.openHead x)),
      p.rename (Renaming.openHead y)⟩) (empty_subset _)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.OmittedLawQuotient
