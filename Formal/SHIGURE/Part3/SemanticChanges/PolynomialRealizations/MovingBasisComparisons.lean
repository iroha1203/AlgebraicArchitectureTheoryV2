import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalLinearBasisIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisAction
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisons

/-! # Independent native comparisons of moving polynomial changes

Implementation notes: endpoint maps and their inverse families are independent
inputs. Their original primitive equations and the square are stated on every
coefficient algebra. No acting group element or action equality is an input.
The native comparison is evaluated into the existing Part I comma category.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open CategoryTheory SemanticChanges

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : T.signature.SortType → ℕ}

/-- An independent natural linear isomorphism preserving the actual original primitives. -/
structure NaturalLinearModelIso (A B : NaturalModel R T m) extends NaturalLinearStateIso R m where
  total_comm (S : Type u) [CommRing S] [Algebra R S] (f : T.signature.Total)
      (xs : Assignment (fun s => Fin (m s) → S) (T.signature.totalArity f).inputs) :
    hom.app S _ ((A.evaluate S).obj.total f xs) =
      (B.evaluate S).obj.total f (xs.map (hom.app S))
  quantity_comm (S : Type u) [CommRing S] [Algebra R S] (q : T.signature.Quantity)
      (xs : Assignment (fun s => Fin (m s) → S) (T.signature.quantityArity q).inputs) :
    hom.app S _ ((A.evaluate S).obj.quantity q xs) =
      (B.evaluate S).obj.quantity q (xs.map (hom.app S))

namespace NaturalLinearStateIso

/-- Identity of an independently supplied native component forces its extracted GL component to be one. -/
theorem toBasisFamily_eq_one_of_app_eq {σ : Type u} {rank : σ → ℕ}
    (a : NaturalLinearStateIso R rank) (s : σ)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] (x : Fin (rank s) → S),
      a.hom.app S s x = x) : a.toBasisFamily s = 1 := by
  have hh : a.hom s = (identityLinearStateFamily R rank) s := by
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalLinearMap.ext
    intro S inst alg
    apply LinearMap.ext
    intro x
    funext ⟨j⟩
    exact congrFun (h S (fun k => x ⟨k⟩)) j
  apply Units.ext
  change (fun k l => ConstrainedChanges.PolynomialNaturalMaps.extractMatrix
    (a.hom s) ⟨k⟩ ⟨l⟩) = (1 : Matrix (Fin (rank s)) (Fin (rank s)) R)
  rw [hh]
  exact congrFun identityLinearStateFamily_matrices s

/-- Reversing independent natural maps reverses the extracted matrix units. -/
theorem symm_toBasisFamily {σ : Type u} {rank : σ → ℕ}
    (a : NaturalLinearStateIso R rank) : a.symm.toBasisFamily = a.toBasisFamily⁻¹ := rfl

end NaturalLinearStateIso

namespace NaturalLinearModelIso

variable {A B : NaturalModel R T m}

/-- The independent natural data gives an actual map of the original structures. -/
def structureMap (a : NaturalLinearModelIso A B)
    (S : Type u) [CommRing S] [Algebra R S] :
    StructureMap (A.evaluate S).obj (B.evaluate S).obj where
  onSort := a.hom.app S
  total_comm := a.total_comm S
  quantity_comm := a.quantity_comm S
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- Inverse primitive preservation follows from the actual two-sided inverse equations. -/
def inverseStructureMap (a : NaturalLinearModelIso A B)
    (S : Type u) [CommRing S] [Algebra R S] :
    StructureMap (B.evaluate S).obj (A.evaluate S).obj where
  onSort := a.inv.app S
  total_comm f xs := by
    have h := congrArg (a.inv.app S _) (a.total_comm S f (xs.map (a.inv.app S)))
    have hx : (xs.map (a.inv.app S)).map (a.hom.app S) = xs := by
      apply Assignment.ext
      intro s j
      exact a.toNaturalLinearStateIso.hom_inv_apply S s (xs j)
    rw [hx] at h
    simp only [id_eq] at h
    rw [a.toNaturalLinearStateIso.inv_hom_apply] at h
    exact h.symm
  quantity_comm q xs := by
    have h := congrArg (a.inv.app S _) (a.quantity_comm S q (xs.map (a.inv.app S)))
    have hx : (xs.map (a.inv.app S)).map (a.hom.app S) = xs := by
      apply Assignment.ext
      intro s j
      exact a.toNaturalLinearStateIso.hom_inv_apply S s (xs j)
    rw [hx] at h
    simp only [id_eq] at h
    rw [a.toNaturalLinearStateIso.inv_hom_apply] at h
    exact h.symm
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

/-- Evaluate the independent natural isomorphism as an actual Part I model isomorphism. -/
def modelIso (a : NaturalLinearModelIso A B)
    (S : Type u) [CommRing S] [Algebra R S] : A.evaluate S ≅ B.evaluate S where
  hom := ObjectProperty.homMk (a.structureMap S)
  inv := ObjectProperty.homMk (a.inverseStructureMap S)
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    exact a.toNaturalLinearStateIso.inv_hom_apply S s x
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    exact a.toNaturalLinearStateIso.hom_inv_apply S s x

/-- The actual model isomorphism retains the independent forward native family. -/
@[simp] theorem modelIso_hom_apply (a : NaturalLinearModelIso A B)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.signature.SortType)
    (x : Fin (m s) → S) : (a.modelIso S).hom.hom.onSort s x = a.hom.app S s x := rfl

/-- The inverse actual model arrow retains the independently supplied inverse family. -/
@[simp] theorem modelIso_inv_apply (a : NaturalLinearModelIso A B)
    (S : Type u) [CommRing S] [Algebra R S] (s : T.signature.SortType)
    (x : Fin (m s) → S) : (a.modelIso S).inv.hom.onSort s x = a.inv.app S s x := rfl

/-- Both independently supplied native families determine a lawful natural model isomorphism. -/
@[ext] theorem ext {c d : NaturalLinearModelIso A B}
    (hh : c.hom = d.hom) (hi : c.inv = d.inv) : c = d := by
  cases c
  cases d
  have he := NaturalLinearStateIso.ext hh hi
  cases he
  rfl

/-- The original primitive equations recover the complete target model as conjugation
by the matrices extracted from the independent inverse family. -/
theorem target_eq_changeBasis (c : NaturalLinearModelIso A B) :
    B.val = A.val.changeBasis c.toNaturalLinearStateIso.symm.toBasisFamily := by
  have inputs (S : Type u) [CommRing S] [Algebra R S] (Γ : List T.signature.SortType)
      (xs : Assignment (fun s => Fin (m s) → S) Γ) :
      (xs.map (c.inv.app S)).map (c.hom.app S) = xs := by
    apply Assignment.ext
    intro s k
    exact c.toNaturalLinearStateIso.hom_inv_apply S s (xs k)
  apply NaturalStructure.eq_of_operations_eq
  · intro S inst alg f xs
    rw [NaturalStructure.changeBasis_total,
      NaturalLinearStateIso.toBasisFamily_natural,
      NaturalLinearStateIso.toBasisFamily_inv_natural]
    have h := c.total_comm S f (xs.map (c.inv.app S))
    rw [inputs] at h
    exact h.symm
  · intro S inst alg q xs
    rw [NaturalStructure.changeBasis_quantity,
      NaturalLinearStateIso.toBasisFamily_natural,
      NaturalLinearStateIso.toBasisFamily_inv_natural]
    have h := c.quantity_comm S q (xs.map (c.inv.app S))
    rw [inputs] at h
    exact h.symm

/-- The canonical comparison has the inverse chosen basis as its native forward arrow. -/
def ofBasis (A : NaturalModel R T m) (G : PolynomialBasisFamily R m) :
    NaturalLinearModelIso A (A.changeBasis G) where
  toNaturalLinearStateIso := G⁻¹.toNaturalIso
  total_comm S _ _ := (A.val.changeBasisMap G S).total_comm
  quantity_comm S _ _ := (A.val.changeBasisMap G S).quantity_comm

end NaturalLinearModelIso

variable {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {a : sig₀.SortType → ℕ} {b : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData R i a b K ρ}

/-- The original linear-natural endpoint comparisons, fixing the shared closed sorts
and satisfying the actual square on every coefficient algebra. -/
structure NaturalLinearComparison (p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D) where
  sourceIso : NaturalLinearModelIso p.source q.source
  targetIso : NaturalLinearModelIso p.target q.target
  source_fixed (S : Type u) [CommRing S] [Algebra R S] (s : K.SortType)
      (x : Fin (a (D.sourceNames.val.onSort s)) → S) :
    sourceIso.hom.app S (D.sourceNames.val.onSort s) x = x
  target_fixed (S : Type u) [CommRing S] [Algebra R S] (s : K.SortType)
      (x : Fin (b (D.targetNames.val.onSort s)) → S) :
    targetIso.hom.app S (D.targetNames.val.onSort s) x = x
  comm (S : Type u) [CommRing S] [Algebra R S] (s : sig₀.SortType)
      (x : Fin (a s) → S) :
    q.change.val.val.app S s (sourceIso.hom.app S s x) =
      targetIso.hom.app S (i.onSort s) (p.change.val.val.app S s x)

namespace MovingSemanticPoint

/-- Evaluate the independent moving point as the original primitive-change object. -/
def primitiveChange (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D)
    (S : Type u) [CommRing S] [Algebra R S] : PrimitiveChange i where
  source := p.source.evaluate S
  target := p.target.evaluate S
  comparison := ⟨p.change.val.val.app S, p.change.val.property S⟩

end MovingSemanticPoint

namespace NaturalLinearComparison

variable {p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- The raw natural comparison gives a genuine primitive comparison on every test algebra. -/
def primitiveComparison (c : NaturalLinearComparison p q)
    (S : Type u) [CommRing S] [Algebra R S] :
    PrimitiveComparison (p.primitiveChange S) (q.primitiveChange S) where
  sourceIso := c.sourceIso.modelIso S
  targetIso := c.targetIso.modelIso S
  comm := c.comm S

/-- Connect the native comparison to the existing full comma-isomorphism API. -/
def commaIso (c : NaturalLinearComparison p q)
    (S : Type u) [CommRing S] [Algebra R S] :
    (p.primitiveChange S).toComma ≅ (q.primitiveChange S).toComma :=
  (c.primitiveComparison S).toCommaIso

/-- The inverse endpoint families recover both actual acting bases and their fixed sorts. -/
def toBasisGroup (c : NaturalLinearComparison p q) : MovingBasisGroup D := by
  refine ⟨⟨c.sourceIso.toNaturalLinearStateIso.symm.toBasisFamily,
    c.targetIso.toNaturalLinearStateIso.symm.toBasisFamily⟩, ?_, ?_⟩
  · intro s
    apply NaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq
    intro S inst alg x
    change c.sourceIso.inv.app S _ x = x
    calc
      _ = c.sourceIso.inv.app S _ (c.sourceIso.hom.app S _ x) :=
        congrArg (c.sourceIso.inv.app S _) (c.source_fixed S s x).symm
      _ = x := c.sourceIso.toNaturalLinearStateIso.inv_hom_apply S _ x
  · intro s
    apply NaturalLinearStateIso.toBasisFamily_eq_one_of_app_eq
    intro S inst alg x
    change c.targetIso.inv.app S _ x = x
    calc
      _ = c.targetIso.inv.app S _ (c.targetIso.hom.app S _ x) :=
        congrArg (c.targetIso.inv.app S _) (c.target_fixed S s x).symm
      _ = x := c.targetIso.toNaturalLinearStateIso.inv_hom_apply S _ x

/-- Original primitive equations and the original square recover the entire target point. -/
theorem changeBasis_toBasisGroup (c : NaturalLinearComparison p q) :
    p.changeBasis c.toBasisGroup = q := by
  apply MovingSemanticPoint.ext
  · exact c.sourceIso.target_eq_changeBasis.symm
  · exact c.targetIso.target_eq_changeBasis.symm
  · apply congrArg NaturalLinearStateFamily.matrices
    apply NaturalLinearStateFamily.ext
    intro S inst alg s x
    change (p.change.val.val.changeBasis
      c.sourceIso.toNaturalLinearStateIso.symm.toBasisFamily
      c.targetIso.toNaturalLinearStateIso.symm.toBasisFamily).app S s x =
      q.change.val.val.app S s x
    rw [NaturalLinearStateFamily.changeBasis_app,
      NaturalLinearStateIso.toBasisFamily_natural,
      NaturalLinearStateIso.toBasisFamily_inv_natural]
    have h := c.comm S s (c.sourceIso.inv.app S s x)
    rw [c.sourceIso.toNaturalLinearStateIso.hom_inv_apply] at h
    exact h.symm

/-- An actual chosen basis gives an original native comparison; its square follows
from inverse cancellation, even when the original state arrow is singular. -/
def ofBasis (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D) (g : MovingBasisGroup D) :
    NaturalLinearComparison p (p.changeBasis g) where
  sourceIso := NaturalLinearModelIso.ofBasis p.source g.val.1
  targetIso := NaturalLinearModelIso.ofBasis p.target g.val.2
  source_fixed S _ _ s x := by
    change g.val.1⁻¹.natural.app S _ x = x
    apply PolynomialBasisFamily.natural_app_eq_self
    change (g.val.1 (D.sourceNames.val.onSort s))⁻¹ = 1
    rw [MovingBasisGroup.source_fixed D g s, inv_one]
  target_fixed S _ _ s x := by
    change g.val.2⁻¹.natural.app S _ x = x
    apply PolynomialBasisFamily.natural_app_eq_self
    change (g.val.2 (D.targetNames.val.onSort s))⁻¹ = 1
    rw [MovingBasisGroup.target_fixed D g s, inv_one]
  comm S _ _ s x := by
    change g.val.2⁻¹.natural.app S _
      (p.change.val.val.app S s (g.val.1.natural.app S s (g.val.1⁻¹.natural.app S s x))) = _
    rw [PolynomialBasisFamily.apply_inverse]
    rfl

/-- Independent endpoint families determine the complete natural comparison. -/
@[ext] theorem ext {c d : NaturalLinearComparison p q}
    (hs : c.sourceIso = d.sourceIso) (ht : c.targetIso = d.targetIso) : c = d := by
  cases c
  cases d
  cases hs
  cases ht
  rfl

/-- The recovered group element of an actual basis comparison is the whole original pair. -/
@[simp] theorem toBasisGroup_ofBasis (p : MovingSemanticPoint E₀ E₁ d₀ d₁ D)
    (g : MovingBasisGroup D) : (ofBasis p g).toBasisGroup = g := by
  apply Subtype.ext
  apply Prod.ext
  · change (g.val.1⁻¹.toNaturalIso).symm.toBasisFamily = g.val.1
    rw [NaturalLinearStateIso.symm_toBasisFamily,
      PolynomialBasisFamily.toNaturalIso_toBasisFamily, inv_inv]
  · change (g.val.2⁻¹.toNaturalIso).symm.toBasisFamily = g.val.2
    rw [NaturalLinearStateIso.symm_toBasisFamily,
      PolynomialBasisFamily.toNaturalIso_toBasisFamily, inv_inv]

/-- Evaluate an action-groupoid arrow as an independent native comparison. -/
def ofActionWitness (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    NaturalLinearComparison p q := by
  rcases w with ⟨g, h⟩
  exact h ▸ ofBasis p g

/-- Source native forward map of an action arrow; equality transport preserves the family. -/
theorem ofActionWitness_source_hom (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    (ofActionWitness w).sourceIso.hom = w.val.val.1⁻¹.natural := by
  rcases w with ⟨g, h⟩
  cases h
  rfl

/-- Proposition 7.9(2) target rule. A right action witness gives the inverse target basis as the
forward comparison on natural families. -/
theorem ofActionWitness_target_hom (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    (ofActionWitness w).targetIso.hom = w.val.val.2⁻¹.natural := by
  rcases w with ⟨g, h⟩
  cases h
  rfl

/-- The source inverse is the original source basis, rather than its inverse. -/
theorem ofActionWitness_source_inv (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    (ofActionWitness w).sourceIso.inv = w.val.val.1.natural := by
  rcases w with ⟨g, h⟩
  cases h
  change (g.val.1⁻¹)⁻¹.natural = g.val.1.natural
  rw [inv_inv]

/-- The target inverse retains the independent target basis. -/
theorem ofActionWitness_target_inv (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    (ofActionWitness w).targetIso.inv = w.val.val.2.natural := by
  rcases w with ⟨g, h⟩
  cases h
  change (g.val.2⁻¹)⁻¹.natural = g.val.2.natural
  rw [inv_inv]

/-- Extraction after evaluating an action arrow retains its entire group element. -/
theorem toBasisGroup_ofActionWitness (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    (ofActionWitness w).toBasisGroup = w.val := by
  rcases w with ⟨g, h⟩
  cases h
  exact toBasisGroup_ofBasis p g

/-- Evaluating the independently recovered group element preserves both endpoint isomorphisms. -/
theorem ofActionWitness_toBasisGroup (c : NaturalLinearComparison p q) :
    ofActionWitness ⟨c.toBasisGroup, c.changeBasis_toBasisGroup⟩ = c := by
  apply ext
  · apply NaturalLinearModelIso.ext
    · rw [ofActionWitness_source_hom]
      exact c.sourceIso.toNaturalLinearStateIso.symm.toBasisFamily_inv_natural
    · rw [ofActionWitness_source_inv]
      exact c.sourceIso.toNaturalLinearStateIso.symm.toBasisFamily_natural
  · apply NaturalLinearModelIso.ext
    · rw [ofActionWitness_target_hom]
      exact c.targetIso.toNaturalLinearStateIso.symm.toBasisFamily_inv_natural
    · rw [ofActionWitness_target_inv]
      exact c.targetIso.toNaturalLinearStateIso.symm.toBasisFamily_natural

end NaturalLinearComparison

/-- Proposition 7.9(2): all original fixed natural linear comparisons are exactly
all arrows of the two-sided basis action, without requiring the state arrow to be invertible. -/
def basisComparisonHomEquiv (p q : MovingSemanticPoint E₀ E₁ d₀ d₁ D) :
    {g : MovingBasisGroup D // p.changeBasis g = q} ≃ NaturalLinearComparison p q where
  toFun := NaturalLinearComparison.ofActionWitness
  invFun c := ⟨c.toBasisGroup, c.changeBasis_toBasisGroup⟩
  left_inv w := Subtype.ext (NaturalLinearComparison.toBasisGroup_ofActionWitness w)
  right_inv := NaturalLinearComparison.ofActionWitness_toBasisGroup

end SHIGURE.PolynomialRealizations
