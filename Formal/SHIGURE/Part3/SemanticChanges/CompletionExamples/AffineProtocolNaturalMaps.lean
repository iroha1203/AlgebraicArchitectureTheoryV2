import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolTransport

/-! # All algebra-natural semantic arrows of the infinite protocol

## Implementation notes

The input is a native fixed-model arrow on every coefficient algebra, natural
under every algebra homomorphism. No polynomial, affine, or linear form is
stored. Its actual zero-input image over R gives the coefficient sequence;
the initial algebra map transports that same sequence to every test algebra.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol

open CategoryTheory

variable {R : Type u} [CommRing R] {a b d : ℕ → R}

/-- Independent semantic arrows on all coefficient algebras, with their actual naturality. -/
structure NaturalHom (a b : ℕ → R) where
  /-- Each component is an arbitrary actual fixed-model arrow, not a linear family. -/
  app (S : Type u) [CommRing S] [Algebra R S] :
    fixedModel S (algebraMap R S ∘ a) ⟶ fixedModel S (algebraMap R S ∘ b)
  /-- All original state values commute with every coefficient-algebra map. -/
  naturality {S U : Type u} [CommRing S] [CommRing U]
    [Algebra R S] [Algebra R U] (f : S →ₐ[R] U) (n : ℕ) (x : S) :
    f (stateValue (app S) n x) = stateValue (app U) n (f x)

/-- Equality of all native components is equality of the independent natural family. -/
@[ext] theorem NaturalHom.ext {f g : NaturalHom a b}
    (same : ∀ (S : Type u) [CommRing S] [Algebra R S], f.app S = g.app S) : f = g := by
  cases f with
  | mk fs fn =>
    cases g with
    | mk gs gn =>
      have e : fs = gs := by
        funext S inst alg
        exact same S
      cases e
      rfl

/-- Evaluate the very same full solution on every test algebra to obtain native semantic maps. -/
def naturalOfSolution (c : Solutions a b) : NaturalHom a b where
  app S := fixedMap (mapSolution (algebraMap R S) c)
  naturality f n x := by
    change f (x + algebraMap R _ (c.val n)) = (f x + algebraMap R _ (c.val n))
    rw [map_add, f.commutes]

/-- Recover the complete original solution from the actual component on the coefficient ring itself. -/
def NaturalHom.solution (f : NaturalHom a b) : Solutions a b :=
  protocolHomEquiv (f.app R)

/-- The scalar sequence is recovered at zero in the original coefficient algebra. -/
theorem NaturalHom.solution_apply (f : NaturalHom a b) (n : ℕ) :
    f.solution.val n = stateValue (f.app R) n 0 := rfl

/-- Naturality of the original zero-input state value determines it on every algebra. -/
theorem NaturalHom.zero_value (f : NaturalHom a b)
    (S : Type u) [CommRing S] [Algebra R S] (n : ℕ) :
    stateValue (f.app S) n 0 = algebraMap R S (f.solution.val n) := by
  have h := f.naturality (Algebra.ofId R S) n (0 : R)
  simpa only [Algebra.ofId_apply, map_zero, NaturalHom.solution_apply] using h.symm

/-- Every value of every actual component is recovered from that one full coefficient sequence. -/
theorem NaturalHom.whole_state (f : NaturalHom a b)
    (S : Type u) [CommRing S] [Algebra R S] (n : ℕ) (x : S) :
    stateValue (f.app S) n x = x + algebraMap R S (f.solution.val n) := by
  rw [state_normalForm, f.zero_value S n]

/-- Constructing the natural maps and extracting at the original ring returns the whole solution. -/
theorem solution_naturalOfSolution (c : Solutions a b) : (naturalOfSolution c).solution = c := by
  apply Subtype.ext
  funext n
  change (0 + algebraMap R R (c.val n) : R) = c.val n
  simp only [Algebra.algebraMap_self, RingHom.id_apply, zero_add]

/-- The original native map on every algebra is recovered, including its fixed-sort components. -/
theorem naturalOfSolution_solution (f : NaturalHom a b) : naturalOfSolution f.solution = f := by
  apply NaturalHom.ext
  intro S inst alg
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  cases s with
  | state n =>
    let y : S := x
    change (y + algebraMap R S (f.solution.val n) : S) = stateValue (f.app S) n y
    exact (f.whole_state S n y).symm
  | parameter => exact (parameter_fixed (f.app S) x).symm
  | observation => exact (FixedModel.Hom.fixes (f.app S) FixedSort.observation x).symm

/-- Example 7.11: all algebra-natural semantic arrows correspond bijectively to all full solutions. -/
def naturalProtocolHomEquiv : NaturalHom a b ≃ Solutions a b where
  toFun := NaturalHom.solution
  invFun := naturalOfSolution
  left_inv := naturalOfSolution_solution
  right_inv := solution_naturalOfSolution

/-- The identity natural arrow is identity on every original fixed model. -/
def naturalIdentity (a : ℕ → R) : NaturalHom a a where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

/-- Composition is composition of the whole actual fixed-model components. -/
def NaturalHom.comp (f : NaturalHom a b) (g : NaturalHom b d) : NaturalHom a d where
  app S := f.app S ≫ g.app S
  naturality φ n x := by
    simp only [stateValue_comp]
    exact (g.naturality φ n (stateValue (f.app _) n x)).trans
      (congrArg (stateValue (g.app _) n) (f.naturality φ n x))

/-- The natural identity has zero coefficient sequence. -/
theorem naturalProtocolHomEquiv_id (a : ℕ → R) :
    naturalProtocolHomEquiv (naturalIdentity a) = ⟨fun _ => 0, zero_solution a⟩ :=
  protocolHomEquiv_id a

/-- Composition of all-algebra natural arrows is componentwise coefficient addition. -/
theorem naturalProtocolHomEquiv_comp (f : NaturalHom a b) (g : NaturalHom b d) :
    naturalProtocolHomEquiv (f.comp g) = composeSolutions (naturalProtocolHomEquiv f)
      (naturalProtocolHomEquiv g) := protocolHomEquiv_comp (f.app R) (g.app R)

end SHIGURE.SemanticChanges.AffineProtocol
