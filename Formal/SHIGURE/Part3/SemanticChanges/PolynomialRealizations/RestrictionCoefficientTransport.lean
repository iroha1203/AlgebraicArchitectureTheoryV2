import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedPolynomialReducts
import Formal.SHIGURE.Part1.CompositionComparison

/-! # Restriction and arbitrary coefficient change

For the fixed reduct in Proposition 7.9, changing coefficients restricts
independent natural families to coefficient algebras. This commutes with
actual typed-name restriction and exact shared-rank transport. Consequently
every fixed primitive residual is mapped by `MvPolynomial.map`, and its
vanishing is preserved by every ring homomorphism.
-/

universe u

noncomputable section

namespace SHIGURE

namespace SignatureNames

/-- Compose typed primitive names in their actual argument order. Each arity
proof comes from the two original arities and composition of list maps. -/
@[simps] def comp {S T U : Signature.{u}} (g : SignatureNames T U)
    (f : SignatureNames S T) : SignatureNames S U where
  onSort := g.onSort ∘ f.onSort
  onTotal := g.onTotal ∘ f.onTotal
  onRel := g.onRel ∘ f.onRel
  onPartial := g.onPartial ∘ f.onPartial
  onQuantity := g.onQuantity ∘ f.onQuantity
  totalArity op := by
    have h := congrArg (fun a : Arity T.SortType =>
      (⟨a.inputs.map g.onSort, g.onSort a.output⟩ : Arity U.SortType)) (f.totalArity op)
    simpa only [List.map_map, Function.comp_apply] using h.trans (g.totalArity _)
  relInputs r := by
    have h := congrArg (List.map g.onSort) (f.relInputs r)
    simpa only [List.map_map] using h.trans (g.relInputs _)
  partialArity op := by
    have h := congrArg (fun a : Arity T.SortType =>
      (⟨a.inputs.map g.onSort, g.onSort a.output⟩ : Arity U.SortType)) (f.partialArity op)
    simpa only [List.map_map, Function.comp_apply] using h.trans (g.partialArity _)
  quantityArity q := by
    have h := congrArg (fun a : Arity T.SortType =>
      (⟨a.inputs.map g.onSort, g.onSort a.output⟩ : Arity U.SortType)) (f.quantityArity q)
    simpa only [List.map_map, Function.comp_apply] using h.trans (g.quantityArity _)

end SignatureNames

namespace PolynomialRealizations

/-- Reading a transported assignment at its transported variable recovers the
original value. This auxiliary API supports literal arity composition. -/
private theorem cast_assignment_apply {K : Type u} {X : K → Type u}
    {Γ Δ : List K} (h : Γ = Δ) (xs : Assignment X Γ) {s : K} (i : Var Γ s) :
    (h ▸ xs) (Renaming.castContext h i) = xs i := by
  cases h
  rfl

/-- Identity retyping of a tuple retains all its original argument positions. -/
private theorem assignment_mapSorts_identity {K : Type u} {X : K → Type u}
    {Γ : List K} (xs : Assignment X Γ) :
    ((List.map_id Γ) ▸ xs.mapSorts id) = xs := by
  have h : xs.mapSorts id = ((List.map_id Γ).symm ▸ xs) := by
    apply Assignment.ext_mapSorts id
    intro s i
    rw [Assignment.mapSorts_apply]
    have hi := congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext K Γ) s) i
    rw [hi]
    exact (cast_assignment_apply (List.map_id Γ).symm xs i).symm
  have cancel : ∀ {Γ Δ : List K} (e : Γ = Δ) (ys : Assignment X Δ),
      (e ▸ (e.symm ▸ ys)) = ys := by
    intro Γ Δ e ys
    cases e
    rfl
  exact (congrArg (fun ys : Assignment X (Γ.map id) => List.map_id Γ ▸ ys) h).trans
    (cancel _ _)

/-- Two retypings retain the ordered tuple after the canonical list-map
identification; repeated sorts retain their separate variable positions. -/
private theorem assignment_mapSorts_comp {K L M : Type u} (f : K → L) (g : L → M)
    {X : M → Type u} {Γ : List K} (xs : Assignment (X ∘ (g ∘ f)) Γ) :
    (xs.mapSorts f).mapSorts g = ((List.map_map (g := g) (f := f) (l := Γ)).symm ▸
      xs.mapSorts (g ∘ f)) := by
  have forward : (List.map_map (g := g) (f := f) (l := Γ) ▸
      (xs.mapSorts f).mapSorts g) = xs.mapSorts (g ∘ f) := by
    apply Assignment.ext_mapSorts (g ∘ f)
    intro s i
    rw [← Renaming.castContext_mapSorts_twice f g i, cast_assignment_apply]
    rw [Assignment.mapSorts_apply, Assignment.mapSorts_apply,
      Renaming.castContext_mapSorts_twice, Assignment.mapSorts_apply]
  have cancel : ∀ {Γ Δ : List M} (e : Γ = Δ) (ys : Assignment X Γ),
      (e.symm ▸ (e ▸ ys)) = ys := by
    intro Γ Δ e ys
    cases e
    rfl
  exact (cancel _ _).symm.trans
    (congrArg (fun ys : Assignment X (Γ.map (g ∘ f)) =>
      (List.map_map (g := g) (f := f) (l := Γ)).symm ▸ ys) forward)

/-- Arity transport of a primitive function uses the actual ordered tuple and
result cast. This auxiliary operation factors the Part I reduct formulas. -/
private def restrict_primitive {K L : Type u} (f : K → L) (X : L → Type u)
    (a : Arity K) (b : Arity L)
    (h : (⟨a.inputs.map f, f a.output⟩ : Arity L) = b)
    (op : Assignment X b.inputs → X b.output)
    (xs : Assignment (X ∘ f) a.inputs) : X (f a.output) :=
  cast (congrArg (fun c => X c.output) h.symm)
    (op (congrArg Arity.inputs h ▸ xs.mapSorts f))

/-- Successive actual primitive restrictions agree with composite names.
The proof eliminates both arity equalities before comparing ordered tuples. -/
private theorem restrict_primitive_comp {K L M : Type u} (f : K → L) (g : L → M)
    (X : M → Type u) (a : Arity K) (b : Arity L) (c : Arity M)
    (h : (⟨a.inputs.map f, f a.output⟩ : Arity L) = b)
    (k : (⟨b.inputs.map g, g b.output⟩ : Arity M) = c)
    (hk : (⟨a.inputs.map (g ∘ f), g (f a.output)⟩ : Arity M) = c)
    (op : Assignment X c.inputs → X c.output)
    (xs : Assignment (X ∘ (g ∘ f)) a.inputs) :
    restrict_primitive f (X ∘ g) a b h (restrict_primitive g X b c k op) xs =
      restrict_primitive (g ∘ f) X a c hk op xs := by
  cases h
  cases k
  change op ((xs.mapSorts f).mapSorts g) =
    op ((List.map_map (g := g) (f := f) (l := a.inputs)).symm ▸ xs.mapSorts (g ∘ f))
  exact congrArg op (assignment_mapSorts_comp f g xs)


open MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {R R' : Type u} [CommRing R] [CommRing R'] {S T : Signature.{u}}
  [IsEmpty T.Rel] [IsEmpty T.Partial] {rank : T.SortType → ℕ}

/-- The actual closed-signature reduct along identity names keeps every
carrier and primitive, by identity transport of the full argument tuple. -/
theorem SignatureNames_restrict_identity {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] (A : Structure sig) :
    (SignatureNames.identity sig).restrict A = A := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext op xs
    rw [SignatureNames.restrict_total_apply]
    change A.total op ((List.map_id (sig.totalArity op).inputs) ▸ xs.mapSorts id) = A.total op xs
    rw [assignment_mapSorts_identity]
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs
    rw [SignatureNames.restrict_quantity_apply]
    change A.quantity q ((List.map_id (sig.quantityArity q).inputs) ▸ xs.mapSorts id) = A.quantity q xs
    rw [assignment_mapSorts_identity]

omit [IsEmpty T.Rel] [IsEmpty T.Partial] in
/-- The actual closed-signature reduct preserves composition of typed names,
including all arity casts and repeated input positions. -/
theorem SignatureNames_restrict_comp {U : Signature.{u}}
    [IsEmpty S.Rel] [IsEmpty S.Partial]
    (f : SignatureNames S T) (g : SignatureNames T U) (A : Structure U) :
    f.restrict (g.restrict A) = (g.comp f).restrict A := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext op xs
    exact restrict_primitive_comp f.onSort g.onSort A.carrier _ _ _
      (f.totalArity op) (g.totalArity (f.onTotal op)) ((g.comp f).totalArity op)
      (A.total (g.onTotal (f.onTotal op))) xs
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext q xs
    exact restrict_primitive_comp f.onSort g.onSort A.carrier _ _ _
      (f.quantityArity q) (g.quantityArity (f.onQuantity q)) ((g.comp f).quantityArity q)
      (A.quantity (g.onQuantity (f.onQuantity q))) xs

/-- Natural restriction preserves identity names on the independent families. -/
theorem NaturalStructure.restrict_identity (A : NaturalStructure R T rank) :
    A.restrict (SignatureNames.identity T) = A := by
  apply (NaturalStructure.eq_iff_toStructure_eq _ _).mpr
  intro U inst alg
  rw [NaturalStructure.toStructure_restrict, SignatureNames_restrict_identity]

/-- Natural restriction preserves composite names using the definitionally
identical composite rank family. -/
theorem NaturalStructure.restrict_comp {U : Signature.{u}}
    [IsEmpty S.Rel] [IsEmpty S.Partial] [IsEmpty U.Rel] [IsEmpty U.Partial]
    {r : U.SortType → ℕ} (A : NaturalStructure R U r)
    (f : SignatureNames S T) (g : SignatureNames T U) :
    (A.restrict g).restrict f = A.restrict (g.comp f) := by
  apply (NaturalStructure.eq_iff_toStructure_eq _ _).mpr
  intro V inst alg
  rw [NaturalStructure.toStructure_restrict, NaturalStructure.toStructure_restrict,
    NaturalStructure.toStructure_restrict, SignatureNames_restrict_comp]

/-- API for actual restriction: scalar restriction of the original semantic
families commutes with restriction to the selected typed primitive names. -/
theorem NaturalStructure.restrict_baseChange (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (f : R →+* R') :
    (A.restrict names).baseChange f = (A.baseChange f).restrict names := by
  apply NaturalStructure.ext
  · funext op
    apply NaturalMap.ext
    intro U inst alg
    funext x j
    rfl
  · funext q
    apply NaturalMap.ext
    intro U inst alg
    funext x j
    rfl

/-- Generic extraction transports the coefficients of the actual named reduct. -/
theorem NaturalStructure.coefficients_restrict_baseChange (A : NaturalStructure R T rank)
    (names : SignatureNames S T) (f : R →+* R') :
    ((A.baseChange f).restrict names).coefficients = (A.restrict names).coefficients.map f := by
  rw [← NaturalStructure.restrict_baseChange, NaturalStructure.coefficients_baseChange]

variable {fixedRank : S.SortType → ℕ}
  (names : SignatureNames S T) (same : ∀ s, rank (names.onSort s) = fixedRank s)
  (A : NaturalStructure R T rank) (D : NaturalStructure R S fixedRank)

/-- The normalized reduct uses the identical full rank-family equality before
and after arbitrary coefficient change. -/
theorem NaturalStructure.restrict_changeRank_baseChange (f : R →+* R') :
    ((A.restrict names).changeRank (funext same)).baseChange f =
      ((A.baseChange f).restrict names).changeRank (funext same) := by
  rw [NaturalStructure.changeRank_baseChange, NaturalStructure.restrict_baseChange]

/-- Every total fixed-data polynomial is transported by the coefficient map;
the original typed input positions and fixed output coordinate are unchanged. -/
theorem fixedTotalResidual_baseChange (f : R →+* R') (op : S.Total)
    (j : Fin (fixedRank (S.totalArity op).output)) :
    fixedTotalResidual names same (A.baseChange f) (D.baseChange f) op j =
      MvPolynomial.map f (fixedTotalResidual names same A D op j) := by
  rw [fixedTotalResidual, ← NaturalStructure.restrict_changeRank_baseChange (same := same),
    NaturalStructure.coefficients_baseChange, NaturalStructure.coefficients_baseChange]
  exact (map_sub (MvPolynomial.map f) _ _).symm

/-- Every quantity fixed-data residual has the same arbitrary coefficient
transport, with its full typed arity retained. -/
theorem fixedQuantityResidual_baseChange (f : R →+* R') (q : S.Quantity)
    (j : Fin (fixedRank (S.quantityArity q).output)) :
    fixedQuantityResidual names same (A.baseChange f) (D.baseChange f) q j =
      MvPolynomial.map f (fixedQuantityResidual names same A D q j) := by
  rw [fixedQuantityResidual, ← NaturalStructure.restrict_changeRank_baseChange (same := same),
    NaturalStructure.coefficients_baseChange, NaturalStructure.coefficients_baseChange]
  exact (map_sub (MvPolynomial.map f) _ _).symm

/-- Each total residual coefficient is the image of its original coefficient. -/
theorem fixedTotalResidual_coeff_baseChange (f : R →+* R') (op : S.Total)
    (j : Fin (fixedRank (S.totalArity op).output))
    (ν : InputCoordinate fixedRank (S.totalArity op).inputs →₀ ℕ) :
    coeff ν (fixedTotalResidual names same (A.baseChange f) (D.baseChange f) op j) =
      f (coeff ν (fixedTotalResidual names same A D op j)) := by
  rw [fixedTotalResidual_baseChange, coeff_map]

/-- Each quantity residual coefficient is the image of its original coefficient. -/
theorem fixedQuantityResidual_coeff_baseChange (f : R →+* R') (q : S.Quantity)
    (j : Fin (fixedRank (S.quantityArity q).output))
    (ν : InputCoordinate fixedRank (S.quantityArity q).inputs →₀ ℕ) :
    coeff ν (fixedQuantityResidual names same (A.baseChange f) (D.baseChange f) q j) =
      f (coeff ν (fixedQuantityResidual names same A D q j)) := by
  rw [fixedQuantityResidual_baseChange, coeff_map]

/-- Proposition 7.9 API: every ring homomorphism preserves the vanishing of
all actual fixed-reduct coefficients, including noninjective coefficient maps. -/
theorem FixedPolynomialReduct.baseChange (h : FixedPolynomialReduct names same A D)
    (f : R →+* R') :
    FixedPolynomialReduct names same (A.baseChange f) (D.baseChange f) := by
  constructor
  · intro op j ν
    rw [fixedTotalResidual_coeff_baseChange, h.1 op j ν, map_zero]
  · intro q j ν
    rw [fixedQuantityResidual_coeff_baseChange, h.2 q j ν, map_zero]

end PolynomialRealizations
end SHIGURE
