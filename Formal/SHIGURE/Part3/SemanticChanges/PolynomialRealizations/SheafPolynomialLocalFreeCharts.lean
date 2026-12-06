import Formal.SHIGURE.Part2.Quotient.FrameLocalCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartBasisComparisons
import Formal.SHIGURE.Part1.NameOnlyModelReadout

/-! # Common actual free charts for finite families of polynomial carriers

## Implementation notes

Only the carrier-sort family is finite. The cover, base scheme, coefficient
rings and sets of test points may be arbitrary; rank zero and empty bases
are retained. Existing Part II local module frames are intersected finitely
and refined by the actual affine refinement. The original pulled models,
all interpreted changes and whole endpoint isomorphisms then consume the
already proved spectrum-chart equivalences without new polynomial certificates.
-/

universe u v w
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SHIGURE.SemanticChanges
open RealizationFamilies.Marked
open scoped Matrix

/-- Whole left inverse of an arbitrary equivalence is fixed before substituting any concrete comparison or model values. -/
private theorem polynomialEquiv_leftInverse {A B : Type*} (e : A ≃ B) :
    Function.LeftInverse e.symm e := e.left_inv

section FiniteCarriers
variable {X : Scheme.{u}} {J : Type u} [Finite J]
  (rank : J → ℕ) (E : J → X.Modules)
  (hE : ∀ s, IsFiniteLocallyFreeOfRank (E s) (rank s))

/-- Finitely many actual prescribed-rank module sheaves admit simultaneous
free frames on one common open neighborhood of each original base point. -/
theorem exists_simultaneous_module_frames
    (hE : ∀ s, IsFiniteLocallyFreeOfRank (E s) (rank s)) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (∀ s, freeModuleSheaf U.toScheme (rank s) ≅
      (Scheme.Modules.pullback U.ι).obj (E s)) := by
  classical
  have h := fun s => RealizationFamilies.Quotient.exists_module_frame (E s) (rank s) (hE s) x
  choose V f hf hx e using h
  letI (s : J) : IsOpenImmersion (f s) := hf s
  let U : X.Opens :=
    ⟨⋂ s, Set.range (f s), isOpen_iInter_of_finite (fun s => (f s).isOpenMap.isOpen_range)⟩
  refine ⟨U, Set.mem_iInter.mpr hx, ⟨fun s => ?_⟩⟩
  have hu : Set.range U.ι ⊆ Set.range (f s) := by
    rintro y ⟨z, rfl⟩
    exact Set.mem_iInter.mp z.property s
  let g : U.toScheme ⟶ V s := IsOpenImmersion.lift (f s) U.ι hu
  exact (freeModuleSheafPullbackIso g (rank s)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (e s).some ≪≫
    (Scheme.Modules.pullbackComp g (f s)).app (E s) ≪≫
    (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac (f s) U.ι hu)).app (E s)

/-- A chosen simultaneous free-frame neighborhood of each original point. -/
def finiteFamilyFrameOpen (x : X) : X.Opens :=
  (exists_simultaneous_module_frames rank E hE x).choose

/-- Every indexing point lies in its selected simultaneous frame neighborhood. -/
theorem mem_finiteFamilyFrameOpen (x : X) : x ∈ finiteFamilyFrameOpen rank E hE x :=
  (exists_simultaneous_module_frames rank E hE x).choose_spec.1

/-- The original simultaneous neighborhoods give an actual open cover,
with no finiteness or nonemptiness assumption on its set of members. -/
def finiteFamilyFrameCover : X.OpenCover :=
  X.openCoverOfIsOpenCover (finiteFamilyFrameOpen rank E hE) (by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem_finiteFamilyFrameOpen rank E hE x⟩)

/-- Each selected cover member has actual module-sheaf frames at all original sorts. -/
def finiteFamilyFrame (r : (finiteFamilyFrameCover rank E hE).I₀) (s : J) :
    freeModuleSheaf ((finiteFamilyFrameCover rank E hE).X r) (rank s) ≅
      (Scheme.Modules.pullback ((finiteFamilyFrameCover rank E hE).f r)).obj (E s) :=
  (exists_simultaneous_module_frames rank E hE r).choose_spec.2.some s

/-- Affine refinement gives a common cover by actual spectra, so existing
chart APIs can be applied over each original coefficient ring directly. -/
def finiteFamilyAffineFrameCover : X.AffineOpenCover :=
  (finiteFamilyFrameCover rank E hE).affineRefinement

/-- Original frames pull to the affine refinement through the actual free
sheaf and module-composition isomorphisms, retaining all named generators. -/
def finiteFamilyAffineFrame (r : (finiteFamilyAffineFrameCover rank E hE).I₀) (s : J) :
    freeModuleSheaf (Spec ((finiteFamilyAffineFrameCover rank E hE).X r)) (rank s) ≅
      (Scheme.Modules.pullback ((finiteFamilyAffineFrameCover rank E hE).f r)).obj (E s) := by
  let C := finiteFamilyFrameCover rank E hE
  let ref := (C).fromAffineRefinement
  let g := ref.h₀ r
  exact (freeModuleSheafPullbackIso g (rank s)).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (finiteFamilyFrame rank E hE (ref.s₀ r) s) ≪≫
    (Scheme.Modules.pullbackComp g ((C).f (ref.s₀ r))).app (E s) ≪≫
    (Scheme.Modules.pullbackCongr (ref.w₀ r)).app (E s)

end FiniteCarriers

section TwoEndpoints
variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [Finite S.signature.SortType] [Finite T.signature.SortType]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  (dA : PrimitiveDegreeBounds S.signature) (dB : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel X S m dA.toSheaf) (B : SheafPolynomialModel X T n dB.toSheaf)

omit [Finite S.signature.SortType] [Finite T.signature.SortType] in
/-- Source and target prescribed-rank proofs form one finite carrier family. -/
private theorem mixedCarrier_rank (s : S.signature.SortType ⊕ T.signature.SortType) :
    IsFiniteLocallyFreeOfRank ((Sum.elim A.str.carrier B.str.carrier) s) ((Sum.elim m n) s) := by
  cases s with
  | inl s => exact A.carrierRank s
  | inr t => exact B.carrierRank t

/-- Independent source and target models have one common affine free-frame
cover. No global trivialization or relation between their rank labels is assumed. -/
def polynomialMixedFrameCover : X.AffineOpenCover :=
  finiteFamilyAffineFrameCover (Sum.elim m n) (Sum.elim A.str.carrier B.str.carrier)
    (mixedCarrier_rank dA dB A B)

/-- The common cover carries actual source frames at every original source sort. -/
def polynomialMixedSourceFrame (r : (polynomialMixedFrameCover dA dB A B).I₀) (s) :
    freeModuleSheaf (Spec ((polynomialMixedFrameCover dA dB A B).X r)) (m s) ≅
      ((A.pullback ((polynomialMixedFrameCover dA dB A B).f r)).str.carrier s) :=
  finiteFamilyAffineFrame (Sum.elim m n) (Sum.elim A.str.carrier B.str.carrier)
    (mixedCarrier_rank dA dB A B) r (.inl s)

/-- The same cover carries all target frames, including repeated interpreted sorts. -/
def polynomialMixedTargetFrame (r : (polynomialMixedFrameCover dA dB A B).I₀) (t) :
    freeModuleSheaf (Spec ((polynomialMixedFrameCover dA dB A B).X r)) (n t) ≅
      ((B.pullback ((polynomialMixedFrameCover dA dB A B).f r)).str.carrier t) :=
  finiteFamilyAffineFrame (Sum.elim m n) (Sum.elim A.str.carrier B.str.carrier)
    (mixedCarrier_rank dA dB A B) r (.inr t)

local notation "C" => polynomialMixedFrameCover dA dB A B

/-- Every independent actual source model supplies its original lawful
natural model on each generated affine free chart, with no extra Law input. -/
def polynomialLocalSourceModel (r : (C).I₀) : NaturalModel ((C).X r) S m :=
  SheafPolynomialModel.toSpecNaturalModel dA (A.pullback ((C).f r))
    (polynomialMixedSourceFrame dA dB A B r)

/-- Every independent actual target model supplies its lawful natural
model on the very same chart, preserving its independent degree bounds. -/
def polynomialLocalTargetModel (r : (C).I₀) : NaturalModel ((C).X r) T n :=
  SheafPolynomialModel.toSpecNaturalModel dB (B.pullback ((C).f r))
    (polynomialMixedTargetFrame dA dB A B r)

/-- All actual changes between the two pulled models and all independent
natural linear changes correspond on each generated chart in both whole directions. -/
def polynomialLocalChangeEquiv (i : Interpretation S T) (r : (C).I₀) :
    SheafPolynomialChange i (A.pullback ((C).f r)) (B.pullback ((C).f r)) ≃
      NaturalLinearPrimitiveChange i (polynomialLocalSourceModel dA dB A B r)
        (polynomialLocalTargetModel dA dB A B r) :=
  specFreeChartChangeEquiv dA dB (A.pullback ((C).f r)) (B.pullback ((C).f r))
    (polynomialMixedSourceFrame dA dB A B r) (polynomialMixedTargetFrame dA dB A B r) i

/-- An arbitrary noninvertible global interpreted change has an actual
chart presentation on every member of the generated simultaneous cover. -/
def polynomialLocalChange {i : Interpretation S T} (H : SheafPolynomialChange i A B) (r : (C).I₀) :
    NaturalLinearPrimitiveChange i (polynomialLocalSourceModel dA dB A B r)
      (polynomialLocalTargetModel dA dB A B r) :=
  polynomialLocalChangeEquiv dA dB A B i r (H.pullback ((C).f r))

/-- The chart inverse returns the entire original pulled change, including
all translated primitive graphs and every rectangular state component. -/
theorem polynomialLocalChange_recovers {i : Interpretation S T}
    (H : SheafPolynomialChange i A B) (r : (C).I₀) :
    (polynomialLocalChangeEquiv dA dB A B i r).symm (polynomialLocalChange dA dB A B H r) =
      H.pullback ((C).f r) := by
  let e := polynomialLocalChangeEquiv dA dB A B i r
  let x := H.pullback ((C).f r)
  have recovery : e.symm (e x) = x := polynomialEquiv_leftInverse e x
  dsimp only [e, x, polynomialLocalChange] at recovery ⊢
  exact recovery

/-- Whole chart recovery reads the actual original global sheaf map on
every member of the common cover, without invertibility or injectivity assumptions. -/
theorem polynomialLocalChange_onSort {i : Interpretation S T}
    (H : SheafPolynomialChange i A B) (r : (C).I₀) (s) :
    ((polynomialLocalChangeEquiv dA dB A B i r).symm
      (polynomialLocalChange dA dB A B H r)).onSort s =
        (Scheme.Modules.pullback ((C).f r)).map (H.onSort s) :=
  congrFun (congrArg SheafPolynomialChange.onSort (polynomialLocalChange_recovers dA dB A B H r)) s

end TwoEndpoints

/-- Extract and reconstruct an abstract actual spectrum model using the
existing chart inverse. The coefficient ring is kept as a category object,
so specializing to a chosen affine cover does not re-infer its ring coercions. -/
def polynomialFramedModelReconstruction {R : CommRingCat.{u}}
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel (Spec R) (equationTheory equations) rank d.toSheaf)
    (frame : ∀ s, freeModuleSheaf (Spec R) (rank s) ≅ A.str.carrier s) :
    SheafPolynomialModel (Spec R) (equationTheory equations) rank d.toSheaf :=
  NaturalModel.toSpecSheafOnCarriers rank equations
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations)
      (rank := rank) d A frame) d
    (SheafPolynomialModel.toSpecNaturalModel_bounded (R := R) (T := equationTheory equations)
      (rank := rank) d A frame) A.str.carrier frame

/-- The public native reconstruction retains the whole original framed
model, by the existing complete spectrum-chart roundtrip. -/
theorem polynomialFramedModelReconstruction_eq {R : CommRingCat.{u}}
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel (Spec R) (equationTheory equations) rank d.toSheaf)
    (frame : ∀ s, freeModuleSheaf (Spec R) (rank s) ≅ A.str.carrier s) :
    polynomialFramedModelReconstruction equations rank d A frame = A :=
  SheafPolynomialModel.specFreeChart_roundtrip rank equations d A frame

section EquationalModels
variable {X : Scheme.{u}} {sigS sigT : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  [Finite sigS.SortType] [Finite sigT.SortType] {IS IT : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  {m : sigS.SortType → ℕ} {n : sigT.SortType → ℕ}
  (dA : PrimitiveDegreeBounds sigS) (dB : PrimitiveDegreeBounds sigT)
  (A : SheafPolynomialModel X (equationTheory ES) m dA.toSheaf)
  (B : SheafPolynomialModel X (equationTheory ET) n dB.toSheaf)

local notation "C" => polynomialMixedFrameCover (X := X) (S := equationTheory ES)
  (T := equationTheory ET) (m := m) (n := n) dA dB A B

/-- The generated source chart reconstructs the whole original pulled
equational model on every test, preserving all primitives, Laws and degree bounds. -/
theorem polynomialLocalSourceModel_recovers (r : (C).I₀) :
    polynomialFramedModelReconstruction (R := (C).X r) (sig := sigS) (I := IS) ES m dA
      (SheafPolynomialModel.pullback (X := X) (Y := Spec ((C).X r))
        (T := equationTheory ES) (n := m) (d := dA.toSheaf) ((C).f r) A) (polynomialMixedSourceFrame (X := X) (S := equationTheory ES) (T := equationTheory ET)
      (m := m) (n := n) dA dB A B r) = SheafPolynomialModel.pullback (X := X) (Y := Spec ((C).X r))
        (T := equationTheory ES) (n := m) (d := dA.toSheaf) ((C).f r) A :=
  polynomialFramedModelReconstruction_eq (R := (C).X r) (sig := sigS) (I := IS) ES m dA
    (SheafPolynomialModel.pullback (X := X) (Y := Spec ((C).X r))
        (T := equationTheory ES) (n := m) (d := dA.toSheaf) ((C).f r) A) (polynomialMixedSourceFrame (X := X) (S := equationTheory ES) (T := equationTheory ET)
      (m := m) (n := n) dA dB A B r)

/-- The target reconstruction is on the very same common affine cover
and recovers its independently prescribed actual equational model as a whole. -/
theorem polynomialLocalTargetModel_recovers (r : (C).I₀) :
    polynomialFramedModelReconstruction (R := (C).X r) (sig := sigT) (I := IT) ET n dB
      (SheafPolynomialModel.pullback (X := X) (Y := Spec ((C).X r))
        (T := equationTheory ET) (n := n) (d := dB.toSheaf) ((C).f r) B) (polynomialMixedTargetFrame (X := X) (S := equationTheory ES) (T := equationTheory ET)
      (m := m) (n := n) dA dB A B r) = SheafPolynomialModel.pullback (X := X) (Y := Spec ((C).X r))
        (T := equationTheory ET) (n := n) (d := dB.toSheaf) ((C).f r) B :=
  polynomialFramedModelReconstruction_eq (R := (C).X r) (sig := sigT) (I := IT) ET n dB
    (SheafPolynomialModel.pullback (X := X) (Y := Spec ((C).X r))
        (T := equationTheory ET) (n := n) (d := dB.toSheaf) ((C).f r) B) (polynomialMixedTargetFrame (X := X) (S := equationTheory ES) (T := equationTheory ET)
      (m := m) (n := n) dA dB A B r)

end EquationalModels

section ComparisonFrames
variable {X : Scheme.{u}} {S₀ T₀ S₁ T₁ U : Theory.{u}}
    [IsEmpty S₀.signature.Rel] [IsEmpty S₀.signature.Partial]
    [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
    [IsEmpty S₁.signature.Rel] [IsEmpty S₁.signature.Partial]
    [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    [Finite S₀.signature.SortType] [Finite T₀.signature.SortType]
    [Finite S₁.signature.SortType] [Finite T₁.signature.SortType] [Finite U.signature.SortType]
    {m₀ : S₀.signature.SortType → ℕ} {n₀ : T₀.signature.SortType → ℕ}
    {m₁ : S₁.signature.SortType → ℕ} {n₁ : T₁.signature.SortType → ℕ} {ρ : U.signature.SortType → ℕ}
    {dA₀ : SheafPolynomialDegreeBounds S₀.signature} {dB₀ : SheafPolynomialDegreeBounds T₀.signature}
    {dA₁ : SheafPolynomialDegreeBounds S₁.signature} {dB₁ : SheafPolynomialDegreeBounds T₁.signature}
    {dF : SheafPolynomialDegreeBounds U.signature}
    (A₀ : SheafPolynomialModel X S₀ m₀ dA₀) (B₀ : SheafPolynomialModel X T₀ n₀ dB₀)
    (A₁ : SheafPolynomialModel X S₁ m₁ dA₁) (B₁ : SheafPolynomialModel X T₁ n₁ dB₁)
    (F : SheafPolynomialModel X U ρ dF)

omit [Finite S₀.signature.SortType] [Finite T₀.signature.SortType]
  [Finite S₁.signature.SortType] [Finite T₁.signature.SortType] [Finite U.signature.SortType] in
/-- Four independent endpoint carrier families and the original shared model retain their independently supplied ranks in one finite family. -/
private theorem polynomialComparisonCarrier_rank
    (s : ((S₀.signature.SortType ⊕ T₀.signature.SortType) ⊕
      (S₁.signature.SortType ⊕ T₁.signature.SortType)) ⊕ U.signature.SortType) :
    IsFiniteLocallyFreeOfRank
      ((Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
        (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier) s)
      ((Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ) s) := by
  rcases s with ((s | t) | (s | t)) | u
  · exact A₀.carrierRank s
  · exact B₀.carrierRank t
  · exact A₁.carrierRank s
  · exact B₁.carrierRank t
  · exact F.carrierRank u

/-- All four actual endpoints and the independently supplied shared model have one common actual affine free-frame cover, with no equality of their rank labels. -/
def polynomialComparisonFixedFrameCover : X.AffineOpenCover :=
  finiteFamilyAffineFrameCover
    (Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ)
    (Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
      (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier)
    (polynomialComparisonCarrier_rank A₀ B₀ A₁ B₁ F)

local notation "C₄" => polynomialComparisonFixedFrameCover (X := X) (S₀ := S₀) (T₀ := T₀)
  (S₁ := S₁) (T₁ := T₁) (U := U) (m₀ := m₀) (n₀ := n₀) (m₁ := m₁) (n₁ := n₁) (ρ := ρ) A₀ B₀ A₁ B₁ F

/-- The common cover retains the original source carrier frames at every original sort. -/
def polynomialComparisonSourceFrame (r : (C₄).I₀) (s) :
    freeModuleSheaf (Spec ((C₄).X r)) (m₀ s) ≅
      ((A₀.pullback ((C₄).f r)).str.carrier s) :=
  finiteFamilyAffineFrame
    (Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ)
    (Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
      (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier)
    (polynomialComparisonCarrier_rank A₀ B₀ A₁ B₁ F) r (.inl (.inl (.inl s)))

/-- The common cover retains the original target carrier frames at every original sort. -/
def polynomialComparisonTargetFrame (r : (C₄).I₀) (s) :
    freeModuleSheaf (Spec ((C₄).X r)) (n₀ s) ≅
      ((B₀.pullback ((C₄).f r)).str.carrier s) :=
  finiteFamilyAffineFrame
    (Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ)
    (Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
      (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier)
    (polynomialComparisonCarrier_rank A₀ B₀ A₁ B₁ F) r (.inl (.inl (.inr s)))

/-- The common cover retains the original sourceprime carrier frames at every original sort. -/
def polynomialComparisonSourcePrimeFrame (r : (C₄).I₀) (s) :
    freeModuleSheaf (Spec ((C₄).X r)) (m₁ s) ≅
      ((A₁.pullback ((C₄).f r)).str.carrier s) :=
  finiteFamilyAffineFrame
    (Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ)
    (Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
      (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier)
    (polynomialComparisonCarrier_rank A₀ B₀ A₁ B₁ F) r (.inl (.inr (.inl s)))

/-- The common cover retains the original targetprime carrier frames at every original sort. -/
def polynomialComparisonTargetPrimeFrame (r : (C₄).I₀) (s) :
    freeModuleSheaf (Spec ((C₄).X r)) (n₁ s) ≅
      ((B₁.pullback ((C₄).f r)).str.carrier s) :=
  finiteFamilyAffineFrame
    (Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ)
    (Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
      (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier)
    (polynomialComparisonCarrier_rank A₀ B₀ A₁ B₁ F) r (.inl (.inr (.inr s)))

/-- The common cover retains the original shared carrier frames at every original sort. -/
def polynomialComparisonSharedFrame (r : (C₄).I₀) (s) :
    freeModuleSheaf (Spec ((C₄).X r)) (ρ s) ≅
      ((F.pullback ((C₄).f r)).str.carrier s) :=
  finiteFamilyAffineFrame
    (Sum.elim (Sum.elim (Sum.elim m₀ n₀) (Sum.elim m₁ n₁)) ρ)
    (Sum.elim (Sum.elim (Sum.elim A₀.str.carrier B₀.str.carrier)
      (Sum.elim A₁.str.carrier B₁.str.carrier)) F.str.carrier)
    (polynomialComparisonCarrier_rank A₀ B₀ A₁ B₁ F) r (.inr s)

end ComparisonFrames

/-- Extend a dependent family along the original inclusion, retaining the original independent fallback off its image. -/
private def polynomialDependentExtend {J K : Type u} {P : K → Type u}
    (f : J → K) (g : ∀ j, P (f j)) (fallback : ∀ k, P k) (k : K) : P k := by
  classical
  exact if h : ∃ j, f j = k then cast (congrArg P (Classical.choose_spec h)) (g (Classical.choose h)) else fallback k

/-- Injectivity of the original inclusion recovers each supplied dependent component exactly. -/
private theorem polynomialDependentExtend_apply {J K : Type u} {P : K → Type u}
    (f : J → K) (injective : Function.Injective f) (g : ∀ j, P (f j)) (fallback : ∀ k, P k) (j : J) :
    polynomialDependentExtend f g fallback (f j) = g j := by
  classical
  let h : ∃ k, f k = f j := ⟨j, rfl⟩
  rw [polynomialDependentExtend, dif_pos h]
  have chosen : Classical.choose h = j := injective (Classical.choose_spec h)
  exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq g chosen))

/-- Choose each endpoint shared frame by the single original fixed-model frame followed by its actual whole reduct mark. Rank identifications are supplied only by the chosen GL schema. -/
def polynomialMarkedFrame {X : Scheme.{u}} {K S : Signature.{u}}
    (names : Subsignature K S) (rank : S.SortType → ℕ) (ρ : K.SortType → ℕ)
    (ranks : ∀ s, rank (names.val.onSort s) = ρ s)
    (E : S.SortType → X.Modules) (F : K.SortType → X.Modules)
    (mark : ∀ s, F s ≅ E (names.val.onSort s))
    (fixedFrame : ∀ s, freeModuleSheaf X (ρ s) ≅ F s)
    (fallback : ∀ t, freeModuleSheaf X (rank t) ≅ E t) :
    ∀ t, freeModuleSheaf X (rank t) ≅ E t :=
  polynomialDependentExtend names.val.onSort
    (fun s => eqToIso (congrArg (freeModuleSheaf X) (ranks s)) ≪≫ fixedFrame s ≪≫ mark s) fallback

/-- Every named shared frame is the actual prescribed rank cast, shared frame and original fixed-reduct mark, with no inferred equality of rank labels. -/
theorem polynomialMarkedFrame_named {X : Scheme.{u}} {K S : Signature.{u}}
    (names : Subsignature K S) (rank : S.SortType → ℕ) (ρ : K.SortType → ℕ)
    (ranks : ∀ s, rank (names.val.onSort s) = ρ s)
    (E : S.SortType → X.Modules) (F : K.SortType → X.Modules)
    (mark : ∀ s, F s ≅ E (names.val.onSort s))
    (fixedFrame : ∀ s, freeModuleSheaf X (ρ s) ≅ F s)
    (fallback : ∀ t, freeModuleSheaf X (rank t) ≅ E t) (s : K.SortType) :
    polynomialMarkedFrame names rank ρ ranks E F mark fixedFrame fallback (names.val.onSort s) =
      eqToIso (congrArg (freeModuleSheaf X) (ranks s)) ≪≫ fixedFrame s ≪≫ mark s :=
  polynomialDependentExtend_apply names.val.onSort names.property.1 _ _ s

/-- Mapping an original assignment by canonical carrier casts is its original dependent equality transport. -/
private theorem polynomialAssignment_map_cast {J : Type u} {P Q : J → Type u}
    (same : P = Q) (Γ : List J) (xs : Assignment P Γ) :
    xs.map (fun s x => cast (congrFun same s) x) = cast (congrArg (fun Y => Assignment Y Γ) same) xs := by
  cases same
  rfl

/-- An actual structure isomorphism whose original components are the prescribed carrier casts gives equality of the entire structures, including every primitive and Law reading. -/
private theorem polynomialStructure_eq_of_canonicalIso {sig : Signature.{u}} {A B : Structure sig}
    (e : A ≅ B) (carriers : A.carrier = B.carrier)
    (readout : ∀ s x, e.hom.onSort s x = cast (congrFun carriers s) x) : A = B := by
  apply Structure.eq_of_formula_holds_iff carriers
  intro Γ p xs
  have functions : e.hom.onSort = fun s x => cast (congrFun carriers s) x :=
    funext (fun s => funext (readout s))
  have tuple : xs.map e.hom.onSort = cast (congrArg (fun Y => Assignment Y Γ) carriers) xs := by
    rw [functions]
    exact polynomialAssignment_map_cast carriers Γ xs
  constructor
  · intro h
    exact tuple ▸ e.hom.holds_map p xs h
  · intro h
    have back := e.inv.holds_map p (xs.map e.hom.onSort) (tuple.symm ▸ h)
    simpa only [Structure.assignment_hom_inv e] using back


/-- The native free-sheaf rank cast acts by the original finite-index cast on every coefficient algebra, including rank zero and the zero ring. -/
private theorem polynomialRankCast_mulVec {X : Scheme.{u}} (m n : ℕ) (same : n = m)
    (U : Type u) [CommRing U] [Algebra Γ(X, ⊤) U] (x : Fin m → U) :
    (freeSheafLinearMapMatrixEquiv X m n
        (eqToIso (congrArg (freeModuleSheaf X) same)).inv).map (algebraMap Γ(X, ⊤) U) *ᵥ x =
      fun j => x (Fin.cast same j) := by
  cases same
  rw [eqToIso_refl, Iso.refl_inv]
  have identityMatrix : freeSheafLinearMapMatrixEquiv X m m (𝟙 (freeModuleSheaf X m)) = 1 :=
    freeSheafLinearMapMatrix_id X m
  rw [identityMatrix]
  simp

/-- The computed shared frame reads the original whole fixed-reduct mark by precisely the rank cast prescribed by the chosen schema. -/
theorem polynomialMarkedFrame_point {X : Scheme.{u}} [IsAffine X] {K S : Signature.{u}}
    (names : Subsignature K S) (rank : S.SortType → ℕ) (ρ : K.SortType → ℕ)
    (ranks : ∀ s, rank (names.val.onSort s) = ρ s)
    (E : S.SortType → X.Modules) (F : K.SortType → X.Modules)
    (mark : ∀ s, F s ≅ E (names.val.onSort s))
    (fixedFrame : ∀ s, freeModuleSheaf X (ρ s) ≅ F s)
    (fallback : ∀ t, freeModuleSheaf X (rank t) ≅ E t)
    (U : Type u) [CommRing U] [Algebra Γ(X, ⊤) U] (s : K.SortType)
    (x : ModulePoint (F s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ U)) :
    freeChartCarrierPointEquiv rank E
        (polynomialMarkedFrame names rank ρ ranks E F mark fixedFrame fallback) U (names.val.onSort s)
        (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top X⟩ U)).map (mark s).hom) =
      fun j => freeChartCarrierPointEquiv ρ F fixedFrame U s x (Fin.cast (ranks s) j) := by
  have matrix : freeChartLinearMapMatrixEquiv (fixedFrame s)
      (polynomialMarkedFrame names rank ρ ranks E F mark fixedFrame fallback (names.val.onSort s)) (mark s).hom =
        freeSheafLinearMapMatrixEquiv X (ρ s) (rank (names.val.onSort s))
          (eqToIso (congrArg (freeModuleSheaf X) (ranks s))).inv := by
    rw [polynomialMarkedFrame_named, freeChartLinearMapMatrixEquiv_apply]
    apply congrArg (freeSheafLinearMapMatrixEquiv X (ρ s) (rank (names.val.onSort s)))
    simp only [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]
  have point := freeChartLinearMapMatrix_point (X := X) (sig := K) (tau := S)
    ρ rank F E fixedFrame (polynomialMarkedFrame names rank ρ ranks E F mark fixedFrame fallback)
    s (names.val.onSort s) (mark s).hom U x
  rw [matrix] at point
  exact point.trans (polynomialRankCast_mulVec (ρ s) (rank (names.val.onSort s)) (ranks s) U
    (freeChartCarrierPointEquiv ρ F fixedFrame U s x))

/-- A prescribed rank equality transports a whole coordinate function by the original finite-index cast. -/
private theorem polynomialCast_finFunction {m n : ℕ} (same : n = m) {U : Type u} (x : Fin m → U) :
    cast (congrArg (fun k => Fin k → U) same.symm) x = fun j => x (Fin.cast same j) := by
  cases same
  rfl


/-- Every actual structure equality acts on the original carriers by the canonical equality cast. -/
private theorem polynomialStructure_eqToHom_apply {sig : Signature.{u}} {A B : Structure sig}
    (same : A = B) (s : sig.SortType) (x : A.carrier s) :
    (eqToHom same).onSort s x = cast (congrArg (fun M : Structure sig => M.carrier s) same) x := by
  cases same
  rfl

/-- The inverse of the whole native structure chart recovers each original actual point. -/
private theorem polynomialStructureIso_inv_hom_apply {sig : Signature.{u}} {A B : Structure sig}
    (e : A ≅ B) (s : sig.SortType) (x : A.carrier s) :
    e.inv.onSort s (e.hom.onSort s x) = x := by
  have h := congrArg (fun f : StructureMap A A => f.onSort s x) e.hom_inv_id
  simpa only [Structure.comp_apply, Structure.id_apply] using h

/-- Canonical carrier casts in an actual native primitive map recover the whole structure in a total polynomial signature. -/
private theorem polynomialStructure_eq_of_canonicalMap {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] {A B : Structure sig}
    (f : StructureMap A B) (carriers : A.carrier = B.carrier)
    (readout : ∀ s x, f.onSort s x = cast (congrFun carriers s) x) : A = B := by
  let e := f.iso_of_bijective_reflects (fun s => by
    have functions : f.onSort s = fun x => cast (congrFun carriers s) x := funext (readout s)
    rw [functions]
    exact (Equiv.cast (congrFun carriers s)).bijective)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)
  exact polynomialStructure_eq_of_canonicalIso e carriers readout

/-- The original closed inclusion excludes relations from the shared vocabulary; this factory adds no independent premise. -/
private theorem polynomialNamedRelIsEmpty {K L : Signature.{u}} [IsEmpty L.Rel]
    (names : Subsignature K L) : IsEmpty K.Rel :=
  ⟨fun r => isEmptyElim (names.val.onRel r)⟩

/-- The same original closed inclusion excludes partial operations from the shared vocabulary. -/
private theorem polynomialNamedPartialIsEmpty {K L : Signature.{u}} [IsEmpty L.Partial]
    (names : Subsignature K L) : IsEmpty K.Partial :=
  ⟨fun p => isEmptyElim (names.val.onPartial p)⟩


/-- Abstract chart conjugation composes whole primitive maps before any concrete model or scalar-normalization endpoints are substituted. -/
private def polynomialNamedChartMap {K S : Signature.{u}} (names : SignatureNames K S)
    {F F' N : Structure K} {A A' : Structure S}
    (eF : F ≅ F') (eA : A ≅ A') (mark : StructureMap F N)
    (named : N = names.restrict A) : StructureMap F' (names.restrict A') :=
  eF.inv ≫ mark ≫ eqToHom named ≫ Copying.restrictNativeMap names eA.hom

/-- The abstract named chart conjugation retains each independently supplied native point action. -/
private theorem polynomialNamedChartMap_apply {K S : Signature.{u}} (names : SignatureNames K S)
    {F F' N : Structure K} {A A' : Structure S}
    (eF : F ≅ F') (eA : A ≅ A') (mark : StructureMap F N)
    (named : N = names.restrict A) (s : K.SortType) (x : F'.carrier s) :
    (polynomialNamedChartMap names eF eA mark named).onSort s x =
      eA.hom.onSort (names.onSort s)
        ((eqToHom named).onSort s (mark.onSort s (eF.inv.onSort s x))) := rfl

/-- The abstract named chart map cancels the entire source chart inverse before any concrete model or point representation is substituted. -/
private theorem polynomialNamedChartMap_hom_apply {K S : Signature.{u}} (names : SignatureNames K S)
    {F F' N : Structure K} {A A' : Structure S}
    (eF : F ≅ F') (eA : A ≅ A') (mark : StructureMap F N)
    (named : N = names.restrict A) (s : K.SortType) (x : F.carrier s) :
    (polynomialNamedChartMap names eF eA mark named).onSort s (eF.hom.onSort s x) =
      eA.hom.onSort (names.onSort s) ((eqToHom named).onSort s (mark.onSort s x)) := by
  rw [polynomialNamedChartMap_apply, polynomialStructureIso_inv_hom_apply]


/-- Abstract native chart conjugation reads arbitrary supplied coordinate maps and the original actual named map without inspecting their concrete structure presentations. -/
private theorem polynomialNamedChartMap_coordinates {K S : Signature.{u}} (names : SignatureNames K S)
    {F F' N : Structure K} {A A' : Structure S}
    (eF : F ≅ F') (eA : A ≅ A') (mark : StructureMap F N) (named : N = names.restrict A)
    (source : ∀ s, F.carrier s → F'.carrier s) (target : ∀ t, A.carrier t → A'.carrier t)
    (raw : ∀ s, F.carrier s → A.carrier (names.onSort s))
    (sourcePoint : ∀ s x, eF.hom.onSort s x = source s x)
    (targetPoint : ∀ t x, eA.hom.onSort t x = target t x)
    (rawPoint : ∀ s x, (eqToHom named).onSort s (mark.onSort s x) = raw s x)
    (s : K.SortType) (x : F.carrier s) :
    (polynomialNamedChartMap names eF eA mark named).onSort s (source s x) =
      target (names.onSort s) (raw s x) := by
  rw [← sourcePoint, polynomialNamedChartMap_hom_apply, targetPoint, rawPoint]

/-- Coordinate surjectivity and the original actual point readouts recover precisely the whole finite-rank cast of every coordinate function. -/
private theorem polynomialCoordinateMap_cast {P : Type u} {m n : ℕ} {U : Type u}
    (same : n = m) (coordinate : P ≃ (Fin m → U))
    (f : (Fin m → U) → (Fin n → U)) (g : P → (Fin n → U))
    (mapPoint : ∀ x, f (coordinate x) = g x)
    (framePoint : ∀ x, g x = fun j => coordinate x (Fin.cast same j)) :
    ∀ z, f z = cast (congrArg (fun k => Fin k → U) same.symm) z := by
  intro z
  obtain ⟨x, rfl⟩ := coordinate.surjective z
  exact (mapPoint x).trans ((framePoint x).trans (polynomialCast_finFunction same (coordinate x)).symm)

/-- The established model and structure projection equalities identify scalar-normalized extraction without an intermediate cast of native structures. -/
private theorem polynomialSpecChart_val_baseChange {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds T.signature) (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (frame : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A frame).val =
      (A.str.toChartNaturalStructure rank d A.bounded frame).baseChange
        (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom :=
  (SheafPolynomialModel.toSpecNaturalModel_val (R := R) (T := T) (rank := rank) d A frame).trans
    (congrArg (fun C : NaturalStructure Γ(Spec (.of R), ⊤) T.signature rank =>
      C.baseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom)
      (SheafPolynomialModel.toChartNaturalModel_val (X := Spec (.of R)) (T := T) (rank := rank) d A frame))

/-- Whole equality of independent primitive structures transports the existing fixed-reduct coefficient predicate before concrete extracted values are substituted. -/
private theorem polynomialFixedReduct_eq_transport {R : Type u} [CommRing R]
    {K S : Signature.{u}} [IsEmpty S.Rel] [IsEmpty S.Partial]
    {rank : S.SortType → ℕ} {ρ : K.SortType → ℕ}
    (names : SignatureNames K S) (ranks : ∀ s, rank (names.onSort s) = ρ s)
    {A A' : NaturalStructure R S rank} {F F' : NaturalStructure R K ρ}
    (source : A = A') (fixed : F = F') (preserves : FixedPolynomialReduct names ranks A' F') :
    FixedPolynomialReduct names ranks A F := by
  cases source
  cases fixed
  exact preserves

/-- The existing coefficient fixedness equivalence and its ring transport carry whole actual reduct equality between arbitrary independent natural structures; concrete model values are supplied only afterwards. -/
private theorem polynomialActualReduct_baseChange {R R' : Type u} [CommRing R] [CommRing R']
    {K S : Signature.{u}} [IsEmpty S.Rel] [IsEmpty S.Partial] [IsEmpty K.Rel] [IsEmpty K.Partial]
    {rank : S.SortType → ℕ} {ρ : K.SortType → ℕ}
    (names : SignatureNames K S) (ranks : ∀ s, rank (names.onSort s) = ρ s)
    (f : R →+* R') (A : NaturalStructure R S rank) (F : NaturalStructure R K ρ)
    (A' : NaturalStructure R' S rank) (F' : NaturalStructure R' K ρ)
    (source : A' = A.baseChange f) (fixed : F' = F.baseChange f)
    (actual : ∀ (V : Type u) [CommRing V] [Algebra R V],
      names.restrict (A.toStructure V) = F.toStructure V)
    (U : Type u) [CommRing U] [Algebra R' U] :
    names.restrict (A'.toStructure U) = F'.toStructure U :=
  let coefficientFixed : FixedPolynomialReduct (R := R) (S := K) (T := S) (rank := rank) (fixedRank := ρ) names ranks A F :=
    (fixedPolynomialReduct_iff_actual_reduct (R := R) (S := K) (T := S) (rank := rank) (fixedRank := ρ)
      names ranks A F).2 actual
  let transported : FixedPolynomialReduct (R := R') (S := K) (T := S) (rank := rank) (fixedRank := ρ)
      names ranks (A.baseChange f) (F.baseChange f) :=
    FixedPolynomialReduct.baseChange (R := R) (R' := R') (S := K) (T := S) (rank := rank) (fixedRank := ρ)
      names ranks A F coefficientFixed f
  let mapped : FixedPolynomialReduct (R := R') (S := K) (T := S) (rank := rank) (fixedRank := ρ) names ranks A' F' :=
    polynomialFixedReduct_eq_transport (R := R') (K := K) (S := S) (rank := rank) (ρ := ρ) names ranks
      (A := A') (A' := A.baseChange f) (F := F') (F' := F.baseChange f) source fixed transported
  (fixedPolynomialReduct_iff_actual_reduct (R := R') (S := K) (T := S) (rank := rank) (fixedRank := ρ)
    names ranks A' F').1 mapped U

section MarkedChartReduct
variable {R : Type u} [CommRing R] {K : Signature.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty K.Rel] [IsEmpty K.Partial]
    (names : Subsignature K T.signature)

/-- The fixed empty-Law theory retains the already specified relation vocabulary. -/
local instance polynomialMarkedChart_emptyTheoryRelIsEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- The fixed empty-Law theory retains the already specified partial vocabulary. -/
local instance polynomialMarkedChart_emptyTheoryPartialIsEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

variable (rank : T.signature.SortType → ℕ) (ρ : K.SortType → ℕ)
    (ranks : ∀ s, rank (names.val.onSort s) = ρ s)
    (dF : PrimitiveDegreeBounds K) (dA : PrimitiveDegreeBounds T.signature)
    (F : SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ dF.toSheaf)
    (A : SheafPolynomialModel (Spec (.of R)) T rank dA.toSheaf)
    (mark : SheafPolynomialEndpointIso (names.val.toInterpretation (T := T)) F A)
    (fixedFrame : ∀ s, freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F.str.carrier s)
    (fallback : ∀ t, freeModuleSheaf (Spec (.of R)) (rank t) ≅ A.str.carrier t)

/-- The original whole fixed-reduct mark generates the native primitive map over the actual global-section ring, before scalar normalization. -/
def polynomialMarkedChartStructureMap (U : Type u) [CommRing U] [Algebra Γ(Spec (.of R), ⊤) U] :
    StructureMap ((F.str.toChartNaturalStructure ρ dF F.bounded fixedFrame).toStructure U)
      (names.val.restrict ((A.str.toChartNaturalStructure rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback)).toStructure U)) := by
  let eF := F.str.freeChartTestStructureIso (X := Spec (.of R)) (sig := K) ρ dF F.bounded fixedFrame U
  let eA := A.str.freeChartTestStructureIso (X := Spec (.of R)) (sig := T.signature) rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback) U
  let native := (mark.toNativeModelIso (Spec (.of U))
    (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).hom.hom
  let named := names.val.toInterpretation_pullback_obj_restrict
    (A.toModel (Spec (.of U)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U))
  exact polynomialNamedChartMap names.val eF eA native named

/-- Before scalar normalization, chart conjugation reads the actual original fixed-reduct map on every global-section algebra point. -/
theorem polynomialMarkedChartStructureMap_point
    (U : Type u) [CommRing U] [Algebra Γ(Spec (.of R), ⊤) U] (s : K.SortType)
    (x : ModulePoint (F.str.carrier s) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)) :
    (polynomialMarkedChartStructureMap (R := R) (K := K) (T := T) names rank ρ ranks dF dA F A mark fixedFrame fallback U).onSort s
      (freeChartCarrierPointEquiv (X := Spec (.of R)) (sig := K) ρ F.str.carrier fixedFrame U s x) =
    freeChartCarrierPointEquiv (X := Spec (.of R)) (sig := T.signature) rank A.str.carrier (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback) U (names.val.onSort s)
      (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (mark.onSort s).hom) := by
  let eF := F.str.freeChartTestStructureIso (X := Spec (.of R)) (sig := K) ρ dF F.bounded fixedFrame U
  let eA := A.str.freeChartTestStructureIso (X := Spec (.of R)) (sig := T.signature) rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback) U
  let native := (mark.toNativeModelIso (Spec (.of U))
    (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).hom.hom
  let named := names.val.toInterpretation_pullback_obj_restrict
    (A.toModel (Spec (.of U)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U))
  exact polynomialNamedChartMap_coordinates (K := K) (S := T.signature) names.val
    (F := F.str.toStructure (Spec (.of U)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U))
    (F' := (F.str.toChartNaturalStructure ρ dF F.bounded fixedFrame).toStructure U)
    (N := ((names.val.toInterpretation (T := T)).pullback.obj
      (A.toModel (Spec (.of U)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U))).obj)
    (A := A.str.toStructure (Spec (.of U)) (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U))
    (A' := (A.str.toChartNaturalStructure rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback)).toStructure U) eF eA native named
    (fun t => freeChartCarrierPointEquiv (X := Spec (.of R)) (sig := K) ρ F.str.carrier fixedFrame U t)
    (fun t => freeChartCarrierPointEquiv (X := Spec (.of R)) (sig := T.signature) rank A.str.carrier (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback) U t)
    (fun t y => y ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (mark.onSort t).hom)
    (fun t y => F.str.freeChartTestStructureIso_onSort (X := Spec (.of R)) (sig := K) ρ dF F.bounded fixedFrame U t y)
    (fun t y => A.str.freeChartTestStructureIso_onSort (X := Spec (.of R)) (sig := T.signature) rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback) U t y)
    (fun t y => by rw [polynomialStructure_eqToHom_apply]; rfl) s x

/-- The actual original mark and computed shared frames generate equality of the entire named reduct on every global-section algebra, including every primitive. -/
theorem polynomialMarkedChart_reductGamma
    (U : Type u) [CommRing U] [Algebra Γ(Spec (.of R), ⊤) U] :
    names.val.restrict ((A.str.toChartNaturalStructure rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback)).toStructure U) = ((F.str.toChartNaturalStructure ρ dF F.bounded fixedFrame).toStructure U) := by
  let carriers : (fun s : K.SortType => Fin (ρ s) → U) =
      (fun s : K.SortType => Fin (rank (names.val.onSort s)) → U) :=
    funext (fun s => congrArg (fun n => Fin n → U) (ranks s).symm)
  apply Eq.symm
  apply polynomialStructure_eq_of_canonicalMap
    (polynomialMarkedChartStructureMap (R := R) (K := K) (T := T) names rank ρ ranks dF dA F A mark fixedFrame fallback U) carriers
  intro s z
  exact polynomialCoordinateMap_cast (P := ModulePoint (F.str.carrier s)
      (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U))
    (m := ρ s) (n := rank (names.val.onSort s)) (U := U) (ranks s)
    (freeChartCarrierPointEquiv (X := Spec (.of R)) (sig := K) ρ F.str.carrier fixedFrame U s)
    ((polynomialMarkedChartStructureMap (R := R) (K := K) (T := T) names rank ρ ranks dF dA F A mark fixedFrame fallback U).onSort s)
    (fun x => freeChartCarrierPointEquiv (X := Spec (.of R)) (sig := T.signature) rank A.str.carrier (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback) U (names.val.onSort s)
      (x ≫ (Scheme.Modules.pullback (sheafAffineAlgebraTest ⟨⊤, isAffineOpen_top (Spec (.of R))⟩ U)).map (mark.onSort s).hom))
    (polynomialMarkedChartStructureMap_point (R := R) (K := K) (T := T) names rank ρ ranks dF dA F A mark fixedFrame fallback U s)
    (polynomialMarkedFrame_point (X := Spec (.of R)) (K := K) (S := T.signature)
      names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback U s) z

/-- The actual original fixed-reduct mark and computed compatible frames generate equality of the whole extracted named reduct, including every original primitive on every coefficient algebra. -/
theorem polynomialMarkedChart_reduct
    (U : Type u) [CommRing U] [Algebra R U] :
    names.val.restrict
        ((SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) dA A (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback)).val.toStructure U) =
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame).val.toStructure U := by
  exact polynomialActualReduct_baseChange (R := Γ(Spec (.of R), ⊤)) (R' := R)
    (K := K) (S := T.signature) (rank := rank) (ρ := ρ) names.val ranks
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
    (A.str.toChartNaturalStructure rank dA A.bounded (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback)) (F.str.toChartNaturalStructure ρ dF F.bounded fixedFrame)
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) dA A (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback)).val
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame).val
    (polynomialSpecChart_val_baseChange (R := R) (T := T) (rank := rank) dA A (polynomialMarkedFrame names rank ρ ranks A.str.carrier F.str.carrier mark.onSort fixedFrame fallback))
    (polynomialSpecChart_val_baseChange (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame)
    (fun V _ _ => polynomialMarkedChart_reductGamma (R := R) (K := K) (T := T)
      names rank ρ ranks dF dA F A mark fixedFrame fallback V) U

end MarkedChartReduct

/-- A common actual frame and the two prescribed rank identifications turn a marked shared arrow into exactly the native free-rank transport. -/
private theorem polynomialMarkedArrow_normalize {X : Scheme.{u}} {m n k : ℕ}
    (hm : m = k) (hn : n = k) {E F G : X.Modules}
    (frame : freeModuleSheaf X k ≅ G) (a : G ≅ E) (b : G ≅ F) :
    (eqToIso (congrArg (freeModuleSheaf X) hm) ≪≫ frame ≪≫ a).hom ≫
        (a.inv ≫ b.hom) ≫
        (eqToIso (congrArg (freeModuleSheaf X) hn) ≪≫ frame ≪≫ b).inv =
      (eqToIso (congrArg (freeModuleSheaf X) (hn.trans hm.symm))).inv := by
  cases hm
  cases hn
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Iso.trans_inv,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.refl_inv]

/-- Sort transport at the target of a shared arrow commutes with the whole native frame normalization. -/
private theorem polynomialMarkedArrow_sortTransport {X : Scheme.{u}} {J : Type u}
    (n : J → ℕ) (E : J → X.Modules) (target : ∀ t, freeModuleSheaf X (n t) ≅ E t)
    {m k : ℕ} (hm : m = k) {i t : J} (same : i = t) (hn : n t = k)
    {A F : X.Modules} (frame : freeModuleSheaf X k ≅ F) (a : F ≅ A) (b : F ≅ E t)
    (source : freeModuleSheaf X m ≅ A)
    (hs : source = eqToIso (congrArg (freeModuleSheaf X) hm) ≪≫ frame ≪≫ a)
    (ht : target t = eqToIso (congrArg (freeModuleSheaf X) hn) ≪≫ frame ≪≫ b) :
    source.hom ≫ (a.inv ≫ b.hom ≫ eqToHom (congrArg E same.symm)) ≫ (target i).inv =
      (eqToIso (congrArg (freeModuleSheaf X)
        ((congrArg n same).trans (hn.trans hm.symm)))).inv := by
  cases same
  rw [hs, ht]
  simpa only [eqToHom_refl, Category.comp_id] using polynomialMarkedArrow_normalize hm hn frame a b

/-- Native matrix evaluation of a whole classified family is the ordinary rectangular matrix action on each original finite coordinate vector. -/
private theorem polynomialFramedFamily_mulVec {X : Scheme.{u}} {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → X.Modules) (F : tau.SortType → X.Modules)
    (source : ∀ s, freeModuleSheaf X (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf X (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType) (H : ∀ s, E s ⟶ F (sortMap s))
    (U : Type u) [CommRing U] [Algebra Γ(X, ⊤) U] (s : sig.SortType) (x : Fin (m s) → U) :
    (freeChartCarrierNaturalsEquiv m n E F source target sortMap H).app U s x =
      (freeChartLinearMapMatrixEquiv (source s) (target (sortMap s)) (H s)).map
        (algebraMap Γ(X, ⊤) U) *ᵥ x := by
  funext j
  change (∑ k : ULift.{u} (Fin (m s)),
    algebraMap Γ(X, ⊤) U (freeChartLinearMapMatrixEquiv (source s) (target (sortMap s)) (H s) j k.down) * x k.down) = _
  exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)

/-- The prescribed source rank identifications are retained with atomic arguments for the original equation vocabularies and schema. -/
private theorem polynomialMarkedSourceRanks {R₀ : Type u} [CommRing R₀]
    {sig₀ sig₁ K : Signature.{u}} {I₀ I₁ : Type u}
    (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ) :
    ∀ s, m (schema.sourceNames.val.onSort s) = ρ s := schema.sourceRanks

/-- The prescribed target rank identifications use the same atomic schema arguments on every reconstruction and frame readout. -/
private theorem polynomialMarkedTargetRanks {R₀ : Type u} [CommRing R₀]
    {sig₀ sig₁ K : Signature.{u}} {I₀ I₁ : Type u}
    (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ) :
    ∀ s, n (schema.targetNames.val.onSort s) = ρ s := schema.targetRanks

/-- The original actual shared model supplies every fixed primitive value. The schema contributes only its closed names and prescribed rank and sort identifications; its coefficient data are not used by this extraction. -/
def polynomialMarkedMovingData {R R₀ : Type u} [CommRing R] [CommRing R₀] {S T : Theory.{u}} {K : Signature.{u}}
    [IsEmpty K.emptyTheory.signature.Rel] [IsEmpty K.emptyTheory.signature.Partial]
    {i : Interpretation S T} {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ) (dF : PrimitiveDegreeBounds K)
    (F : SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ dF.toSheaf)
    (fixedFrame : ∀ s, freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F.str.carrier s) :
    MovingFixedData R i m n K ρ where
  sourceNames := schema.sourceNames
  targetNames := schema.targetNames
  data := (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := K.emptyTheory) (rank := ρ) dF F fixedFrame).val
  sourceRanks := schema.sourceRanks
  targetRanks := schema.targetRanks
  sharedSorts := schema.sharedSorts

/-- The extracted equation model retains its original bound with atomic model and frame arguments. -/
private theorem polynomialChartModelBounded {R : Type u} [CommRing R]
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel (Spec (.of R)) (equationTheory equations) rank d.toSheaf)
    (frame : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations)
      (rank := rank) d A frame).val.HasDegreeBounds d :=
  SheafPolynomialModel.toSpecNaturalModel_bounded (R := R) (T := equationTheory equations)
    (rank := rank) d A frame

section MarkedMovingPoint
variable {R R₀ : Type u} [CommRing R] [CommRing R₀] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    [IsEmpty K.Rel] [IsEmpty K.Partial]
    {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ)

attribute [local instance] polynomialMarkedChart_emptyTheoryRelIsEmpty
  polynomialMarkedChart_emptyTheoryPartialIsEmpty

variable (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁) (dF : PrimitiveDegreeBounds K)
    (F : SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ dF.toSheaf)
    (fixedFrame : ∀ s, freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F.str.carrier s)


variable (A : SheafPolynomialModel (Spec (.of R)) (equationTheory E₀) m d₀.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) (equationTheory E₁) n d₁.toSheaf)
    (a : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A)
    (b : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B)
    (fallbackA : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (fallbackB : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)


/-- Original actual shared carrier identities generate the prescribed all-algebra fixed components of the extracted natural change. -/
theorem polynomialMarkedChange_fixes (H : SheafPolynomialChange i A B)
    (shared : ∀ s, H.onSort (schema.sourceNames.val.onSort s) =
      (a.onSort s).inv ≫ (b.onSort s).hom ≫
        eqToHom (congrArg B.str.carrier (schema.sharedSorts s).symm)) :
    fixesSharedSorts schema.fixedSorts schema.fixedRanks
      (specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) i.onSort H.onSort) := by
  intro U inst alg t ht x j
  obtain ⟨s, rfl⟩ := ht
  letI : Algebra Γ(Spec (.of R), ⊤) U := Algebra.compHom U
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
  have raw := polynomialMarkedArrow_sortTransport n B.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB)
    ((polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) s) (schema.sharedSorts s) ((polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) s)
    (fixedFrame s) (a.onSort s) (b.onSort s) ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (schema.sourceNames.val.onSort s))
    (polynomialMarkedFrame_named schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA s)
    (polynomialMarkedFrame_named schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB s)
  have matrix : freeChartLinearMapMatrixEquiv ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (schema.sourceNames.val.onSort s))
      ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (i.onSort (schema.sourceNames.val.onSort s))) (H.onSort (schema.sourceNames.val.onSort s)) =
        freeSheafLinearMapMatrixEquiv (Spec (.of R)) (m (schema.sourceNames.val.onSort s))
          (n (i.onSort (schema.sourceNames.val.onSort s)))
          (eqToIso (congrArg (freeModuleSheaf (Spec (.of R)))
            ((congrArg n (schema.sharedSorts s)).trans (((polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) s).trans ((polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) s).symm)))).inv := by
    rw [freeChartLinearMapMatrixEquiv_apply, shared s, raw]
  rw [specFreeChartCarrierNaturalsEquiv_apply]
  have action := polynomialFramedFamily_mulVec m n A.str.carrier B.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) i.onSort H.onSort U (schema.sourceNames.val.onSort s) x
  rw [matrix] at action
  exact congrFun (action.trans (polynomialRankCast_mulVec _ _
    ((congrArg n (schema.sharedSorts s)).trans (((polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) s).trans ((polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) s).symm)) U x)) j

/-- The original actual shared model and its selected frame generate the fixed structure and both complete native reducts. The schema contributes only its original closed names and prescribed rank and sort identifications, over an arbitrary metadata coefficient ring. -/
def polynomialMarkedMovingPoint (H : SheafPolynomialChange i A B)
    (shared : ∀ s, H.onSort (schema.sourceNames.val.onSort s) =
      (a.onSort s).inv ≫ (b.onSort s).hom ≫
        eqToHom (congrArg B.str.carrier (schema.sharedSorts s).symm)) :
    MovingSemanticPoint E₀ E₁ d₀ d₁ (polynomialMarkedMovingData (R := R) schema dF F fixedFrame) :=
  let sourceFrame : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s :=
    (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA)
  let targetFrame : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t :=
    (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB)
  {
    source := SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₀) (rank := m) d₀ A sourceFrame
    target := SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₁) (rank := n) d₁ B targetFrame
    sourceBound := polynomialChartModelBounded (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A sourceFrame
    targetBound := polynomialChartModelBounded (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B targetFrame
    change := ⟨specFreeChartChangeEquiv (R := R) (S := equationTheory E₀) (T := equationTheory E₁) (m := m) (n := n) d₀ d₁ A B sourceFrame targetFrame i H, by
      have fixed := polynomialMarkedChange_fixes (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H shared
      rw [← specFreeChartChangeEquiv_carriers (R := R) (S := equationTheory E₀) (T := equationTheory E₁)
        (m := m) (n := n) d₀ d₁ A B sourceFrame targetFrame i H] at fixed
      exact fixed⟩
    sourceFixed U _ _ := polynomialMarkedChart_reduct (R := R) (K := K) (T := equationTheory E₀) schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) dF d₀ F A a fixedFrame fallbackA U
    targetFixed U _ _ := polynomialMarkedChart_reduct (R := R) (K := K) (T := equationTheory E₁) schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) dF d₁ F B b fixedFrame fallbackB U
  }

end MarkedMovingPoint

/-- The original closed names generate the absence of non-polynomial primitives in the shared vocabulary, so the final semantic-point generator requires no independent emptiness assumptions on that vocabulary. -/
def polynomialNamedMovingPoint {R R₀ : Type u} [CommRing R] [CommRing R₀] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ)
    (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁) (dF : PrimitiveDegreeBounds K)
    (F : @SheafPolynomialModel (Spec (.of R)) K.emptyTheory
      (polynomialNamedRelIsEmpty schema.sourceNames) (polynomialNamedPartialIsEmpty schema.sourceNames) ρ dF.toSheaf)
    (fixedFrame :
      letI : IsEmpty K.emptyTheory.signature.Rel := polynomialNamedRelIsEmpty schema.sourceNames
      letI : IsEmpty K.emptyTheory.signature.Partial := polynomialNamedPartialIsEmpty schema.sourceNames
      ∀ s, freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F.str.carrier s)
    (A : SheafPolynomialModel (Spec (.of R)) (equationTheory E₀) m d₀.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) (equationTheory E₁) n d₁.toSheaf) :
    letI : IsEmpty K.Rel := polynomialNamedRelIsEmpty schema.sourceNames
    letI : IsEmpty K.Partial := polynomialNamedPartialIsEmpty schema.sourceNames
    letI : IsEmpty K.emptyTheory.signature.Rel := polynomialNamedRelIsEmpty schema.sourceNames
    letI : IsEmpty K.emptyTheory.signature.Partial := polynomialNamedPartialIsEmpty schema.sourceNames
    ∀ (a : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A)
      (b : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B)
      (_fallbackA : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
      (_fallbackB : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
      (H : SheafPolynomialChange i A B),
      (∀ s, H.onSort (schema.sourceNames.val.onSort s) = (a.onSort s).inv ≫ (b.onSort s).hom ≫
        eqToHom (congrArg B.str.carrier (schema.sharedSorts s).symm)) →
      MovingSemanticPoint E₀ E₁ d₀ d₁ (polynomialMarkedMovingData (R := R) schema dF F fixedFrame) := by
  letI : IsEmpty K.Rel := polynomialNamedRelIsEmpty schema.sourceNames
  letI : IsEmpty K.Partial := polynomialNamedPartialIsEmpty schema.sourceNames
  letI : IsEmpty K.emptyTheory.signature.Rel := polynomialNamedRelIsEmpty schema.sourceNames
  letI : IsEmpty K.emptyTheory.signature.Partial := polynomialNamedPartialIsEmpty schema.sourceNames
  intro a b fallbackA fallbackB H shared
  exact polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H shared

/-- Whole raw state families expressed in independent actual frames are exactly their actual conjugates on the common native free carriers. -/
theorem polynomialFramedFamily_transport {R : Type u} [CommRing R] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E : sig.SortType → (Spec (.of R)).Modules) (F : tau.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType) (H : ∀ s, E s ⟶ F (sortMap s)) :
    specFreeChartCarrierNaturalsEquiv m n E F source target sortMap H =
      specFreeChartCarrierNaturalsEquiv m n
        (fun s => freeModuleSheaf (Spec (.of R)) (m s))
        (fun t => freeModuleSheaf (Spec (.of R)) (n t))
        (fun _ => Iso.refl _) (fun _ => Iso.refl _) sortMap
        (fun s => (source s).hom ≫ H s ≫ (target (sortMap s)).inv) := by
  rw [specFreeChartCarrierNaturalsEquiv_apply, specFreeChartCarrierNaturalsEquiv_apply]
  apply congrArg (fun K : NaturalLinearStateFamily Γ(Spec (.of R), ⊤) sortMap m n =>
    K.semanticBaseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom)
  apply congrArg (fun M : StateMatrices Γ(Spec (.of R), ⊤) sortMap m n => M.toNatural)
  funext s
  simp only [freeChartCarrierMatricesEquiv_apply, freeChartLinearMapMatrixEquiv_apply,
    Iso.refl_hom, Iso.refl_inv, Category.comp_id]
  exact (congrArg (freeSheafLinearMapMatrixEquiv (Spec (.of R)) (m s) (n (sortMap s)))
    (Category.id_comp ((source s).hom ≫ H s ≫ (target (sortMap s)).inv))).symm

/-- Actual frame conjugation reflects the whole original square between four independently chosen carrier families. -/
private theorem polynomialFrameSquare_iff {C : Type*} [Category C]
    {A B A' B' E F : C} (a : E ≅ A) (b : F ≅ B) (a' : E ≅ A') (b' : F ≅ B')
    (H : A ⟶ B) (K : A' ⟶ B') (p : A ⟶ A') (q : B ⟶ B') :
    H ≫ q = p ≫ K ↔
      (a.hom ≫ H ≫ b.inv) ≫ (b.hom ≫ q ≫ b'.inv) =
        (a.hom ≫ p ≫ a'.inv) ≫ (a'.hom ≫ K ≫ b'.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  constructor
  · intro h
    simpa only [Category.assoc] using congrArg (fun f => a.hom ≫ f ≫ b'.inv) h
  · intro h
    apply (cancel_epi a.hom).1
    apply (cancel_mono b'.inv).1
    simpa only [Category.assoc] using h

/-- Whole state-family equalities transport a comparison square by their pointwise actions, without rewriting the concrete family expressions. -/
private theorem polynomialNaturalSquare_transfer {R : Type u} [CommRing R] {σ τ : Type u}
    {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}
    (H H₀ K K₀ : NaturalLinearStateFamily R sortMap m n)
    (a a₀ : NaturalLinearStateFamily R id m m) (b b₀ : NaturalLinearStateFamily R id n n)
    (hH : H = H₀) (hK : K = K₀) (ha : a = a₀) (hb : b = b₀)
    (U : Type u) [CommRing U] [Algebra R U] (s : σ) (x : Fin (m s) → U)
    (square : K₀.app U s (a₀.app U s x) = b₀.app U (sortMap s) (H₀.app U s x)) :
    b.app U (sortMap s) (H.app U s x) = K.app U s (a.app U s x) := by
  have h := congrArg (fun f : NaturalLinearStateFamily R sortMap m n => f.app U s x) hH
  have q := congrArg (fun f : NaturalLinearStateFamily R id m m => f.app U s x) ha
  calc
    _ = b₀.app U (sortMap s) (H.app U s x) := congrArg
      (fun f : NaturalLinearStateFamily R id n n => f.app U (sortMap s) (H.app U s x)) hb
    _ = b₀.app U (sortMap s) (H₀.app U s x) := congrArg (b₀.app U (sortMap s)) h
    _ = K₀.app U s (a₀.app U s x) := square.symm
    _ = K₀.app U s (a.app U s x) := congrArg (K₀.app U s) q.symm
    _ = K.app U s (a.app U s x) := (congrArg
      (fun f : NaturalLinearStateFamily R sortMap m n => f.app U s (a.app U s x)) hK).symm

/-- The original and normalized whole comparison predicates are equivalent under the four independently proved family readouts. -/
private theorem polynomialNaturalSquare_transport {R : Type u} [CommRing R] {σ τ : Type u}
    {sortMap : σ → τ} {m : σ → ℕ} {n : τ → ℕ}
    (H H₀ K K₀ : NaturalLinearStateFamily R sortMap m n)
    (a a₀ : NaturalLinearStateFamily R id m m) (b b₀ : NaturalLinearStateFamily R id n n)
    (hH : H = H₀) (hK : K = K₀) (ha : a = a₀) (hb : b = b₀) :
    (∀ (U : Type u) [CommRing U] [Algebra R U] (s : σ) (x : Fin (m s) → U),
      K₀.app U s (a₀.app U s x) = b₀.app U (sortMap s) (H₀.app U s x)) ↔
    ∀ (U : Type u) [CommRing U] [Algebra R U] (s : σ) (x : Fin (m s) → U),
      b.app U (sortMap s) (H.app U s x) = K.app U s (a.app U s x) := by
  constructor
  · intro square U inst alg s x
    exact polynomialNaturalSquare_transfer H H₀ K K₀ a a₀ b b₀ hH hK ha hb U s x (square U s x)
  · intro square U inst alg s x
    exact (polynomialNaturalSquare_transfer H₀ H K₀ K a₀ a b₀ b
      hH.symm hK.symm ha.symm hb.symm U s x (square U s x).symm).symm

/-- Four independent actual carrier frames satisfy exactly the original all-algebra comparison square; no common-carrier assumption is imposed on the original endpoints. -/
theorem polynomialFourFrameSquare_iff {R : Type u} [CommRing R] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (E E' : sig.SortType → (Spec (.of R)).Modules)
    (F F' : tau.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (source' : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E' s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    (target' : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ F' t)
    (sortMap : sig.SortType → tau.SortType)
    (H : ∀ s, E s ⟶ F (sortMap s)) (K : ∀ s, E' s ⟶ F' (sortMap s))
    (a : ∀ s, E s ⟶ E' s) (b : ∀ t, F t ⟶ F' t) :
    (∀ s, H s ≫ b (sortMap s) = a s ≫ K s) ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U] (s : sig.SortType) (x : Fin (m s) → U),
        (specFreeChartCarrierNaturalsEquiv n n F F' target target' id b).app U (sortMap s)
          ((specFreeChartCarrierNaturalsEquiv m n E F source target sortMap H).app U s x) =
        (specFreeChartCarrierNaturalsEquiv m n E' F' source' target' sortMap K).app U s
          ((specFreeChartCarrierNaturalsEquiv m m E E' source source' id a).app U s x) := by
  have normalize : (∀ s, H s ≫ b (sortMap s) = a s ≫ K s) ↔
      ∀ s, ((source s).hom ≫ H s ≫ (target (sortMap s)).inv) ≫
          ((target (sortMap s)).hom ≫ b (sortMap s) ≫ (target' (sortMap s)).inv) =
        ((source s).hom ≫ a s ≫ (source' s).inv) ≫
          ((source' s).hom ≫ K s ≫ (target' (sortMap s)).inv) :=
    forall_congr' (fun s => polynomialFrameSquare_iff (source s) (target (sortMap s))
      (source' s) (target' (sortMap s)) (H s) (K s) (a s) (b (sortMap s)))
  rw [normalize]
  rw [specFreeChartCarrierSquare_iff m n
    (fun s => freeModuleSheaf (Spec (.of R)) (m s))
    (fun t => freeModuleSheaf (Spec (.of R)) (n t))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) sortMap
    (fun s => (source s).hom ≫ H s ≫ (target (sortMap s)).inv)
    (fun s => (source' s).hom ≫ K s ≫ (target' (sortMap s)).inv)
    (fun s => (source s).hom ≫ a s ≫ (source' s).inv)
    (fun t => (target t).hom ≫ b t ≫ (target' t).inv)]
  exact polynomialNaturalSquare_transport (R := R) (σ := sig.SortType) (τ := tau.SortType)
    (sortMap := sortMap) (m := m) (n := n)
    (specFreeChartCarrierNaturalsEquiv m n E F source target sortMap H) _ (specFreeChartCarrierNaturalsEquiv m n E' F' source' target' sortMap K) _ (specFreeChartCarrierNaturalsEquiv m m E E' source source' id a) _ (specFreeChartCarrierNaturalsEquiv n n F F' target target' id b) _
    (polynomialFramedFamily_transport (R := R) (sig := sig) (tau := tau) m n E F source target sortMap H)
    (polynomialFramedFamily_transport (R := R) (sig := sig) (tau := tau) m n E' F' source' target' sortMap K)
    (polynomialFramedFamily_transport (R := R) (sig := sig) (tau := sig) m m E E' source source' id a)
    (polynomialFramedFamily_transport (R := R) (sig := tau) (tau := tau) n n F F' target target' id b)

/-- The unit at a specified native GL component reconstructs the actual change of independent carrier frames at that component. -/
private theorem polynomialCarrierBasis_component_one {R : Type u} [CommRing R] {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E F : sig.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (target : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ F s)
    (G : PolynomialBasisFamily R rank) (s : sig.SortType) (same : G s = 1) :
    ((specFreeChartCarrierIsoBasisEquiv rank E F source target).symm G s).hom =
      (source s).inv ≫ (target s).hom := by
  change ((source s).symm ≪≫
    (RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv (Spec (.of R)) (rank s)).symm
      (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom (G s)) ≪≫ target s).hom = _
  rw [same, map_one, map_one]
  change (source s).inv ≫ 𝟙 _ ≫ (target s).hom = _
  exact congrArg (fun f => (source s).inv ≫ f) (Category.id_comp (target s).hom)

/-- Fixing the original actual shared mark is equivalent to identity of the entire native component in the computed common shared frames. -/
theorem polynomialMarkedComparison_fixed_iff {R : Type u} [CommRing R] {K sig : Signature.{u}}
    (names : Subsignature K sig) (rank : sig.SortType → ℕ) (ρ : K.SortType → ℕ)
    (ranks : ∀ s, rank (names.val.onSort s) = ρ s)
    (E E' : sig.SortType → (Spec (.of R)).Modules) (F : K.SortType → (Spec (.of R)).Modules)
    (a : ∀ s, F s ≅ E (names.val.onSort s)) (a' : ∀ s, F s ≅ E' (names.val.onSort s))
    (fixedFrame : ∀ s, freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F s)
    (fallback : ∀ t, freeModuleSheaf (Spec (.of R)) (rank t) ≅ E t)
    (fallback' : ∀ t, freeModuleSheaf (Spec (.of R)) (rank t) ≅ E' t)
    (c : ∀ t, E t ≅ E' t) :
    (∀ s, (a s).hom ≫ (c (names.val.onSort s)).hom = (a' s).hom) ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U] (s : K.SortType) (x : Fin (rank (names.val.onSort s)) → U),
        (specFreeChartCarrierIsoBasisEquiv rank E E'
          (polynomialMarkedFrame names rank ρ ranks E F a fixedFrame fallback)
          (polynomialMarkedFrame names rank ρ ranks E' F a' fixedFrame fallback') c).natural.app U (names.val.onSort s) x = x := by
  let source := polynomialMarkedFrame names rank ρ ranks E F a fixedFrame fallback
  let target := polynomialMarkedFrame names rank ρ ranks E' F a' fixedFrame fallback'
  let G := specFreeChartCarrierIsoBasisEquiv rank E E' source target c
  constructor
  · intro shared U inst alg s x
    have arrow : (c (names.val.onSort s)).hom = (a s).inv ≫ (a' s).hom := by
      apply (cancel_epi (a s).hom).1
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using shared s
    have normal : (source (names.val.onSort s)).hom ≫ (c (names.val.onSort s)).hom ≫
        (target (names.val.onSort s)).inv = 𝟙 (freeModuleSheaf (Spec (.of R)) (rank (names.val.onSort s))) := by
      dsimp only [source, target]
      rw [arrow, polynomialMarkedFrame_named, polynomialMarkedFrame_named]
      simpa only [eqToIso_refl, Iso.refl_inv] using
        polynomialMarkedArrow_normalize (ranks s) (ranks s) (fixedFrame s) (a s) (a' s)
    have framed : source (names.val.onSort s) ≪≫ c (names.val.onSort s) ≪≫ (target (names.val.onSort s)).symm = Iso.refl _ := by
      apply Iso.ext
      exact normal
    have one : G (names.val.onSort s) = 1 := by
      change Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom
        (RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv (Spec (.of R)) (rank (names.val.onSort s))
          (source (names.val.onSort s) ≪≫ c (names.val.onSort s) ≪≫ (target (names.val.onSort s)).symm)) = 1
      rw [framed]
      exact (congrArg (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom)
        (map_one (RealizationFamilies.Quotient.freeSheafAutomorphismMulEquiv (Spec (.of R)) (rank (names.val.onSort s))))).trans (map_one _)
    exact G.natural_app_eq_self (names.val.onSort s) one U x
  · intro shared s
    have one : G (names.val.onSort s) = 1 := by
      have h := G.toNaturalIso.toBasisFamily_eq_one_of_app_eq (names.val.onSort s) (fun U _ _ => shared U s)
      simpa only [PolynomialBasisFamily.toNaturalIso_toBasisFamily] using h
    have raw := polynomialCarrierBasis_component_one rank E E' source target G (names.val.onSort s) one
    have back := (specFreeChartCarrierIsoBasisEquiv rank E E' source target).symm_apply_apply c
    rw [back] at raw
    rw [raw]
    dsimp only [source, target]
    rw [polynomialMarkedFrame_named, polynomialMarkedFrame_named]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc]

/-- An identity-interpretation endpoint isomorphism supplies the existing ordinary whole sheaf-model isomorphism, with no separately assumed inverse preservation. -/
def polynomialEndpointModelIso {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {A B : SheafPolynomialModel X T rank d}
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B) : A ≅ B :=
  SheafPolynomialHom.isoOfCarrierIso (SheafPolynomialHom.ofIdentityChange c.toChange)
    c.onSort (fun _ => rfl)

/-- The generated whole model isomorphism retains every original forward carrier arrow. -/
theorem polynomialEndpointModelIso_hom {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {A B : SheafPolynomialModel X T rank d}
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B) (s : T.signature.SortType) :
    (polynomialEndpointModelIso c).hom.onSort s = (c.onSort s).hom := rfl

/-- The actual inverse carrier arrow is retained as well. -/
theorem polynomialEndpointModelIso_inv {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {A B : SheafPolynomialModel X T rank d}
    (c : SheafPolynomialEndpointIso (Interpretation.identity T) A B) (s : T.signature.SortType) :
    (polynomialEndpointModelIso c).inv.onSort s = (c.onSort s).inv := rfl

/-- The identity native model isomorphism has precisely the unit of the existing full GL family. -/
private theorem polynomialNativeRefl_basis {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} (A : NaturalModel R T rank) :
    (NaturalLinearModelIso.refl A).toNaturalLinearStateIso.toBasisFamily = 1 := by
  have h : (NaturalLinearModelIso.refl A).toNaturalLinearStateIso =
      (1 : PolynomialBasisFamily R rank).toNaturalIso := by
    apply NaturalLinearStateIso.ext
    · exact PolynomialBasisFamily.natural_one.symm
    · simpa only [inv_one] using (PolynomialBasisFamily.natural_one (R := R) (m := rank)).symm
  rw [h, PolynomialBasisFamily.toNaturalIso_toBasisFamily]

/-- Reconstructing the existing unit GL family gives the actual frame change between independent carrier families. -/
private theorem polynomialCarrierBasis_unit {R : Type u} [CommRing R] {sig : Signature.{u}}
    (rank : sig.SortType → ℕ) (E F : sig.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)
    (target : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ F s) :
    (specFreeChartCarrierIsoBasisEquiv rank E F source target).symm 1 =
      fun s => (source s).symm ≪≫ target s := by
  change (fun s => (source s).symm ≪≫ polynomialBasisSheafAutomorphismMulEquiv (Spec (.of R)) rank
    (PolynomialBasisFamily.mapRing (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom 1) s ≪≫ target s) = _
  rw [map_one, map_one]
  funext s
  apply Iso.ext
  change (source s).inv ≫ 𝟙 _ ≫ (target s).hom = (source s).inv ≫ (target s).hom
  exact congrArg (fun f => (source s).inv ≫ f) (Category.id_comp (target s).hom)

/-- Whole equality of the original native models generates their independent primitive-preserving identity isomorphism. -/
private def polynomialNativeModelEqIso {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A B : NaturalModel R T rank} (same : A = B) : NaturalLinearModelIso A B := by
  cases same
  exact NaturalLinearModelIso.refl A

/-- The whole native equality isomorphism has the original unit GL family before any concrete model is substituted. -/
private theorem polynomialNativeModelEqIso_basis {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A B : NaturalModel R T rank} (same : A = B) :
    (polynomialNativeModelEqIso same).toNaturalLinearStateIso.toBasisFamily = 1 := by
  cases same
  exact polynomialNativeRefl_basis A

/-- The same native model equality has a representation whose state data is the identity before any equality recursor is reduced. -/
private def polynomialNativeModelEqIso_normalForm {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A B : NaturalModel R T rank} (same : A = B) : NaturalLinearModelIso A B where
  toNaturalLinearStateIso := NaturalLinearStateIso.refl
  total_comm U _ _ f xs := by
    cases same
    rfl
  quantity_comm U _ _ q xs := by
    cases same
    rfl

/-- Equality induction agrees with the identity-state representation as an entire primitive-preserving native isomorphism. -/
private theorem polynomialNativeModelEqIso_eq_normalForm {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A B : NaturalModel R T rank} (same : A = B) :
    polynomialNativeModelEqIso same = polynomialNativeModelEqIso_normalForm same := by
  cases same
  rfl

/-- The identity-state representation has unit basis data independently of the proof of equality of the original models. -/
private theorem polynomialNativeModelEqIso_normalForm_basis {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    {A B : NaturalModel R T rank} (same : A = B) :
    (polynomialNativeModelEqIso_normalForm same).toNaturalLinearStateIso.toBasisFamily = 1 :=
  polynomialNativeRefl_basis A

/-- Before any concrete reconstruction is substituted, a whole native unit-basis isomorphism reads exactly the actual carrier-frame change under the existing endpoint and whole-model equivalences. -/
private theorem polynomialEndpointModelIso_nativeUnit_hom {R : Type u} [CommRing R] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] {rank : T.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds T.signature)
    (A B : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (target : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ B.str.carrier s)
    (native : NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A source)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d B target))
    (one : native.toNaturalLinearStateIso.toBasisFamily = 1) (s : T.signature.SortType) :
    (polynomialEndpointModelIso ((specFreeChartEndpointIsoEquiv (R := R) (T := T) (rank := rank)
      d d A B source target).symm native)).hom.onSort s = (source s).inv ≫ (target s).hom := by
  let actual := (specFreeChartEndpointIsoEquiv (R := R) (T := T) (rank := rank) d d A B source target).symm native
  have raw : actual.onSort =
      (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := T.signature) rank A.str.carrier B.str.carrier source target).symm
        native.toNaturalLinearStateIso.toBasisFamily := rfl
  have frames := raw.trans ((congrArg
    (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := T.signature) rank A.str.carrier B.str.carrier source target).symm one).trans
      (polynomialCarrierBasis_unit (R := R) (sig := T.signature) rank A.str.carrier B.str.carrier source target))
  have readout : (actual.onSort s).hom = (source s).inv ≫ (target s).hom :=
    congrArg (fun f : ∀ t, A.str.carrier t ≅ B.str.carrier t => (f s).hom) frames
  exact (polynomialEndpointModelIso_hom actual s).trans readout

section OriginalReconstruction
variable {R : Type u} [CommRing R] {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (equations : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : PrimitiveDegreeBounds sig)
    (A : SheafPolynomialModel (Spec (.of R)) (equationTheory equations) rank d.toSheaf)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)
    (E : sig.SortType → (Spec (.of R)).Modules)
    (target : ∀ s, freeModuleSheaf (Spec (.of R)) (rank s) ≅ E s)

/-- The original actual bounded model is isomorphic as a whole to its extracted native model reconstructed on any independent carrier frames. -/
def polynomialOriginalReconstructionIso :
    A ≅ NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d A source)
      d (polynomialChartModelBounded (R := R) (sig := sig) (I := I) equations rank d A source) E target :=
  polynomialEndpointModelIso
    ((specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory equations) (rank := rank) d d A
      (NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d A source) d (polynomialChartModelBounded (R := R) (sig := sig) (I := I) equations rank d A source) E target) source target).symm
      (polynomialNativeModelEqIso (R := R) (T := equationTheory equations) (rank := rank) (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d A source) d (polynomialChartModelBounded (R := R) (sig := sig) (I := I) equations rank d A source) E target).symm))

/-- The whole reconstructed-model isomorphism is the actual original frame change on each carrier; thus its whole-model conjugation is precisely the raw frame conjugation used by the comparison classification. -/
theorem polynomialOriginalReconstructionIso_hom_onSort (s : sig.SortType) :
    (polynomialOriginalReconstructionIso (R := R) (sig := sig) (I := I) equations rank d A source E target).hom.onSort s =
      (source s).inv ≫ (target s).hom := by
  let newModel := NaturalModel.toSpecSheafOnCarriers (R := R) (sig := sig) rank equations (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d A source) d (polynomialChartModelBounded (R := R) (sig := sig) (I := I) equations rank d A source) E target
  let same := (NaturalModel.specFreeChart_roundtrip (R := R) (sig := sig) rank equations (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d A source) d (polynomialChartModelBounded (R := R) (sig := sig) (I := I) equations rank d A source) E target).symm
  let native := polynomialNativeModelEqIso_normalForm (R := R) (T := equationTheory equations) (rank := rank) same
  have one := polynomialNativeModelEqIso_normalForm_basis (R := R) (T := equationTheory equations) (rank := rank) same
  let liftNative : NaturalLinearModelIso
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d A source)
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory equations) (rank := rank) d newModel target) →
      (A ≅ newModel) := fun c =>
    polynomialEndpointModelIso
      ((specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory equations) (rank := rank)
        d d A newModel source target).symm c)
  have wholeIso :
      polynomialOriginalReconstructionIso (R := R) (sig := sig) (I := I) equations rank d A source E target =
        liftNative (polynomialNativeModelEqIso (R := R) (T := equationTheory equations) (rank := rank) same) := rfl
  have normalizedWhole := congrArg liftNative
    (polynomialNativeModelEqIso_eq_normalForm (R := R) (T := equationTheory equations) (rank := rank) same)
  have carrier := congrArg (fun e : A ≅ newModel => e.hom.onSort s)
    (wholeIso.trans normalizedWhole)
  have readout := polynomialEndpointModelIso_nativeUnit_hom (R := R) (T := equationTheory equations) (rank := rank)
    d A newModel source target native one s
  exact carrier.trans readout

/-- The inverse whole reconstruction isomorphism is exactly the inverse actual carrier-frame change, with both endpoint primitive-preserving arrows retained. -/
theorem polynomialOriginalReconstructionIso_inv_onSort (s : sig.SortType) :
    (polynomialOriginalReconstructionIso (R := R) (sig := sig) (I := I) equations rank d A source E target).inv.onSort s =
      (target s).inv ≫ (source s).hom := by
  have whole : (sheafPolynomialCarrier (X := Spec (.of R)) (T := equationTheory equations)
      (n := rank) (d := d.toSheaf) s).mapIso
        (polynomialOriginalReconstructionIso (R := R) (sig := sig) (I := I) equations rank d A source E target) =
      (source s).symm ≪≫ target s := by
    apply Iso.ext
    exact polynomialOriginalReconstructionIso_hom_onSort (R := R) (sig := sig) (I := I) equations rank d A source E target s
  exact congrArg Iso.inv whole

end OriginalReconstruction

/-- All original raw state families read the same entire natural family after the actual change to any independent common carrier frames. -/
private theorem polynomialFramedFamily_reframe {R : Type u} [CommRing R] {sig tau : Signature.{u}}
    (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
    (A E : sig.SortType → (Spec (.of R)).Modules) (B F : tau.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B t)
    (commonSource : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (commonTarget : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)
    (sortMap : sig.SortType → tau.SortType) (H : ∀ s, A s ⟶ B (sortMap s)) :
    specFreeChartCarrierNaturalsEquiv m n A B source target sortMap H =
      specFreeChartCarrierNaturalsEquiv m n E F commonSource commonTarget sortMap
        (fun s => (commonSource s).inv ≫ (source s).hom ≫ H s ≫ (target (sortMap s)).inv ≫ (commonTarget (sortMap s)).hom) := by
  rw [specFreeChartCarrierNaturalsEquiv_apply, specFreeChartCarrierNaturalsEquiv_apply]
  apply congrArg (fun K : NaturalLinearStateFamily Γ(Spec (.of R), ⊤) sortMap m n =>
    K.semanticBaseChange (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom)
  apply congrArg (fun M : StateMatrices Γ(Spec (.of R), ⊤) sortMap m n => M.toNatural)
  funext s
  rw [freeChartCarrierMatricesEquiv_apply, freeChartCarrierMatricesEquiv_apply,
    freeChartLinearMapMatrixEquiv_apply, freeChartLinearMapMatrixEquiv_apply]
  apply congrArg (freeSheafLinearMapMatrixEquiv (Spec (.of R)) (m s) (n (sortMap s)))
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

section OriginalChangeConjugation
variable {R : Type u} [CommRing R] {sig₀ sig₁ : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    (m : sig₀.SortType → ℕ) (n : sig₁.SortType → ℕ)
    (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
    (A : SheafPolynomialModel (Spec (.of R)) (equationTheory E₀) m d₀.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) (equationTheory E₁) n d₁.toSheaf)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
    (E : sig₀.SortType → (Spec (.of R)).Modules) (F : sig₁.SortType → (Spec (.of R)).Modules)
    (commonSource : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (commonTarget : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ F t)

/-- Reconstructing the complete extracted native change on common carriers is exactly conjugation of the original whole interpreted change by the actual whole endpoint model isomorphisms. -/
theorem polynomialOriginalChange_conjugation (H : SheafPolynomialChange i A B) :
    (specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁)
      E₀ E₁ m n d₀ d₁ (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₀) (rank := m) d₀ A source) (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₁) (rank := n) d₁ B target) (polynomialChartModelBounded (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A source) (polynomialChartModelBounded (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B target) E F commonSource commonTarget i).symm
        (specFreeChartChangeEquiv (R := R) (S := equationTheory E₀) (T := equationTheory E₁)
          (m := m) (n := n) d₀ d₁ A B source target i H) =
    SheafPolynomialChange.conjugateByModelIso
      (polynomialOriginalReconstructionIso (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A source E commonSource).symm
      (polynomialOriginalReconstructionIso (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B target F commonTarget).symm H := by
  let φ := specFreeChartCarrierNaturalsEquiv (R := R) (sig := sig₀) (tau := sig₁) m n E F commonSource commonTarget i.onSort
  let raw : ∀ s, E s ⟶ F (i.onSort s) := fun s =>
    (commonSource s).inv ≫ (source s).hom ≫ H.onSort s ≫ (target (i.onSort s)).inv ≫ (commonTarget (i.onSort s)).hom
  let native := specFreeChartChangeEquiv (R := R) (S := equationTheory E₀) (T := equationTheory E₁)
    (m := m) (n := n) d₀ d₁ A B source target i H
  have original := specFreeChartChangeEquiv_carriers (R := R) (S := equationTheory E₀) (T := equationTheory E₁)
    (m := m) (n := n) d₀ d₁ A B source target i H
  have reframe := polynomialFramedFamily_reframe (R := R) (sig := sig₀) (tau := sig₁)
    m n A.str.carrier E B.str.carrier F source target commonSource commonTarget i.onSort H.onSort
  have extracted : φ raw = native.val := reframe.symm.trans original.symm
  have recovered : φ.symm native.val = raw :=
    (congrArg φ.symm extracted.symm).trans (φ.symm_apply_apply raw)
  have reconstructed := specFreeChartReconstructedChangeEquiv_symm_onSort (R := R) (sig₀ := sig₀) (sig₁ := sig₁)
    E₀ E₁ m n d₀ d₁ (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₀) (rank := m) d₀ A source) (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₁) (rank := n) d₁ B target) (polynomialChartModelBounded (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A source) (polynomialChartModelBounded (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B target) E F commonSource commonTarget i native
  have actual :
      (SheafPolynomialChange.conjugateByModelIso
        (polynomialOriginalReconstructionIso (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A source E commonSource).symm
        (polynomialOriginalReconstructionIso (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B target F commonTarget).symm H).onSort = raw := by
    funext s
    rw [SheafPolynomialChange.conjugateByModelIso_onSort]
    simp only [Iso.symm_hom, Iso.symm_inv]
    rw [
      polynomialOriginalReconstructionIso_inv_onSort (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A source E commonSource s,
      polynomialOriginalReconstructionIso_hom_onSort (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B target F commonTarget (i.onSort s)]
    simp only [raw, Category.assoc]
  have sameCarriers := reconstructed.trans (recovered.trans actual.symm)
  have whole := SheafPolynomialChange.ext sameCarriers
  have nativeHead : native = specFreeChartChangeEquiv (R := R)
      (S := equationTheory E₀) (T := equationTheory E₁) (m := m) (n := n)
      d₀ d₁ A B source target i H := rfl
  have reconstructedHead := congrArg (specFreeChartReconstructedChangeEquiv (R := R) (sig₀ := sig₀) (sig₁ := sig₁)
    E₀ E₁ m n d₀ d₁ (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₀) (rank := m) d₀ A source) (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₁) (rank := n) d₁ B target) (polynomialChartModelBounded (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A source) (polynomialChartModelBounded (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B target) E F commonSource commonTarget i).symm nativeHead
  exact reconstructedHead.symm.trans whole

end OriginalChangeConjugation

section IdentityComparisonCarrierReadout
variable {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m m' : S.signature.SortType → ℕ} {n n' : T.signature.SortType → ℕ}
    {dA dA' : SheafPolynomialDegreeBounds S.signature} {dB dB' : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m dA} {A' : SheafPolynomialModel X S m' dA'}
    {B : SheafPolynomialModel X T n dB} {B' : SheafPolynomialModel X T n' dB'}
    {i : Interpretation S T} {H : SheafPolynomialChange i A B} {L : SheafPolynomialChange i A' B'}

/-- Every complete fixed-theory comparison reads its original carrier square with the canonical target-sort identity removed. -/
private theorem polynomialIdentityComparison_square
    (c : SheafPolynomialChangeComparison (Iso.refl S) (Iso.refl T)
      (a := Interpretation.identity S) (b := Interpretation.identity T) rfl rfl H L
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])) :
    ∀ s, H.onSort s ≫ (c.val.2.onSort (i.onSort s)).hom = (c.val.1.onSort s).hom ≫ L.onSort s := by
  intro s
  have h := c.rawSquare s
  change H.onSort s ≫ (c.val.2.onSort (i.onSort s)).hom =
    ((c.val.1.onSort s).hom ≫ L.onSort s) ≫ 𝟙 (B'.str.carrier (i.onSort s)) at h
  exact h.trans (Category.comp_id _)

end IdentityComparisonCarrierReadout

/-- Whole right inverse likewise avoids unfolding concrete comparison constructors. -/
private theorem polynomialEquiv_rightInverse {A B : Type*} (e : A ≃ B) :
    Function.RightInverse e.symm e := e.right_inv

section MarkedOriginalComparisons
variable {R R₀ : Type u} [CommRing R] [CommRing R₀] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    [IsEmpty K.Rel] [IsEmpty K.Partial]
    {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ)

attribute [local instance] polynomialMarkedChart_emptyTheoryRelIsEmpty
  polynomialMarkedChart_emptyTheoryPartialIsEmpty

variable (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁) (dF : PrimitiveDegreeBounds K)
    (F : SheafPolynomialModel (Spec (.of R)) K.emptyTheory ρ dF.toSheaf)
    (fixedFrame : ∀ s, freeModuleSheaf (Spec (.of R)) (ρ s) ≅ F.str.carrier s)
    (A A' : SheafPolynomialModel (Spec (.of R)) (equationTheory E₀) m d₀.toSheaf)
    (B B' : SheafPolynomialModel (Spec (.of R)) (equationTheory E₁) n d₁.toSheaf)
    (a : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A)
    (a' : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A')
    (b : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B)
    (b' : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B')
    (fallbackA : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (fallbackA' : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ A'.str.carrier s)
    (fallbackB : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
    (fallbackB' : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ B'.str.carrier t)
    (H : SheafPolynomialChange i A B) (L : SheafPolynomialChange i A' B')
    (sharedH : ∀ s, H.onSort (schema.sourceNames.val.onSort s) =
      (a.onSort s).inv ≫ (b.onSort s).hom ≫ eqToHom (congrArg B.str.carrier (schema.sharedSorts s).symm))
    (sharedL : ∀ s, L.onSort (schema.sourceNames.val.onSort s) =
      (a'.onSort s).inv ≫ (b'.onSort s).hom ≫ eqToHom (congrArg B'.str.carrier (schema.sharedSorts s).symm))


/-- Every original lawful marked sheaf comparison gives the corresponding complete native GL comparison, retaining both endpoint inverses and all shared components. -/
def polynomialMarkedOriginalComparisonToNative (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) :
    NaturalLinearComparison (polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH) (polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL) where
  sourceIso := specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₀) (rank := m) d₀ d₀ A A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') C.val.val.1
  targetIso := specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₁) (rank := n) d₁ d₁ B B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') C.val.val.2
  source_fixed U _ _ s x := (polynomialMarkedComparison_fixed_iff schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier A'.str.carrier F.str.carrier a.onSort a'.onSort fixedFrame fallbackA fallbackA' C.val.val.1.onSort).1 C.property.1 U s x
  target_fixed U _ _ s x := (polynomialMarkedComparison_fixed_iff schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier B'.str.carrier F.str.carrier b.onSort b'.onSort fixedFrame fallbackB fallbackB' C.val.val.2.onSort).1 C.property.2 U s x
  comm U _ _ s x := by
    have raw : ∀ t, H.onSort t ≫ (C.val.val.2.onSort (i.onSort t)).hom =
        (C.val.val.1.onSort t).hom ≫ L.onSort t := by
      intro t
      have h := C.val.rawSquare t
      change H.onSort t ≫ (C.val.val.2.onSort (i.onSort t)).hom =
        ((C.val.val.1.onSort t).hom ≫ L.onSort t) ≫ 𝟙 (B'.str.carrier (i.onSort t)) at h
      exact h.trans (Category.comp_id _)
    have point := (polynomialFourFrameSquare_iff m n A.str.carrier A'.str.carrier B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') i.onSort H.onSort L.onSort
      (fun t => (C.val.val.1.onSort t).hom) (fun t => (C.val.val.2.onSort t).hom)).1 raw U s x
    symm
    change (specFreeChartCarrierIsoBasisEquiv n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') C.val.val.2.onSort).natural.app U (i.onSort s)
      ((specFreeChartChangeEquiv (R := R) (S := equationTheory E₀) (T := equationTheory E₁) (m := m) (n := n) d₀ d₁ A B (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) i H).val.app U s x) =
      (specFreeChartChangeEquiv (R := R) (S := equationTheory E₀) (T := equationTheory E₁) (m := m) (n := n) d₀ d₁ A' B' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') i L).val.app U s
        ((specFreeChartCarrierIsoBasisEquiv m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') C.val.val.1.onSort).natural.app U s x)
    rw [specFreeChartChangeEquiv_carriers, specFreeChartChangeEquiv_carriers,
      specFreeChartCarrierIsoBasisEquiv_natural, specFreeChartCarrierIsoBasisEquiv_natural]
    exact point

/-- Conversely every independent native GL comparison recovers an original lawful comparison on the four original actual carrier models, including the original whole shared marks. -/
def polynomialMarkedOriginalComparisonOfNative
    (c : NaturalLinearComparison (polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH) (polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL)) : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)} := by
  let sourceIso := (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₀) (rank := m) d₀ d₀ A A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA')).symm c.sourceIso
  let targetIso := (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₁) (rank := n) d₁ d₁ B B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB')).symm c.targetIso
  have sourceFamily : specFreeChartCarrierNaturalsEquiv m m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') id
      (fun s => (sourceIso.onSort s).hom) = c.sourceIso.hom :=
    (specFreeChartCarrierIsoBasisEquiv_natural m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') sourceIso.onSort).symm.trans
      (congrArg (fun z : NaturalLinearModelIso
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₀) (rank := m) d₀ A (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA))
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₀) (rank := m) d₀ A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA')) => z.toNaturalLinearStateIso.hom) ((specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₀) (rank := m) d₀ d₀ A A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA')).apply_symm_apply c.sourceIso))
  have targetFamily : specFreeChartCarrierNaturalsEquiv n n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') id
      (fun s => (targetIso.onSort s).hom) = c.targetIso.hom :=
    (specFreeChartCarrierIsoBasisEquiv_natural n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') targetIso.onSort).symm.trans
      (congrArg (fun z : NaturalLinearModelIso
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₁) (rank := n) d₁ B (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB))
        (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory E₁) (rank := n) d₁ B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB')) => z.toNaturalLinearStateIso.hom) ((specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₁) (rank := n) d₁ d₁ B B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB')).apply_symm_apply c.targetIso))
  have raw : ∀ s, H.onSort s ≫ (targetIso.onSort (i.onSort s)).hom = (sourceIso.onSort s).hom ≫ L.onSort s := by
    apply (polynomialFourFrameSquare_iff m n A.str.carrier A'.str.carrier B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') i.onSort H.onSort L.onSort
      (fun s => (sourceIso.onSort s).hom) (fun t => (targetIso.onSort t).hom)).2
    intro U inst alg s x
    rw [sourceFamily, targetFamily,
      ← specFreeChartChangeEquiv_carriers (R := R) (S := equationTheory E₀) (T := equationTheory E₁) (m := m) (n := n) d₀ d₁ A B (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) i H,
      ← specFreeChartChangeEquiv_carriers (R := R) (S := equationTheory E₀) (T := equationTheory E₁) (m := m) (n := n) d₀ d₁ A' B' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') i L]
    exact (c.comm U s x).symm
  let C : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) := SheafPolynomialChangeComparison.ofRawSquare (sourceIso, targetIso) (by
    intro s
    change H.onSort s ≫ (targetIso.onSort (i.onSort s)).hom =
      ((sourceIso.onSort s).hom ≫ L.onSort s) ≫ 𝟙 (B'.str.carrier (i.onSort s))
    exact (raw s).trans (Category.comp_id _).symm)
  refine ⟨C, ?_, ?_⟩
  · apply (polynomialMarkedComparison_fixed_iff schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier A'.str.carrier F.str.carrier a.onSort a'.onSort fixedFrame fallbackA fallbackA' sourceIso.onSort).2
    intro U inst alg s x
    rw [specFreeChartCarrierIsoBasisEquiv_natural, sourceFamily]
    exact c.source_fixed U s x
  · apply (polynomialMarkedComparison_fixed_iff schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier B'.str.carrier F.str.carrier b.onSort b'.onSort fixedFrame fallbackB fallbackB' targetIso.onSort).2
    intro U inst alg s x
    rw [specFreeChartCarrierIsoBasisEquiv_natural, targetFamily]
    exact c.target_fixed U s x

/-- The four independent actual endpoints and their original marked comparison correspond to every comparison in the existing chosen GL ambient, with whole recovery in both directions. -/
def polynomialMarkedOriginalComparisonEquiv :
    {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)} ≃ NaturalLinearComparison (polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH) (polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL) where
  toFun := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
    A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL
  invFun := polynomialMarkedOriginalComparisonOfNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
    A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL
  left_inv C := by
    apply Subtype.ext
    apply SheafPolynomialChangeComparison.ext
    apply Prod.ext
    · exact (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₀) (rank := m) d₀ d₀ A A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA')).symm_apply_apply C.val.val.1
    · exact (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₁) (rank := n) d₁ d₁ B B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB')).symm_apply_apply C.val.val.2
  right_inv c := by
    apply NaturalLinearComparison.ext
    · exact (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₀) (rank := m) d₀ d₀ A A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA')).apply_symm_apply c.sourceIso
    · exact (specFreeChartEndpointIsoEquiv (R := R) (T := equationTheory E₁) (rank := n) d₁ d₁ B B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB')).apply_symm_apply c.targetIso

/-- The original four-model comparison is normalized into the established common-carrier full GL classification itself, rather than merely supplying disconnected endpoint APIs. -/
def polynomialMarkedComparisonOnCommonCarriers
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t) :=
  (polynomialMarkedOriginalComparisonEquiv (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL).trans
    (specFreeChartComparisonEquiv (p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH) (q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL) E G source target).symm

/-- Normalizing the actual comparison into the existing full GL classification and returning recovers the whole original four-model comparison. -/
theorem polynomialMarkedComparisonOnCommonCarriers_leftInverse
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t) :
    Function.LeftInverse
      (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
        A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target).symm
      (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
        A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target) :=
  polynomialEquiv_leftInverse (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
    A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target)

/-- Every independently supplied common-carrier lawful fixed comparison is recovered as a whole, with both inverse endpoint arrows and all native square data. -/
theorem polynomialMarkedComparisonOnCommonCarriers_rightInverse
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t) :
    Function.RightInverse
      (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
        A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target).symm
      (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
        A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target) :=
  polynomialEquiv_rightInverse (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame
    A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target)

/-- Project the first endpoint through a fixed readout while both whole comparison values are still abstract. -/
private theorem polynomialPairSubtypeFirstReadout {P : Type u} {Q : Type v}
    {ok : P × Q → Prop} (c d : {x : P × Q // ok x}) (same : c = d)
    {V : Sort w} (read : P → V) : read c.val.1 = read d.val.1 :=
  congrArg (fun e : {x : P × Q // ok x} => read e.val.1) same

/-- Independently project the second endpoint before any concrete model metadata are substituted. -/
private theorem polynomialPairSubtypeSecondReadout {P : Type u} {Q : Type v}
    {ok : P × Q → Prop} (c d : {x : P × Q // ok x}) (same : c = d)
    {V : Sort w} (read : Q → V) : read c.val.2 = read d.val.2 :=
  congrArg (fun e : {x : P × Q // ok x} => read e.val.2) same

/-- Isolate the exact first raw readout proposition as a theorem, retaining the original points and comparison as local lets. -/
private theorem polynomialRawSourceFirstProp
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (s : sig₀.SortType) :
    let p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH
    let q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL
    let native := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C
    Eq (α := E s ⟶ E s)
      (((specFreeChartComparisonOfNative (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ) (d₀ := d₀) (d₁ := d₁) (p := p) (q := q) E G source target native).val.1.onSort s).hom)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m E E source source).symm native.sourceIso.toNaturalLinearStateIso.toBasisFamily) s).hom) := by
  intro p q native
  exact specFreeChartComparisonOfNative_source_hom
    (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁)
    (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ)
    (d₀ := d₀) (d₁ := d₁) (p := p) (q := q) E G source target native s

/-- Isolate exactly this original raw equality proposition, avoiding data-packet inference and unrelated intermediate proofs. -/
private theorem polynomialRawSourceSecondProp
    (E : sig₀.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (s : sig₀.SortType) :
    let native := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C
    Eq (α := E s ⟶ E s)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m E E source source).symm native.sourceIso.toNaturalLinearStateIso.toBasisFamily) s).hom)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m E E source source).symm (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') C.val.val.1.onSort)) s).hom) := by
  intro native
  have basis : native.sourceIso.toNaturalLinearStateIso.toBasisFamily =
      specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') C.val.val.1.onSort := by
    change (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') C.val.val.1.onSort).toNaturalIso.toBasisFamily = _
    exact PolynomialBasisFamily.toNaturalIso_toBasisFamily _
  exact congrArg
    (fun M : PolynomialBasisFamily R m =>
      (((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m E E source source).symm M) s).hom) basis

/-- Isolate exactly this original raw equality proposition, avoiding data-packet inference and unrelated intermediate proofs. -/
private theorem polynomialRawSourceLastProp
    (E : sig₀.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (s : sig₀.SortType) :
    Eq (α := E s ⟶ E s)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m E E source source).symm (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₀) m A.str.carrier A'.str.carrier (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') C.val.val.1.onSort)) s).hom)
      ((source s).inv ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) s).hom ≫ (C.val.val.1.onSort s).hom ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') s).inv ≫ (source s).hom) := by
  exact specFreeChartCarrierIsoBasisEquiv_reframe_hom (R := R) (sig := sig₀)
    m A.str.carrier A'.str.carrier E E (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') source source C.val.val.1.onSort s

/-- Compose only the exact OfNative raw readout conclusion through three opaque intermediate theorems, before converting back to the whole common-carrier constructor. -/
private theorem polynomialRawSourceNormalizedOfNative
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (s : sig₀.SortType) :
    let p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH
    let q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL
    let native := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C
    Eq (α := E s ⟶ E s)
      (((specFreeChartComparisonOfNative (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ) (d₀ := d₀) (d₁ := d₁) (p := p) (q := q) E G source target native).val.1.onSort s).hom)
      ((source s).inv ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) s).hom ≫ (C.val.val.1.onSort s).hom ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') s).inv ≫ (source s).hom) := by
  dsimp only
  have first := polynomialRawSourceFirstProp (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C s
  have second := polynomialRawSourceSecondProp (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E source C s
  have last := polynomialRawSourceLastProp (R := R) (R₀ := R₀) (E₀ := E₀) (E₁ := E₁) (schema := schema) (d₀ := d₀) (d₁ := d₁) (dF := dF) (F := F) (fixedFrame := fixedFrame) (A := A) (A' := A') (B := B) (B' := B') (a := a) (a' := a') (b := b) (b' := b') (fallbackA := fallbackA) (fallbackA' := fallbackA') (H := H) (L := L) E source C s
  simp only [Interpretation.identity_onSort] at first second last ⊢
  exact first.trans (second.trans last)

/-- Retain this exact target-side raw equality through an independent opaque proof. -/
private theorem polynomialRawTargetFirstProp
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (t : sig₁.SortType) :
    let p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH
    let q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL
    let native := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C
    Eq (α := G t ⟶ G t)
      (((specFreeChartComparisonOfNative (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ) (d₀ := d₀) (d₁ := d₁) (p := p) (q := q) E G source target native).val.2.onSort t).hom)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n G G target target).symm native.targetIso.toNaturalLinearStateIso.toBasisFamily) t).hom) := by
  intro p q native
  exact specFreeChartComparisonOfNative_target_hom
    (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁)
    (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ)
    (d₀ := d₀) (d₁ := d₁) (p := p) (q := q) E G source target native t

/-- Retain this exact target-side raw equality through an independent opaque proof. -/
private theorem polynomialRawTargetSecondProp
    (G : sig₁.SortType → (Spec (.of R)).Modules)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (t : sig₁.SortType) :
    let native := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C
    Eq (α := G t ⟶ G t)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n G G target target).symm native.targetIso.toNaturalLinearStateIso.toBasisFamily) t).hom)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n G G target target).symm (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') C.val.val.2.onSort)) t).hom) := by
  intro native
  have basis : native.targetIso.toNaturalLinearStateIso.toBasisFamily =
      specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') C.val.val.2.onSort := by
    change (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') C.val.val.2.onSort).toNaturalIso.toBasisFamily = _
    exact PolynomialBasisFamily.toNaturalIso_toBasisFamily _
  exact congrArg
    (fun M : PolynomialBasisFamily R n =>
      (((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n G G target target).symm M) t).hom) basis

/-- Retain this exact target-side raw equality through an independent opaque proof. -/
private theorem polynomialRawTargetLastProp
    (G : sig₁.SortType → (Spec (.of R)).Modules)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (t : sig₁.SortType) :
    Eq (α := G t ⟶ G t)
      ((((specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n G G target target).symm (specFreeChartCarrierIsoBasisEquiv (R := R) (sig := sig₁) n B.str.carrier B'.str.carrier (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') C.val.val.2.onSort)) t).hom)
      ((target t).inv ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) t).hom ≫ (C.val.val.2.onSort t).hom ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') t).inv ≫ (target t).hom) := by
  exact specFreeChartCarrierIsoBasisEquiv_reframe_hom (R := R) (sig := sig₁)
    n B.str.carrier B'.str.carrier G G (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') target target C.val.val.2.onSort t

/-- Compose the target-side OfNative raw readout before the original whole-constructor conversion. -/
private theorem polynomialRawTargetNormalizedOfNative
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (t : sig₁.SortType) :
    let p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH
    let q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL
    let native := polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C
    Eq (α := G t ⟶ G t)
      (((specFreeChartComparisonOfNative (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ) (d₀ := d₀) (d₁ := d₁) (p := p) (q := q) E G source target native).val.2.onSort t).hom)
      ((target t).inv ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) t).hom ≫ (C.val.val.2.onSort t).hom ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') t).inv ≫ (target t).hom) := by
  dsimp only
  have first := polynomialRawTargetFirstProp (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C t
  have second := polynomialRawTargetSecondProp (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL G target C t
  have last := polynomialRawTargetLastProp (R := R) (R₀ := R₀) (E₀ := E₀) (E₁ := E₁) (schema := schema) (d₀ := d₀) (d₁ := d₁) (dF := dF) (F := F) (fixedFrame := fixedFrame) (A := A) (A' := A') (B := B) (B' := B') (a := a) (a' := a') (b := b) (b' := b') (fallbackB := fallbackB) (fallbackB' := fallbackB') (H := H) (L := L) G target C t
  simp only [Interpretation.identity_onSort] at first second last ⊢
  exact first.trans (second.trans last)

/-- The whole common-carrier comparison constructor reads exactly the existing OfNative comparison, before either endpoint is projected. -/
private theorem polynomialMarkedComparisonWholeVal
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) :
    (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C).val =
      specFreeChartComparisonOfNative (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ) (d₀ := d₀) (d₁ := d₁) (p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH) (q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL) E G source target (polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C) := by
  exact specFreeChartComparisonEquiv_symm_val
    (R := R) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁)
    (E₀ := E₀) (E₁ := E₁) (i := i) (m := m) (n := n) (ρ := ρ) (d₀ := d₀) (d₁ := d₁)
    (p := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A B a b fallbackA fallbackB H sharedH)
    (q := polynomialMarkedMovingPoint (R := R) E₀ E₁ schema d₀ d₁ dF F fixedFrame A' B' a' b' fallbackA' fallbackB' L sharedL) E G source target
    (polynomialMarkedOriginalComparisonToNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL C)

/-- The complete normalized source endpoint reads the original five-factor carrier frame change, with its bound proofs absent from the raw module equality. -/
private theorem polynomialMarkedComparison_source_hom
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (s : sig₀.SortType) :
    Eq (α := E s ⟶ E s)
      ((polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C).val.val.1.onSort s).hom
      ((source s).inv ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) s).hom ≫ (C.val.val.1.onSort s).hom ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') s).inv ≫ (source s).hom) := by
  have whole := polynomialMarkedComparisonWholeVal (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C
  have point := polynomialPairSubtypeFirstReadout _ _ whole (fun e => (e.onSort s).hom)
  have normalized := polynomialRawSourceNormalizedOfNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C s
  simp only [Interpretation.identity_onSort] at point normalized ⊢
  exact point.trans normalized

/-- The complete normalized target endpoint reads the original five-factor carrier frame change, with its bound proofs absent from the raw module equality. -/
private theorem polynomialMarkedComparison_target_hom
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) (t : sig₁.SortType) :
    Eq (α := G t ⟶ G t)
      ((polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C).val.val.2.onSort t).hom
      ((target t).inv ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) t).hom ≫ (C.val.val.2.onSort t).hom ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') t).inv ≫ (target t).hom) := by
  have whole := polynomialMarkedComparisonWholeVal (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C
  have point := polynomialPairSubtypeSecondReadout _ _ whole (fun e => (e.onSort t).hom)
  have normalized := polynomialRawTargetNormalizedOfNative (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C t
  simp only [Interpretation.identity_onSort] at point normalized ⊢
  exact point.trans normalized

/-- The final whole comparison classification reads the actual original changes conjugated by the four whole model isomorphisms; its square is therefore the original model-theoretic comparison square on the common carriers, with the original shared identities and all native inverse data retained. -/
theorem polynomialMarkedComparisonOnCommonCarriers_actualSquare
    (E : sig₀.SortType → (Spec (.of R)).Modules) (G : sig₁.SortType → (Spec (.of R)).Modules)
    (source : ∀ s, freeModuleSheaf (Spec (.of R)) (m s) ≅ E s)
    (target : ∀ t, freeModuleSheaf (Spec (.of R)) (n t) ≅ G t)
    (C : {c : SheafPolynomialChangeComparison (Iso.refl (equationTheory E₀)) (Iso.refl (equationTheory E₁))
      (a := Interpretation.identity (equationTheory E₀)) (b := Interpretation.identity (equationTheory E₁))
      rfl rfl H L (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) //
      (∀ s : K.SortType, (a.onSort s).hom ≫ (c.val.1.onSort (schema.sourceNames.val.onSort s)).hom = (a'.onSort s).hom) ∧
      (∀ s : K.SortType, (b.onSort s).hom ≫ (c.val.2.onSort (schema.targetNames.val.onSort s)).hom = (b'.onSort s).hom)}) :
    let normalized := (polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target) C
    ∀ s, (SheafPolynomialChange.conjugateByModelIso (polynomialOriginalReconstructionIso (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) E source).symm (polynomialOriginalReconstructionIso (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) G target).symm H).onSort s ≫
        (normalized.val.val.2.onSort (i.onSort s)).hom =
      (normalized.val.val.1.onSort s).hom ≫
        (SheafPolynomialChange.conjugateByModelIso (polynomialOriginalReconstructionIso (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') E source).symm (polynomialOriginalReconstructionIso (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') G target).symm L).onSort s := by
  intro normalized
  let eA := polynomialOriginalReconstructionIso (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) E source
  let eA' := polynomialOriginalReconstructionIso (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') E source
  let eB := polynomialOriginalReconstructionIso (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) G target
  let eB' := polynomialOriginalReconstructionIso (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') G target
  let direct := SheafPolynomialChangeComparison.conjugateByModelIso
    eA.symm eB.symm eA'.symm eB'.symm C.val
  let actualH := SheafPolynomialChange.conjugateByModelIso eA.symm eB.symm H
  let actualK := SheafPolynomialChange.conjugateByModelIso eA'.symm eB'.symm L
  have original := polynomialIdentityComparison_square direct
  intro s
  have sourceDirect : Eq (α := E s ⟶ E s) (direct.val.1.onSort s).hom ((source s).inv ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) s).hom ≫ (C.val.val.1.onSort s).hom ≫ ((polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') s).inv ≫ (source s).hom) := by
    change eA.inv.onSort s ≫ (C.val.val.1.onSort s).hom ≫ eA'.hom.onSort s = _
    dsimp only [eA, eA']
    rw [polynomialOriginalReconstructionIso_inv_onSort (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A.str.carrier F.str.carrier a.onSort fixedFrame fallbackA) E source s,
      polynomialOriginalReconstructionIso_hom_onSort (R := R) (sig := sig₀) (I := I₀) E₀ m d₀ A' (polynomialMarkedFrame schema.sourceNames m ρ (polynomialMarkedSourceRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) A'.str.carrier F.str.carrier a'.onSort fixedFrame fallbackA') E source s]
    simp only [Category.assoc]
  have targetDirect : Eq (α := G (i.onSort s) ⟶ G (i.onSort s)) (direct.val.2.onSort (i.onSort s)).hom ((target (i.onSort s)).inv ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) (i.onSort s)).hom ≫ (C.val.val.2.onSort (i.onSort s)).hom ≫ ((polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') (i.onSort s)).inv ≫ (target (i.onSort s)).hom) := by
    change eB.inv.onSort (i.onSort s) ≫ (C.val.val.2.onSort (i.onSort s)).hom ≫ eB'.hom.onSort (i.onSort s) = _
    dsimp only [eB, eB']
    rw [polynomialOriginalReconstructionIso_inv_onSort (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B.str.carrier F.str.carrier b.onSort fixedFrame fallbackB) G target (i.onSort s),
      polynomialOriginalReconstructionIso_hom_onSort (R := R) (sig := sig₁) (I := I₁) E₁ n d₁ B' (polynomialMarkedFrame schema.targetNames n ρ (polynomialMarkedTargetRanks (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ) E₀ E₁ schema) B'.str.carrier F.str.carrier b'.onSort fixedFrame fallbackB') G target (i.onSort s)]
    simp only [Category.assoc]
  have sourceNormalized := polynomialMarkedComparison_source_hom (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C s
  have targetNormalized := polynomialMarkedComparison_target_hom (R := R) (R₀ := R₀) E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b' fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL E G source target C (i.onSort s)
  have sourceSame := sourceNormalized.trans sourceDirect.symm
  have targetSame := targetNormalized.trans targetDirect.symm
  have left := congrArg
    (fun k : G (i.onSort s) ⟶ G (i.onSort s) => (@CategoryStruct.comp ((Spec (.of R)).Modules) inferInstance (E s) (G (i.onSort s)) (G (i.onSort s)) (actualH.onSort s) k)) targetSame
  have right := congrArg
    (fun k : E s ⟶ E s => (@CategoryStruct.comp ((Spec (.of R)).Modules) inferInstance (E s) (E s) (G (i.onSort s)) k (actualK.onSort s))) sourceSame
  have raw : Eq (α := E s ⟶ G (i.onSort s))
      (@CategoryStruct.comp ((Spec (.of R)).Modules) inferInstance (E s) (G (i.onSort s)) (G (i.onSort s)) (actualH.onSort s) (direct.val.2.onSort (i.onSort s)).hom)
      (@CategoryStruct.comp ((Spec (.of R)).Modules) inferInstance (E s) (E s) (G (i.onSort s)) (direct.val.1.onSort s).hom (actualK.onSort s)) := original s
  exact left.trans (raw.trans right.symm)

end MarkedOriginalComparisons

/-- The original actual marked shared arrow retains its whole equality under every geometric pullback, including its original target-sort transport. -/
private theorem polynomialMarkedShared_pullback {X Y : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    {i : Interpretation S T} (H : SheafPolynomialChange i A B) (f : Y ⟶ X)
    {s : S.signature.SortType} {t : T.signature.SortType} (same : i.onSort s = t)
    {F : X.Modules} (a : F ≅ A.str.carrier s) (b : F ≅ B.str.carrier t)
    (shared : H.onSort s = a.inv ≫ b.hom ≫ eqToHom (congrArg B.str.carrier same.symm)) :
    (H.pullback f).onSort s = ((Scheme.Modules.pullback f).mapIso a).inv ≫
      ((Scheme.Modules.pullback f).mapIso b).hom ≫
        eqToHom (congrArg (B.pullback f).str.carrier same.symm) := by
  simpa only [SheafPolynomialChange.pullback_onSort, CategoryTheory.Functor.map_comp, eqToHom_map] using
    congrArg (Scheme.Modules.pullback f).map shared

/-- The original chosen closed inclusion makes the shared carrier family finite without an independent finite-vocabulary premise. -/
private theorem polynomialSharedSort_finite {R : Type u} [CommRing R] {S T : Theory.{u}}
    {K : Signature.{u}} [Finite S.signature.SortType] {i : Interpretation S T}
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R i m n K ρ) : Finite K.SortType :=
  Finite.of_injective schema.sourceNames.val.onSort schema.sourceNames.property.1

/-- Finite original shared sorts give precisely the same finite sort family in the empty-Law presentation. -/
private theorem polynomialSharedEmptyTheory_finite {K : Signature.{u}} (finite : Finite K.SortType) :
    Finite K.emptyTheory.signature.SortType := finite

section MarkedSpectrumComparisons
variable (R : CommRingCat.{u}) {R₀ : Type u} [CommRing R₀] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ)
    [IsEmpty K.Rel] [IsEmpty K.Partial]
    [IsEmpty K.emptyTheory.signature.Rel] [IsEmpty K.emptyTheory.signature.Partial]
    (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁) (dF : PrimitiveDegreeBounds K)
    (F : SheafPolynomialModel (Spec R) K.emptyTheory ρ dF.toSheaf)
    (A A' : SheafPolynomialModel (Spec R) (equationTheory E₀) m d₀.toSheaf)
    (B B' : SheafPolynomialModel (Spec R) (equationTheory E₁) n d₁.toSheaf)
    (a : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A)
    (a' : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A')
    (b : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B)
    (b' : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B')
    (H : SheafPolynomialChange i A B) (L : SheafPolynomialChange i A' B')
    (sharedH : ∀ s, H.onSort (schema.sourceNames.val.onSort s) =
      (a.onSort s).inv ≫ (b.onSort s).hom ≫ eqToHom (congrArg B.str.carrier (schema.sharedSorts s).symm))
    (sharedL : ∀ s, L.onSort (schema.sourceNames.val.onSort s) =
      (a'.onSort s).inv ≫ (b'.onSort s).hom ≫ eqToHom (congrArg B'.str.carrier (schema.sharedSorts s).symm))


/-- Four independent actual endpoint models on an arbitrary spectrum generate the existing common-carrier whole comparison classification. Every fixed primitive value comes from the original actual shared model; the schema contributes its original closed names and prescribed rank and sort identifications. -/
def polynomialMarkedSpectrumComparisons
    (fixedFrame : ∀ s, freeModuleSheaf (Spec R) (ρ s) ≅ F.str.carrier s)
    (fallbackA : ∀ s, freeModuleSheaf (Spec R) (m s) ≅ A.str.carrier s)
    (fallbackA' : ∀ s, freeModuleSheaf (Spec R) (m s) ≅ A'.str.carrier s)
    (fallbackB : ∀ t, freeModuleSheaf (Spec R) (n t) ≅ B.str.carrier t)
    (fallbackB' : ∀ t, freeModuleSheaf (Spec R) (n t) ≅ B'.str.carrier t) :=
  polynomialMarkedComparisonOnCommonCarriers (R := R) (R₀ := R₀) (sig₀ := sig₀) (sig₁ := sig₁) (K := K)
    (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ)
    E₀ E₁ schema d₀ d₁ dF F fixedFrame A A' B B' a a' b b'
    fallbackA fallbackA' fallbackB fallbackB' H L sharedH sharedL
    (fun s => freeModuleSheaf (Spec R) (m s)) (fun t => freeModuleSheaf (Spec R) (n t))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _)

end MarkedSpectrumComparisons

section LocalMarkedComparisons
variable {X : Scheme.{u}} {R₀ : Type u} [CommRing R₀] {sig₀ sig₁ K : Signature.{u}}
    [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
    [Finite sig₀.SortType] [Finite sig₁.SortType]
    {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀) (E₁ : I₁ → ActualPolynomialEquation sig₁)
    {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
    {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
    (schema : MovingFixedData R₀ i m n K ρ)
    [IsEmpty K.emptyTheory.signature.Rel] [IsEmpty K.emptyTheory.signature.Partial]
    (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁) (dF : PrimitiveDegreeBounds K)
    (F : SheafPolynomialModel X K.emptyTheory ρ dF.toSheaf)
    (A A' : SheafPolynomialModel X (equationTheory E₀) m d₀.toSheaf)
    (B B' : SheafPolynomialModel X (equationTheory E₁) n d₁.toSheaf)
    (a : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A)
    (a' : SheafPolynomialEndpointIso (schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) F A')
    (b : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B)
    (b' : SheafPolynomialEndpointIso (schema.targetNames.val.toInterpretation (T := equationTheory E₁)) F B')
    (H : SheafPolynomialChange i A B) (L : SheafPolynomialChange i A' B')
    (sharedH : ∀ s, H.onSort (schema.sourceNames.val.onSort s) =
      (a.onSort s).inv ≫ (b.onSort s).hom ≫ eqToHom (congrArg B.str.carrier (schema.sharedSorts s).symm))
    (sharedL : ∀ s, L.onSort (schema.sourceNames.val.onSort s) =
      (a'.onSort s).inv ≫ (b'.onSort s).hom ≫ eqToHom (congrArg B'.str.carrier (schema.sharedSorts s).symm))

/-- On every member of the actual five-family common affine frame cover, all original four-endpoint marked comparisons correspond to the existing full GL comparisons on common native free carriers in both whole directions. -/
def polynomialLocalMarkedComparisons :=
  letI : IsEmpty K.Rel := polynomialNamedRelIsEmpty schema.sourceNames
  letI : IsEmpty K.Partial := polynomialNamedPartialIsEmpty schema.sourceNames
  let finiteShared : Finite K.SortType := polynomialSharedSort_finite (R := R₀) (S := equationTheory E₀) (T := equationTheory E₁) (K := K) (i := i) (m := m) (n := n) (ρ := ρ) schema
  letI : Finite K.SortType := finiteShared
  letI : Finite K.emptyTheory.signature.SortType := by
    change Finite K.SortType
    exact finiteShared
  fun (r : (polynomialComparisonFixedFrameCover (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F).I₀) =>
  let cover := polynomialComparisonFixedFrameCover (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F
  let f := cover.f r
  let fixedFrame := polynomialComparisonSharedFrame (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F r
  let localSource := SheafPolynomialEndpointIso.pullback
    (X := X) (Y := Spec (cover.X r)) (S := K.emptyTheory) (T := equationTheory E₀)
    (m := ρ) (n := m) (dA := dF.toSheaf) (dB := d₀.toSheaf)
    (A := F) (B := A) (i := schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) f a
  let localSourcePrime := SheafPolynomialEndpointIso.pullback
    (X := X) (Y := Spec (cover.X r)) (S := K.emptyTheory) (T := equationTheory E₀)
    (m := ρ) (n := m) (dA := dF.toSheaf) (dB := d₀.toSheaf)
    (A := F) (B := A') (i := schema.sourceNames.val.toInterpretation (T := equationTheory E₀)) f a'
  let localTarget := SheafPolynomialEndpointIso.pullback
    (X := X) (Y := Spec (cover.X r)) (S := K.emptyTheory) (T := equationTheory E₁)
    (m := ρ) (n := n) (dA := dF.toSheaf) (dB := d₁.toSheaf)
    (A := F) (B := B) (i := schema.targetNames.val.toInterpretation (T := equationTheory E₁)) f b
  let localTargetPrime := SheafPolynomialEndpointIso.pullback
    (X := X) (Y := Spec (cover.X r)) (S := K.emptyTheory) (T := equationTheory E₁)
    (m := ρ) (n := n) (dA := dF.toSheaf) (dB := d₁.toSheaf)
    (A := F) (B := B') (i := schema.targetNames.val.toInterpretation (T := equationTheory E₁)) f b'
  polynomialMarkedSpectrumComparisons (R := cover.X r) (R₀ := R₀)
    (sig₀ := sig₀) (sig₁ := sig₁) (K := K) (I₀ := I₀) (I₁ := I₁) (i := i) (m := m) (n := n) (ρ := ρ)
    E₀ E₁ schema d₀ d₁ dF (F.pullback f)
    (A.pullback f) (A'.pullback f) (B.pullback f) (B'.pullback f)
    localSource localSourcePrime localTarget localTargetPrime
    (H.pullback f) (L.pullback f)
    (fun s => polynomialMarkedShared_pullback H f (schema.sharedSorts s) (a.onSort s) (b.onSort s) (sharedH s))
    (fun s => polynomialMarkedShared_pullback L f (schema.sharedSorts s) (a'.onSort s) (b'.onSort s) (sharedL s))
    fixedFrame
    (polynomialComparisonSourceFrame (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F r)
    (polynomialComparisonSourcePrimeFrame (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F r)
    (polynomialComparisonTargetFrame (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F r)
    (polynomialComparisonTargetPrimeFrame (X := X) (S₀ := equationTheory E₀) (T₀ := equationTheory E₁) (S₁ := equationTheory E₀) (T₁ := equationTheory E₁) (U := K.emptyTheory)
    (m₀ := m) (n₀ := n) (m₁ := m) (n₁ := n) (ρ := ρ)
    (dA₀ := d₀.toSheaf) (dB₀ := d₁.toSheaf) (dA₁ := d₀.toSheaf) (dB₁ := d₁.toSheaf) (dF := dF.toSheaf) A B A' B' F r)

end LocalMarkedComparisons

end SHIGURE.PolynomialRealizations
