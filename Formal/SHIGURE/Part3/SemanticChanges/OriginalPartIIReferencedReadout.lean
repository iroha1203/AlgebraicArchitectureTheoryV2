import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveDirectRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedChanges
import Formal.SHIGURE.Part3.SemanticChanges.ReferencedPrimitiveModels

/-!
# Shared reference coordinates in the original Part II readouts

The fixed components come from two independent identifications of the
whole retained model with the common reference. Only the variable
components are assigned. The model category is kept throughout, so
constructing a preserving map also retains the Law-model conditions
on its two endpoints.
-/

open CategoryTheory

universe j jh o h

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

section References

variable {C I N E K : Type*} [Category* C] [Category* E] [Category* K]

/-- A model-level realization of the retained names. The faithful carrier
functor reads the entire retained model category. -/
structure FixedCoordinates (carriers : E ⥤ (I → C)) (reduct : E ⥤ K) (name : N → I) where
  names_injective : Function.Injective name
  fixedCarriers : K ⥤ (N → C)
  faithful : fixedCarriers.Faithful
  retains : PrimitiveDirectRestriction.Retains carriers fixedCarriers reduct name

namespace FixedCoordinates

variable {carriers : E ⥤ (I → C)} {reduct : E ⥤ K} {name : N → I} {M : K}
variable (D : FixedCoordinates carriers reduct name)

/-- The component determined by the two identifications with the whole
common model, expressed in the two carrier coordinates. -/
def fixedValue (A B : ReferencedPrimitiveModel reduct M) (n : N) :
    carriers.obj A.endpoint (name n) ⟶ carriers.obj B.endpoint (name n) :=
  eqToHom (D.retains.carrier A.endpoint n).symm ≫
    D.fixedCarriers.map (ReferencedPrimitiveModel.identify A B).hom n ≫
      eqToHom (D.retains.carrier B.endpoint n)

/-- Preserving the whole common model is detected by all its named
components because the retained carrier functor is faithful. -/
theorem fixes_iff_named (A B : ReferencedPrimitiveModel reduct M) (f : A.endpoint ⟶ B.endpoint) :
    ReferencedPrimitiveModel.Fixes A B f ↔
      ∀ n, carriers.map f (name n) = D.fixedValue A B n := by
  let g := (ReferencedPrimitiveModel.identify A B).hom
  have hg : g ≫ B.reference.hom = A.reference.hom := by
    change (A.reference.hom ≫ B.reference.inv) ≫ B.reference.hom = A.reference.hom
    simp
  have hf : ReferencedPrimitiveModel.Fixes A B f ↔ reduct.map f = g := by
    unfold ReferencedPrimitiveModel.Fixes
    rw [← hg]
    exact ⟨(cancel_mono B.reference.hom).mp, fun e => congrArg (· ≫ B.reference.hom) e⟩
  rw [hf]
  constructor
  · intro e n
    have t := D.retains.map_carrier f n
    rw [e] at t
    change carriers.map f (name n) = eqToHom (D.retains.carrier A.endpoint n).symm ≫
      D.fixedCarriers.map g n ≫ eqToHom (D.retains.carrier B.endpoint n)
    rw [t, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · intro e
    letI := D.faithful
    apply D.fixedCarriers.map_injective
    funext n
    apply (cancel_mono (eqToHom (D.retains.carrier B.endpoint n))).mp
    rw [D.retains.map_carrier, e n]
    change eqToHom (D.retains.carrier A.endpoint n) ≫
      eqToHom (D.retains.carrier A.endpoint n).symm ≫
        D.fixedCarriers.map g n ≫ eqToHom (D.retains.carrier B.endpoint n) = _
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end FixedCoordinates

variable {name : N → I}

/-- The independent source variables consist of the unretained sorts. -/
abbrev VariableSort (name : N → I) := {s : I // s ∉ Set.range name}

/-- A value for every independent variable, in the actual carrier categories. -/
abbrev Values (name : N → I) (X Y : I → C) :=
  ∀ s : VariableSort name, X s.val ⟶ Y s.val

/-- Complete the variable assignment using the prescribed retained coordinates. -/
def complete {X Y : I → C} (fixed : ∀ n, X (name n) ⟶ Y (name n))
    (H : Values name X Y) : X ⟶ Y := by
  classical
  intro s
  by_cases hs : s ∈ Set.range name
  · exact hs.choose_spec ▸ fixed hs.choose
  · exact H ⟨s, hs⟩

/-- Completion reads the unique retained name at each named position. -/
theorem complete_named {X Y : I → C} (inj : Function.Injective name)
    (fixed : ∀ n, X (name n) ⟶ Y (name n)) (H : Values name X Y) (n : N) :
    complete fixed H (name n) = fixed n := by
  classical
  have hn : name n ∈ Set.range name := ⟨n, rfl⟩
  have atName (m : N) (e : name m = name n) :
      (e ▸ fixed m : X (name n) ⟶ Y (name n)) = fixed n := by
    obtain rfl := inj e
    rfl
  unfold complete
  rw [dif_pos hn]
  exact atName _ (Classical.choose_spec hn)

/-- Completion preserves each supplied variable. -/
theorem complete_variable {X Y : I → C}
    (fixed : ∀ n, X (name n) ⟶ Y (name n)) (H : Values name X Y) (s : VariableSort name) :
    complete fixed H s.val = H s := by
  classical
  simp only [complete, dif_neg s.property]

end References

section Strict

variable {C I N E E' K : Type*} [Category* C] [Category* E] [Category* E'] [Category* K]
variable {carriers : E ⥤ (I → C)} {L : E ⥤ K} {R : E' ⥤ K} {name : N → I}
variable {P : E' ⥤ E} {M : K}

variable (D : FixedCoordinates carriers L name) (c : P ⋙ L ≅ R)

/-- Actual theory pullback with the target reference composed into the same
retained semantic structure. -/
abbrev referencedPullback (M : K) := ReferencedPrimitiveModel.lift P c M

/-- A primitive family with independent retained-reference coordinates. -/
abbrev Equations (M : K) :=
  ∀ (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M),
    Values name (carriers.obj A.endpoint) (carriers.obj (P.obj B.endpoint)) → Prop

variable {D c} (eqs : Equations (carriers := carriers) (name := name) (P := P) (L := L) (R := R) M)

/-- Source and target are independent referenced Law models even when the
coefficient object and the theory arrow are fixed. -/
abbrev Symbols (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M) :=
  {H // eqs A B H}

/-- The local semantic calculation used by both original Part II modes.
For each mode it is proved from the six native stage equations. -/
abbrev HasPreservingMaps :=
  ∀ (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M) (H),
    eqs A B H ↔ ∃ f : A.endpoint ⟶ P.obj B.endpoint, carriers.map f =
      complete (D.fixedValue A ((referencedPullback c M).obj B)) H

variable (D c)

/-- Reading an actual referenced morphism and completing its variable part
returns all the original components. -/
theorem complete_of_hom (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M)
    (f : A ⟶ (referencedPullback c M).obj B) :
    complete (D.fixedValue A ((referencedPullback c M).obj B)) (fun s => carriers.map f.val s.val) =
      carriers.map f.val := by
  funext s
  by_cases hs : s ∈ Set.range name
  · obtain ⟨n, rfl⟩ := hs
    rw [complete_named D.names_injective]
    exact ((D.fixes_iff_named A _ f.val).mp f.property n).symm
  · exact complete_variable _ _ ⟨s, hs⟩

variable (realizes : HasPreservingMaps (D := D) (c := c) eqs)

/-- Evaluate a variable assignment in the actual referenced model category. -/
def evaluate (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M)
    (H : Symbols eqs A B) : A ⟶ (referencedPullback c M).obj B := by
  let witness := (realizes A B H.val).mp H.property
  refine ⟨witness.choose, (D.fixes_iff_named A _ _).mpr ?_⟩
  intro n
  rw [witness.choose_spec]
  exact complete_named D.names_injective _ _ n

/-- Evaluation has exactly the completed family, on all carrier components. -/
theorem evaluate_components (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M)
    (H : Symbols eqs A B) :
    carriers.map (evaluate D c eqs realizes A B H).val =
      complete (D.fixedValue A ((referencedPullback c M).obj B)) H.val :=
  ((realizes A B H.val).mp H.property).choose_spec

/-- In particular, evaluation retains each of the original variable symbols. -/
theorem evaluate_variable (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M)
    (H : Symbols eqs A B) (s : VariableSort name) :
    carriers.map (evaluate D c eqs realizes A B H).val s.val = H.val s := by
  rw [evaluate_components]
  exact complete_variable _ _ s

/-- Read every allowable model map by projecting to the independent variables. -/
def recover (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M)
    (f : A ⟶ (referencedPullback c M).obj B) : Symbols eqs A B :=
  ⟨fun s => carriers.map f.val s.val,
    (realizes A B _).mpr ⟨f.val, (complete_of_hom D c A B f).symm⟩⟩

variable [carriers.Faithful]

/-- The original equations present the whole referenced Hom, including maps
that have no inverse. -/
def strictHomEquiv (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M) :
    Symbols eqs A B ≃ (A ⟶ (referencedPullback c M).obj B) where
  toFun := evaluate D c eqs realizes A B
  invFun := recover D c eqs realizes A B
  left_inv H := Subtype.ext (funext (evaluate_variable D c eqs realizes A B H))
  right_inv f := by
    apply Subtype.ext
    apply carriers.map_injective
    rw [evaluate_components]
    exact complete_of_hom D c A B f

/-- The test compares the independent variables against both endpoint
isomorphisms. On the right the actual theory pullback acts on the target map. -/
def VariableSquare {A A' : ReferencedPrimitiveModel L M} {B B' : ReferencedPrimitiveModel R M}
    (H : Symbols eqs A B) (H' : Symbols eqs A' B') (a : A ≅ A') (b : B ≅ B') : Prop :=
  ∀ s : VariableSort name, carriers.map a.hom.val s.val ≫ H'.val s =
    H.val s ≫ carriers.map (P.map b.hom.val) s.val

/-- The fixed components in a square agree because both composites preserve
the common reference. The remaining comparison is exactly on the original
variable families. -/
theorem variableSquare_iff {A A' : ReferencedPrimitiveModel L M}
    {B B' : ReferencedPrimitiveModel R M}
    (H : Symbols eqs A B) (H' : Symbols eqs A' B') (a : A ≅ A') (b : B ≅ B') :
    VariableSquare eqs H H' a b ↔
      a.hom ≫ evaluate D c eqs realizes A' B' H' =
        evaluate D c eqs realizes A B H ≫ (referencedPullback c M).map b.hom := by
  let f := evaluate D c eqs realizes A B H
  let g := evaluate D c eqs realizes A' B' H'
  let l : A ⟶ (referencedPullback c M).obj B' := a.hom ≫ g
  let r : A ⟶ (referencedPullback c M).obj B' := f ≫ (referencedPullback c M).map b.hom
  have atVariable (s : VariableSort name) :
      (carriers.map l.val s.val = carriers.map r.val s.val) ↔
        carriers.map a.hom.val s.val ≫ H'.val s =
          H.val s ≫ carriers.map (P.map b.hom.val) s.val := by
    change carriers.map (a.hom.val ≫ g.val) s.val =
      carriers.map (f.val ≫ P.map b.hom.val) s.val ↔ _
    rw [Functor.map_comp, Functor.map_comp]
    change carriers.map a.hom.val s.val ≫ carriers.map g.val s.val =
      carriers.map f.val s.val ≫ carriers.map (P.map b.hom.val) s.val ↔ _
    rw [evaluate_variable D c eqs realizes A' B' H' s, evaluate_variable D c eqs realizes A B H s]
  change VariableSquare eqs H H' a b ↔ l = r
  constructor
  · intro e
    apply Subtype.ext
    apply carriers.map_injective
    funext s
    by_cases hs : s ∈ Set.range name
    · obtain ⟨n, rfl⟩ := hs
      exact (((D.fixes_iff_named A _ l.val).mp l.property) n).trans
        (((D.fixes_iff_named A _ r.val).mp r.property) n).symm
    · exact (atVariable ⟨s, hs⟩).mpr (e ⟨s, hs⟩)
  · intro e s
    exact (atVariable s).mp (congrArg (fun f : A ⟶ (referencedPullback c M).obj B' =>
      carriers.map f.val s.val) e)

/-- All invertible comparisons of two evaluated arrows are recovered from
their two endpoint isomorphisms and the independent variable square. -/
def comparisonHomEquiv {A A' : ReferencedPrimitiveModel L M}
    {B B' : ReferencedPrimitiveModel R M} (H : Symbols eqs A B) (H' : Symbols eqs A' B') :
    {p : (A ≅ A') × (B ≅ B') // VariableSquare eqs H H' p.1 p.2} ≃
      ((⟨⟨A, B, evaluate D c eqs realizes A B H⟩⟩ :
        Core (Comma (𝟭 (ReferencedPrimitiveModel L M)) (referencedPullback c M))) ⟶
        ⟨⟨A', B', evaluate D c eqs realizes A' B' H'⟩⟩) where
  toFun p := ⟨Comma.isoMk p.val.1 p.val.2 ((variableSquare_iff D c eqs realizes H H' _ _).mp p.property)⟩
  invFun f := ⟨(Comma.leftIso f.iso, Comma.rightIso f.iso),
    (variableSquare_iff D c eqs realizes H H' _ _).mpr f.iso.hom.w⟩
  left_inv _ := by
    apply Subtype.ext
    apply Prod.ext <;> apply Iso.ext <;> rfl
  right_inv _ := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl

/-- A fixed-interpretation object carries only its two referenced models
and its original variable symbols. -/
abbrev Mixed :=
  Σ A : ReferencedPrimitiveModel L M, Σ B : ReferencedPrimitiveModel R M, Symbols eqs A B

/-- Read the original variable symbols in the actual referenced comma category. -/
def readObject (x : Mixed eqs) :
    Core (Comma (𝟭 (ReferencedPrimitiveModel L M)) (referencedPullback c M)) :=
  ⟨⟨x.1, x.2.1, evaluate D c eqs realizes x.1 x.2.1 x.2.2⟩⟩

/-- The comparisons are the endpoint isomorphisms characterized before
evaluation by `comparisonHomEquiv`. -/
abbrev Comparisons := InducedCategory _ (readObject D c eqs realizes)

/-- Evaluation of the entire fixed-interpretation comparison groupoid. -/
def readout : Comparisons D c eqs realizes ⥤
    Core (Comma (𝟭 (ReferencedPrimitiveModel L M)) (referencedPullback c M)) := inducedFunctor _

/-- Every semantic object has a readout with exactly its given endpoints.
All comparison arrows are retained by the induced category. -/
theorem readout_isEquivalence : (readout D c eqs realizes).IsEquivalence := by
  refine {
    faithful := (fullyFaithfulInducedFunctor _).faithful
    full := (fullyFaithfulInducedFunctor _).full
    essSurj := (readout D c eqs realizes).essSurj_of_surj ?_
  }
  rintro ⟨⟨A, B, f⟩⟩
  let e := strictHomEquiv D c eqs realizes A B
  refine ⟨⟨A, B, e.symm f⟩, ?_⟩
  exact congrArg (fun g : A ⟶ (referencedPullback c M).obj B =>
    (⟨⟨A, B, g⟩⟩ : Core (Comma (𝟭 (ReferencedPrimitiveModel L M)) (referencedPullback c M))))
      (e.apply_symm_apply f)

end Strict

end SHIGURE.SemanticChanges.OriginalPartII
