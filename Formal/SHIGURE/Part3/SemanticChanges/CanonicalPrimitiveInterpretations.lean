import Formal.SHIGURE.Part3.SemanticChanges.ActualPrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.GenuineGuardedProgramTerms
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonSquares
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveReducts
import Formal.SHIGURE.Part3.SemanticChanges.WrittenComparisonEquations

/-!
# Preserving maps and comparisons in common reference coordinates

Construction 7.5 compares the evaluated primitive diagrams of independent
endpoints. Once each model carries a reference on the shared structure,
its actual category only admits maps preserving that reference. The square
calculation below works in this category with arbitrary reference isomorphisms.

## Implementation notes

Diagram agreement acts on the five primitive projections before choosing any
component family. The same factor through the partial domain computes the
partial value. Commutativity on the raw carrier maps uses the action of the
actual theory functor on maps.
-/

open CategoryTheory

universe u v w t₀ t₁ h d k z

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open PrimitiveComparisonSquares

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁}

/-- The primitive equations on an actual model give the ordinary preserving-map
condition. Monicity identifies any domain factor with the semantic witness. -/
private theorem equations_at_model {X Y : O₀} (H : ∀ s, r₀.carrier X s ⟶ r₀.carrier Y s) :
    EvaluatedDiagramEquations r₀ (primitiveAt r₀ X) (primitiveAt r₀ Y) H ↔ r₀.Preserves H := by
  constructor
  · intro e
    exact ⟨e.total, e.relation, e.partialQuantity, e.quantity⟩
  · intro e
    refine ⟨e.total, e.relation, ?_, ?_, e.quantity⟩
    · intro p
      obtain ⟨k, hk, _⟩ := e.partialOp p
      exact ⟨k, hk⟩
    · intro p k hk
      obtain ⟨j, hj, hv⟩ := e.partialOp p
      have same : k = j := (cancel_mono (r₀.domain Y p).arrow).mp (hk.trans hj.symm)
      exact same.symm ▸ hv

/-- On an independently evaluated diagram, pointwise comparison of the
primitive data yields preservation of the corresponding actual model. -/
theorem equations_iff_preserves {A B : O₀} {Y : S.SortType → C}
    (same : r₀.carrier B = Y) (target : PrimitiveDiagram r₀ Y)
    (agree : PrimitiveDiagramAgreement r₀ (PrimitiveDiagram.reindex r₀ same (primitiveAt r₀ B)) target)
    (H : ∀ s, r₀.carrier A s ⟶ Y s) :
    EvaluatedDiagramEquations r₀ (primitiveAt r₀ A) target H ↔
      r₀.Preserves (fun s => H s ≫ eqToHom (congrFun same s).symm) := by
  subst Y
  constructor
  · intro e
    have raw := e.changeTarget agree.symm
    simpa only [eqToHom_refl, Category.comp_id] using (equations_at_model H).mp raw
  · intro e
    have sem : r₀.Preserves H := by simpa only [eqToHom_refl, Category.comp_id] using e
    exact ((equations_at_model H).mpr sem).changeTarget agree

variable {K : Type k} [Category.{z} K] {L : r₀.Category ⥤ K} {R : r₁.Category ⥤ K}
variable {M : K} {P : r₁.Category ⥤ r₀.Category} {σ : S.SortType → T.SortType}
variable (c : P ⋙ L ≅ R) (car : PullbackCarrierIdentification r₀ r₁ P σ)
variable (pull_map : PullbackCarrierMapLaw r₀ r₁ P σ car)

include pull_map in
/-- The raw all-sort equation can be tested before forgetting the shared
reference. Both endpoints of the resulting square are referenced model maps. -/
theorem referenced_rawSquare_iff
    {A A' : ReferencedPrimitiveModel L M} {B B' : ReferencedPrimitiveModel R M}
    {h : A ⟶ (ReferencedPrimitiveModel.lift P c M).obj B}
    {h' : A' ⟶ (ReferencedPrimitiveModel.lift P c M).obj B'}
    {H : RawCarrierFamily r₀ r₁ σ A.endpoint B.endpoint}
    {H' : RawCarrierFamily r₀ r₁ σ A'.endpoint B'.endpoint}
    (hh : RepresentsRawFamily car h.val H) (hh' : RepresentsRawFamily car h'.val H')
    (a : A ≅ A') (b : B ≅ B') :
    RawSquare H H' ((ReferencedPrimitiveModel.forget L M).mapIso a)
      ((ReferencedPrimitiveModel.forget R M).mapIso b) ↔
      a.hom ≫ h' = h ≫ (ReferencedPrimitiveModel.lift P c M).map b.hom := by
  have sq := rawSquare_iff_semanticSquare car pull_map hh hh'
    ((ReferencedPrimitiveModel.forget L M).mapIso a)
    ((ReferencedPrimitiveModel.forget R M).mapIso b)
  exact sq.trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

end SHIGURE.SemanticChanges.CanonicalPrimitive

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open PrimitiveComparisonSquares

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁} {N : Type k}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁}
variable {sh : SharedSignature S T} {rk : StructureRule.{u,v,w,k,h,d} sh.signature C N}
variable {DL : SupportedInputComparison rk r₀ sh.left.onSort}
variable {DR : SupportedInputComparison rk r₁ sh.right.onSort}
variable (L : NamedPrimitiveReduct.Realization r₀ rk sh.left DL)
variable (R : NamedPrimitiveReduct.Realization r₁ rk sh.right DR)
variable {P : r₁.Category ⥤ r₀.Category} {σ : S.SortType → T.SortType}

/-- Setting 7.1 at the shared primitive signature. The natural isomorphism
compares the two actual reducts. Its components express the prescribed
identification of their carriers, including the sort translation. -/
structure SharedPullback (car : PullbackCarrierIdentification r₀ r₁ P σ) where
  closed : sh.IsSubsignature
  names : sh.FixesSorts σ
  comparison : P ⋙ L.reduct ≅ R.reduct
  component (B : r₁.Category) (s : sh.signature.SortType) :
    (comparison.hom.app B).val s ≫ eqToHom ((R.carrier B s).trans
      (congrArg (r₁.carrier B) (names s).symm)) =
      eqToHom ((L.carrier (P.obj B) s).trans (car B (sh.left.onSort s)))

namespace SharedPullback

variable {L R} {car : PullbackCarrierIdentification r₀ r₁ P σ}
variable (D : SharedPullback L R car) {M : rk.Category}

/-- The fixed-sort map in independent endpoint coordinates is obtained
from their two isomorphisms to the same whole primitive model. -/
def fixedValue (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M) (s : sh.signature.SortType) :
    r₀.carrier A.endpoint (sh.left.onSort s) ⟶ r₁.carrier B.endpoint (σ (sh.left.onSort s)) :=
  eqToHom (L.carrier A.endpoint s).symm ≫ (ReferencedPrimitiveModel.identify A B).hom.val s ≫
    eqToHom ((R.carrier B.endpoint s).trans (congrArg (r₁.carrier B.endpoint) (D.names s).symm))

/-- Extending a set of independent variable symbols uses the unique name
of a shared sort. Both endpoints may use nonidentity reference coordinates. -/
noncomputable def components (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val)) :
    RawCarrierFamily r₀ r₁ σ A.endpoint B.endpoint := by
  classical
  intro s
  by_cases hs : s ∈ Set.range sh.left.onSort
  · exact hs.choose_spec ▸ D.fixedValue A B hs.choose
  · exact H ⟨s, hs⟩

/-- The canonical component at a named position has exactly the two
reference coordinate maps on this position. -/
theorem components_named (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val))
    (s : sh.signature.SortType) :
    D.components A B H (sh.left.onSort s) = D.fixedValue A B s := by
  classical
  have hs : sh.left.onSort s ∈ Set.range sh.left.onSort := ⟨s, rfl⟩

  have same (k : sh.signature.SortType) (e : sh.left.onSort k = sh.left.onSort s) :
      (e ▸ D.fixedValue A B k : r₀.carrier A.endpoint (sh.left.onSort s) ⟶
        r₁.carrier B.endpoint (σ (sh.left.onSort s))) = D.fixedValue A B s := by
    obtain rfl := D.closed.1.1 e
    rfl
  unfold components
  rw [dif_pos hs]
  exact same _ (Classical.choose_spec hs)

/-- Reading a fresh variable symbol returns its independently chosen value. -/
theorem components_variable (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val))
    (s : sh.VariableSort) : D.components A B H s.val = H s := by
  classical
  simp only [components, dif_neg s.property]

/-- A model arrow preserves the common reference precisely when its retained
components are the independent endpoint reference maps. -/
theorem fixes_iff_named (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (f : A.endpoint ⟶ P.obj B.endpoint) :
    ReferencedPrimitiveModel.Fixes A ((ReferencedPrimitiveModel.lift P D.comparison M).obj B) f ↔
      ∀ s, f.val (sh.left.onSort s) ≫ eqToHom (car B.endpoint _) = D.fixedValue A B s := by
  let idAB := (ReferencedPrimitiveModel.identify A B).hom
  have ref : ReferencedPrimitiveModel.Fixes A ((ReferencedPrimitiveModel.lift P D.comparison M).obj B) f ↔
      L.reduct.map f ≫ D.comparison.hom.app B.endpoint = idAB := by
    change (L.reduct.map f ≫ D.comparison.hom.app B.endpoint ≫ B.reference.hom = A.reference.hom) ↔ _
    have cancel : idAB ≫ B.reference.hom = A.reference.hom := by
      change (A.reference.hom ≫ B.reference.inv) ≫ B.reference.hom = A.reference.hom
      simp
    rw [← cancel, ← Category.assoc]
    exact ⟨(cancel_mono B.reference.hom).mp, fun e => congrArg (fun g => g ≫ B.reference.hom) e⟩
  rw [ref]
  have atSort (s : sh.signature.SortType) :
      ((L.reduct.map f).val s ≫ (D.comparison.hom.app B.endpoint).val s) ≫
        eqToHom ((R.carrier B.endpoint s).trans (congrArg (r₁.carrier B.endpoint) (D.names s).symm)) =
      eqToHom (L.carrier A.endpoint s) ≫ f.val (sh.left.onSort s) ≫ eqToHom (car B.endpoint _) := by
    rw [Category.assoc, D.component, ← eqToHom_trans (L.carrier (P.obj B.endpoint) s)
      (car B.endpoint (sh.left.onSort s)), ← Category.assoc,
      L.map_carrier, Category.assoc]
  constructor
  · intro e s
    have ev := congrArg (fun g : L.reduct.obj A.endpoint ⟶ R.reduct.obj B.endpoint => g.val s) e
    change (L.reduct.map f).val s ≫ (D.comparison.hom.app B.endpoint).val s = idAB.val s at ev
    have eq := atSort s
    rw [ev] at eq
    unfold fixedValue
    rw [eq, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · intro e
    apply Subtype.ext
    funext s
    apply (cancel_mono (eqToHom ((R.carrier B.endpoint s).trans
      (congrArg (r₁.carrier B.endpoint) (D.names s).symm)))).mp
    change ((L.reduct.map f).val s ≫ (D.comparison.hom.app B.endpoint).val s) ≫ _ = idAB.val s ≫ _
    rw [atSort, e]
    simp only [fixedValue, idAB, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

variable (target : ∀ B : O₁, PrimitiveDiagram r₀ (r₁.carrier B ∘ σ))

/-- Construction 7.5 on independent values, with the observation clause
using the prescribed reference coordinates at its named fixed output. -/
def SixEquations (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val)) : Prop :=
  EvaluatedDiagramEquations r₀ (primitiveAt r₀ A.endpoint) (target B.endpoint) (D.components A B H) ∧
    ∀ (o : S.Total) (k : sh.signature.SortType) (e : sh.left.onSort k = (S.totalArity o).output),
      r₀.total A.endpoint o ≫ r₀.view.map (e ▸ D.fixedValue A B k) =
        (r₀.input (S.totalArity o).inputs).map (D.components A B H) ≫ (target B.endpoint).total o

/-- At a fixed observation output the named component formula turns the
ordinary total-operation equation into the required observation equation. -/
private theorem six_iff_diagram (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val)) :
    SixEquations D target A B H ↔
      EvaluatedDiagramEquations r₀ (primitiveAt r₀ A.endpoint) (target B.endpoint) (D.components A B H) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro o k e
  have fixed (s : S.SortType) (es : sh.left.onSort k = s) :
      D.components A B H s = (es ▸ D.fixedValue A B k) := by
    subst s
    exact D.components_named A B H k
  simpa only [← fixed _ e] using h.total o

variable (agree : ∀ B : O₁, PrimitiveDiagramAgreement r₀
    (PrimitiveDiagram.reindex r₀ (funext (car B)) (primitiveAt r₀ (P.obj B))) (target B))

/-- Reading all actual variables and inserting the independently prescribed
fixed coordinates reproduces every component of the given referenced map. -/
theorem components_of_hom (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (f : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B) :
    D.components A B (fun s => f.val.val s.val ≫ eqToHom (car B.endpoint s.val)) =
      (fun s => f.val.val s ≫ eqToHom (car B.endpoint s)) := by
  funext s
  by_cases hs : s ∈ Set.range sh.left.onSort
  · obtain ⟨k, rfl⟩ := hs
    rw [D.components_named]
    exact ((D.fixes_iff_named A B f.val).mp f.property k).symm
  · exact D.components_variable A B _ ⟨s, hs⟩

/-- A family satisfying the independent six equations defines an actual
semantic map, with fixed coordinates proved at its named components. -/
noncomputable def evaluate (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : {H // SixEquations D target A B H}) :
    A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B := by
  let h : A.endpoint ⟶ P.obj B.endpoint := ⟨fun s => D.components A B H.val s ≫
    eqToHom (car B.endpoint s).symm, (equations_iff_preserves (funext (car B.endpoint)) _
      (agree B.endpoint) _).mp H.property.1⟩
  refine ⟨h, (D.fixes_iff_named A B h).mpr ?_⟩
  intro k
  change (D.components A B H.val _ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, D.components_named]

/-- All variable values of the evaluated actual arrow are the originally
assigned values in the target carrier coordinates. -/
theorem evaluate_variable (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : {H // SixEquations D target A B H}) (s : sh.VariableSort) :
    (evaluate D target agree A B H).val.val s.val ≫ eqToHom (car B.endpoint s.val) = H.val s := by
  change (D.components A B H.val s.val ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, D.components_variable]

/-- Read the variable components of an arbitrary semantic arrow. Its actual
partial-domain witness supplies both the domain and the guarded-value equation. -/
noncomputable def recover (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (f : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B) :
    {H // SixEquations D target A B H} := by
  refine ⟨fun s => f.val.val s.val ≫ eqToHom (car B.endpoint s.val), ?_⟩
  apply (six_iff_diagram D target A B _).mpr
  apply (equations_iff_preserves (funext (car B.endpoint)) _ (agree B.endpoint) _).mpr
  rw [D.components_of_hom]
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using f.val.property

/-- Theorem 7.6 at fixed independent referenced endpoints, including every
noninvertible arrow in their common-reference semantic category. -/
noncomputable def strictHomEquiv (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M) :
    {H // SixEquations D target A B H} ≃
      (A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B) where
  toFun := evaluate D target agree A B
  invFun := recover D target agree A B
  left_inv H := by
    apply Subtype.ext
    funext s
    exact evaluate_variable D target agree A B H s
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    change D.components A B (fun i => f.val.val i.val ≫ eqToHom (car B.endpoint i.val)) s ≫
      eqToHom (car B.endpoint s).symm = f.val.val s
    rw [D.components_of_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

include agree in
/-- A proposed variable family satisfies the six equations precisely when
its given values occur as the carrier maps of an actual semantic arrow. -/
theorem six_iff_exists (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val)) :
    SixEquations D target A B H ↔
      ∃ f : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B,
        ∀ s : sh.VariableSort, f.val.val s.val ≫ eqToHom (car B.endpoint s.val) = H s := by
  constructor
  · intro h
    exact ⟨evaluate D target agree A B ⟨H, h⟩, evaluate_variable D target agree A B ⟨H, h⟩⟩
  · rintro ⟨f, hf⟩
    have e : (recover D target agree A B f).val = H := funext hf
    exact e ▸ (recover D target agree A B f).property

variable (pull_map : PullbackCarrierMapLaw r₀ r₁ P σ car)

/-- A comparison tests the independent variable symbols against the two
actual endpoint isomorphisms, before either change has been evaluated. -/
def VariableSquare {A A' : ReferencedPrimitiveModel L.reduct M} {B B' : ReferencedPrimitiveModel R.reduct M}
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val))
    (H' : ∀ s : sh.VariableSort, r₀.carrier A'.endpoint s.val ⟶ r₁.carrier B'.endpoint (σ s.val))
    (a : A ≅ A') (b : B ≅ B') : Prop :=
  ∀ s : sh.VariableSort, a.hom.val.val s.val ≫ H' s = H s ≫ b.hom.val.val (σ s.val)

include pull_map in
/-- The fixed part of a raw comparison is automatic because both composite
maps preserve the same reference. The variable part uses the actual map
action of the theory pullback. -/
theorem variableSquare_iff {A A' : ReferencedPrimitiveModel L.reduct M} {B B' : ReferencedPrimitiveModel R.reduct M}
    (H : {H // SixEquations D target A B H}) (H' : {H // SixEquations D target A' B' H})
    (a : A ≅ A') (b : B ≅ B') :
    VariableSquare H.val H'.val a b ↔ a.hom ≫ evaluate D target agree A' B' H' =
      evaluate D target agree A B H ≫ (ReferencedPrimitiveModel.lift P D.comparison M).map b.hom := by
  let f := evaluate D target agree A B H
  let g := evaluate D target agree A' B' H'
  have represented {X : ReferencedPrimitiveModel L.reduct M} {Y : ReferencedPrimitiveModel R.reduct M} (h : {h // SixEquations D target X Y h}) :
      RepresentsRawFamily car (evaluate D target agree X Y h).val (D.components X Y h.val) := by
    intro s
    change (_ ≫ eqToHom _) ≫ eqToHom _ = _
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have sq := referenced_rawSquare_iff D.comparison car pull_map (represented H) (represented H') a b
  constructor
  · intro e
    apply sq.mp
    intro s
    change a.hom.val.val s ≫ D.components A' B' H'.val s =
      D.components A B H.val s ≫ b.hom.val.val (σ s)
    by_cases hs : s ∈ Set.range sh.left.onSort
    · obtain ⟨k, rfl⟩ := hs
      let left : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B' := a.hom ≫ g
      let right : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B' :=
        f ≫ (ReferencedPrimitiveModel.lift P D.comparison M).map b.hom
      have fixed := ((D.fixes_iff_named A B' left.val).mp left.property k).trans
        (((D.fixes_iff_named A B' right.val).mp right.property k).symm)
      change (a.hom.val.val _ ≫ g.val.val _) ≫ eqToHom _ =
        (f.val.val _ ≫ (P.map b.hom.val).val _) ≫ eqToHom _ at fixed
      rw [Category.assoc, represented H', Category.assoc, pull_map b.hom.val,
        ← Category.assoc, represented H] at fixed
      exact fixed
    · simpa only [D.components_variable A' B' H'.val ⟨s,hs⟩,
        D.components_variable A B H.val ⟨s,hs⟩] using e ⟨s, hs⟩
  · intro e s
    have h := sq.mpr e s.val
    change a.hom.val.val s.val ≫ D.components A' B' H'.val s.val =
      D.components A B H.val s.val ≫ b.hom.val.val (σ s.val) at h
    simpa only [D.components_variable] using h

/-- Recover all comparison arrows as precisely the independent commuting
pairs in the actual referenced comma category, including both endpoints. -/
noncomputable def comparisonHomEquiv {A A' : ReferencedPrimitiveModel L.reduct M} {B B' : ReferencedPrimitiveModel R.reduct M}
    (H : {H // SixEquations D target A B H}) (H' : {H // SixEquations D target A' B' H}) :
    {p : (A ≅ A') × (B ≅ B') // VariableSquare H.val H'.val p.1 p.2} ≃
      ((⟨⟨A, B, evaluate D target agree A B H⟩⟩ :
        Core (Comma (𝟭 (ReferencedPrimitiveModel L.reduct M)) (ReferencedPrimitiveModel.lift P D.comparison M))) ⟶
        ⟨⟨A', B', evaluate D target agree A' B' H'⟩⟩) where
  toFun p := ⟨Comma.isoMk p.val.1 p.val.2 ((variableSquare_iff D target agree pull_map H H' _ _).mp p.property)⟩
  invFun f := ⟨(Comma.leftIso f.iso, Comma.rightIso f.iso),
    (variableSquare_iff D target agree pull_map H H' _ _).mpr f.iso.hom.w⟩
  left_inv _ := by
    apply Subtype.ext
    apply Prod.ext <;> apply Iso.ext <;> rfl
  right_inv _ := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl

/-- Independently chosen referenced endpoints and the values of the fresh
variables alone are the object data of Construction 7.5. -/
abbrev Mixed (M : rk.Category) :=
  Σ A : ReferencedPrimitiveModel L.reduct M, Σ B : ReferencedPrimitiveModel R.reduct M, {H // SixEquations D target A B H}

/-- Read the variable family as a preserving map of independent referenced
models, retaining its two endpoints in the comma category. -/
noncomputable def readObject (x : Mixed D target M) :
    Core (Comma (𝟭 (ReferencedPrimitiveModel L.reduct M)) (ReferencedPrimitiveModel.lift P D.comparison M)) :=
  ⟨⟨x.1, x.2.1, evaluate D target agree x.1 x.2.1 x.2.2⟩⟩

/-- The comparison category presents its arrows as actual endpoint
isomorphisms. Their independent raw characterization is `comparisonHomEquiv`. -/
abbrev Comparisons (M : rk.Category) :=
  InducedCategory (Core (Comma (𝟭 (ReferencedPrimitiveModel L.reduct M)) (ReferencedPrimitiveModel.lift P D.comparison M)))
    (readObject D target agree (M := M))

/-- The comparison functor retains the original endpoints and reads their
assigned variables as the components of the actual semantic change. -/
noncomputable def readout (M : rk.Category) : Comparisons D target agree M ⥤
    Core (Comma (𝟭 (ReferencedPrimitiveModel L.reduct M)) (ReferencedPrimitiveModel.lift P D.comparison M)) :=
  inducedFunctor _

/-- Theorem 7.6 for fixed theory interpretation with independent referenced
endpoints. Every comma object has an inverse image with exactly its endpoints. -/
theorem readout_isEquivalence (M : rk.Category) : (readout D target agree M).IsEquivalence := by
  refine { faithful := (fullyFaithfulInducedFunctor _).faithful,
           full := (fullyFaithfulInducedFunctor _).full,
           essSurj := (readout D target agree M).essSurj_of_surj ?_ }
  rintro ⟨⟨A, B, f⟩⟩
  let e := strictHomEquiv D target agree A B
  refine ⟨⟨A, B, e.symm f⟩, ?_⟩
  exact congrArg (fun g : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B =>
    (⟨⟨A, B, g⟩⟩ : Core (Comma (𝟭 (ReferencedPrimitiveModel L.reduct M)) (ReferencedPrimitiveModel.lift P D.comparison M))))
      (e.apply_symm_apply f)


/-- All components of a read arrow are the independently completed raw
family, before restricting to its variable positions. -/
theorem evaluate_components (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : {H // SixEquations D target A B H}) :
    RepresentsRawFamily car (evaluate D target agree A B H).val (D.components A B H.val) := by
  intro s
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

include agree in
/-- An independently specified total family with the reference values can
be classified by an actual model map on all positions. -/
theorem six_iff_exists_components (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val)) :
    SixEquations D target A B H ↔
      ∃ f : A ⟶ (ReferencedPrimitiveModel.lift P D.comparison M).obj B,
        RepresentsRawFamily car f.val (D.components A B H) := by
  constructor
  · intro h
    exact ⟨evaluate D target agree A B ⟨H, h⟩, evaluate_components D target agree A B ⟨H,h⟩⟩
  · rintro ⟨f, hf⟩
    apply (six_iff_exists D target agree A B H).mpr
    exact ⟨f, fun s => (hf s.val).trans (D.components_variable A B H s)⟩

end SharedPullback

end SHIGURE.SemanticChanges.CanonicalPrimitive

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

variable {K S T : Signature.{u}} {C : Cat.{v,w}} {N : Type k} {O₀ : Type t₀} {O₁ : Type t₁}
variable {rk : StructureRule.{u,v,w,k,h,d} K C N} {r₀ : StructureRule.{u,v,w,t₀,h,d} S C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁}

/-- Compare a new source primitive diagram with the previous one. The
inverse of its domain isomorphism transports the semantic partial factor. -/
private theorem replace_source {X Y : K.SortType → C} {A A' : PrimitiveDiagram rk X}
    {B : PrimitiveDiagram rk Y} {H : ∀ s, X s ⟶ Y s}
    (h : EvaluatedDiagramEquations rk A B H) (e : PrimitiveDiagramAgreement rk A' A) :
    EvaluatedDiagramEquations rk A' B H where
  total f := by rw [e.total]; exact h.total f
  quantity q := by rw [e.quantity]; exact h.quantity q
  relation s := by
    obtain ⟨k, hk⟩ := h.relation s
    exact ⟨(e.relation s).iso.hom ≫ k, by
      rw [Category.assoc, hk, ← Category.assoc, (e.relation s).inclusion]⟩
  domain p := by
    obtain ⟨k, hk⟩ := h.domain p
    exact ⟨(e.domain p).iso.hom ≫ k, by
      rw [Category.assoc, hk, ← Category.assoc, (e.domain p).inclusion]⟩
  partialValue p k hk := by
    have inc := (e.symm.domain p).inclusion
    change (e.domain p).iso.inv ≫ (A'.domain p).arrow = (A.domain p).arrow at inc
    have old := h.partialValue p ((e.domain p).iso.inv ≫ k) (by
      rw [Category.assoc, hk, ← Category.assoc, inc])
    have val := congrArg (fun g => (e.domain p).iso.hom ≫ g) old
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← e.partialValue p] using val

/-- Reindex both independent carrier families while reading the actual
components of a preserving map, including its chosen domain factor. -/
private theorem reindex_both {X Y : K.SortType → C} {A B : rk.Category}
    (x : rk.carrier A = X) (y : rk.carrier B = Y) (f : A ⟶ B) :
    EvaluatedDiagramEquations rk (PrimitiveDiagram.reindex rk x (primitiveAt rk A))
      (PrimitiveDiagram.reindex rk y (primitiveAt rk B))
      (fun s => eqToHom (congrFun x s).symm ≫ f.val s ≫ eqToHom (congrFun y s)) := by
  subst X
  subst Y
  simpa only [PrimitiveDiagram.reindex, eqToHom_refl, Category.comp_id, Category.id_comp] using
    (equations_at_model f.val).mpr f.property

variable {n₀ : SignatureNames K S} {n₁ : SignatureNames K T}
variable {D₀ : SupportedInputComparison rk r₀ n₀.onSort}
variable {D₁ : SupportedInputComparison rk r₁ n₁.onSort}
variable (L : NamedPrimitiveReduct.Realization r₀ rk n₀ D₀)
variable (R : NamedPrimitiveReduct.Realization r₁ rk n₁ D₁)
variable {M : rk.Category}

/-- The two actual named primitive readings agree along the reference
isomorphism, on every operation, relation, domain, guarded value and quantity.
Exchanging the endpoints gives the reverse equations on the inverse isomorphism. -/
theorem shared_primitive_equations (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M) :
    EvaluatedDiagramEquations rk (NamedPrimitiveReduct.diagram r₀ rk n₀ D₀ A.endpoint)
      (NamedPrimitiveReduct.diagram r₁ rk n₁ D₁ B.endpoint)
      (fun s => eqToHom (L.carrier A.endpoint s).symm ≫
        (ReferencedPrimitiveModel.identify A B).hom.val s ≫ eqToHom (R.carrier B.endpoint s)) := by
  have h := reindex_both (funext (L.carrier A.endpoint)) (funext (R.carrier B.endpoint))
    (ReferencedPrimitiveModel.identify A B).hom
  exact replace_source (h.changeTarget (R.primitives B.endpoint)) (L.primitives A.endpoint).symm

end SHIGURE.SemanticChanges.CanonicalPrimitive

namespace SHIGURE.SemanticChanges.CanonicalPrimitive

open PrimitiveComparisonSquares SharedPullback

universe hp dp

variable {S T : Theory.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁} {N : Type k}
variable {r₀ : StructureRule.{u,v,w,t₀,h,d} S.signature C O₀}
variable {r₁ : StructureRule.{u,v,w,t₁,h,d} T.signature C O₁}

/-- Supplied target representatives for the five families of translated declarations.
Total-operation and quantity arrows agree with term evaluation on the chosen tuple
probes. Relations and designated domains satisfy the displayed-predicate judgment.
Each guarded value has a formation proof on its designated domain mono. -/
structure ProgramRealization (i : Interpretation S T)
    (tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁) (B : O₁) where
  total (f : S.signature.Total) :
    {g // ProgramTerm.Represents tests B (i.translation.operation (.total f)) g}
  relation (s : S.signature.Rel) :
    {m // ActualPrimitivePredicate.Denotes tests B (i.translation.relation s) m}
  domain (p : S.signature.Partial) :
    {m // ActualPrimitivePredicate.Denotes tests B (i.translation.partialDomain p) m}
  partialValue (p : S.signature.Partial) :
    {g // ProgramTerm.GenuineGuarded tests B (i.translation.operation (.partialOp p)) (domain p).val g}
  quantity (q : S.signature.Quantity) :
    {g // ProgramTerm.Represents tests B (i.translation.operation (.quantity q)) g}

variable {i : Interpretation S T} {tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁}

/-- Transport the supplied target arrows and predicate representatives along the
supported source-profile isomorphisms to obtain a primitive diagram. -/
noncomputable def writtenDiagram (D : SupportedInputComparison r₀ r₁ i.onSort)
    (B : O₁) (programs : ProgramRealization i tests B) :
    PrimitiveDiagram r₀ (r₁.carrier B ∘ i.onSort) where
  total f := (D.input B _ (DeclProfile.total f)).hom ≫
    (PrimitiveRuleFrame.castFunctor D.sameFrame).map (programs.total f).val ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame _)
  quantity q := (D.input B _ (DeclProfile.quantity q)).hom ≫
    (PrimitiveRuleFrame.castFunctor D.sameFrame).map (programs.quantity q).val ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame _)
  relation s := reindexPredicate (D.input B _ (DeclProfile.relation s)).symm
    (PrimitiveRuleFrame.castPredicate D.sameFrame (programs.relation s).val)
  domain p := reindexPredicate (D.input B _ (DeclProfile.partialOp p)).symm
    (PrimitiveRuleFrame.castPredicate D.sameFrame (programs.domain p).val)
  partialValue p := (PrimitiveRuleFrame.castFunctor D.sameFrame).map (programs.partialValue p).val ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame _)

variable {sh : SharedSignature S.signature T.signature}
variable {rk : StructureRule.{u,v,w,k,h,d} sh.signature C N}
variable {DL : SupportedInputComparison rk r₀ sh.left.onSort}
variable {DR : SupportedInputComparison rk r₁ sh.right.onSort}
variable (L : NamedPrimitiveReduct.Realization r₀ rk sh.left DL)
variable (R : NamedPrimitiveReduct.Realization r₁ rk sh.right DR)
variable (P : r₁.Category ⥤ r₀.Category)

/-- Pullback comparison for the supplied target representatives and their chosen tuple
tests. The data include the supported input isomorphisms, agreement with the model
pullback diagram, and the pullback action on endpoint maps. -/
structure InterpretationData (i : Interpretation S T)
    (tests : StructureInputPoints.{u,v,w,t₁,hp,dp,h,d} r₁) where
  carrier : PullbackCarrierIdentification r₀ r₁ P i.onSort
  pull_map : PullbackCarrierMapLaw r₀ r₁ P i.onSort carrier
  reference : SharedPullback L R carrier
  inputs : SupportedInputComparison r₀ r₁ i.onSort
  programs (B : O₁) : ProgramRealization i tests B
  agreement (B : O₁) : PrimitiveDiagramAgreement r₀
    (PrimitiveDiagram.reindex r₀ (funext (carrier B)) (primitiveAt r₀ (P.obj B)))
      (writtenDiagram inputs B (programs B))

namespace InterpretationData

variable {L R P} (I : InterpretationData L R P i tests)

/-- The transported primitive diagram of the supplied representatives at `B`. -/
noncomputable abbrev target (B : O₁) := writtenDiagram I.inputs B (I.programs B)

/-- Via `I.agreement`, variable assignments satisfying the six equations for `I.target`
correspond to all arrows from the referenced source to the pullback of the referenced target. -/
noncomputable abbrev allHomEquiv {M : rk.Category} (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M) :=
  strictHomEquiv I.reference I.target I.agreement A B

/-- Via `I.agreement` and `I.pull_map`, pairs of endpoint isomorphisms commuting with
the given variable assignments correspond to isomorphisms of the associated semantic changes. -/
noncomputable abbrev rawHomEquiv {M : rk.Category} {A A' : ReferencedPrimitiveModel L.reduct M} {B B' : ReferencedPrimitiveModel R.reduct M}
    (H : {H // SixEquations I.reference I.target A B H})
    (H' : {H // SixEquations I.reference I.target A' B' H}) :=
  comparisonHomEquiv I.reference I.target I.agreement I.pull_map H H'

/-- For the supplied representatives, `I.agreement` gives the readout equivalence
with the core of the referenced comma category. -/
theorem readout_equivalence (M : rk.Category) :
    (readout I.reference I.target I.agreement M).IsEquivalence :=
  readout_isEquivalence I.reference I.target I.agreement M

end InterpretationData

end SHIGURE.SemanticChanges.CanonicalPrimitive
