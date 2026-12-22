import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainRenaming
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainComparison
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainEquationChange

/-! # Restriction of submodule diagrams at an admissible coefficient map

## Implementation notes

For Theorem 22.2a(1) the change of a partial operation is defined only
on the image of its changed domain. Use one representative of its input
and follow that point through the typed input square. No extension of
the output to the entire ambient tensor is needed. The square on all
comparisons can then be checked at each of the retained sorts. A flat
map works on the entire category, whereas split domains permit all maps.
When Laws are included we use the presence of each renamed equation in
the larger list. The selection does not require choosing a representative
occurrence, and the coefficient squares do not assume preservation of models.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure SemanticChanges.TensorTheory
open scoped TensorProduct

variable {k : Type u} [CommRing k] {σ τ : Signature.{u}}
    (i : SpecifiedDomainSubstitution k σ τ)

/-- A typed restriction of a split diagram again has split declared inclusions. -/
theorem split_reindex {A : Diagrams k τ} (h : Split A) :
    Split ((domainPullback i).obj A) :=
  ⟨fun r => comap_split (domainInputs A.toTensorStructure i.onSort _ _ (i.relationInputs r))
      (A.rel _) (h.1 (i.relation r)),
    fun p => comap_split (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p))
      (A.dom _) (h.2 (i.partialOp p))⟩

/-- Restrict split diagrams, including the complete set of noninvertible arrows. -/
def splitPull : SplitDiagrams k τ ⥤ SplitDiagrams k σ :=
  ObjectProperty.lift (show ObjectProperty (Diagrams k σ) from Split)
    ((show ObjectProperty (Diagrams k τ) from Split).ι ⋙ domainPullback i)
    (fun A => split_reindex i A.property)

/-- The same restriction acts on arbitrary compatible tables. -/
def reindex : Object k τ ⥤ Object k σ :=
  ReadingTransport.transport (Object.categoryIso k τ) (Object.categoryIso k σ) (domainPullback i)

/-- Assembly and reading preserve the complete restriction, including the value maps. -/
theorem reindex_squares :
    Object.reading k τ ⋙ reindex i = domainPullback i ⋙ Object.reading k σ ∧
    reindex i ⋙ Object.assembly k σ = Object.assembly k τ ⋙ domainPullback i :=
  ⟨ReadingTransport.reading (Object.categoryIso k τ) (Object.categoryIso k σ) _,
    ReadingTransport.assembly (Object.categoryIso k τ) (Object.categoryIso k σ) _⟩

/-- The restriction also keeps the split condition without picking a retraction. -/
def splitReindex : SplitTables k τ ⥤ SplitTables k σ :=
  ReadingTransport.transport (splitIso k τ) (splitIso k σ) (splitPull i)

/-- Both functors preserve the restriction of split domains and relation inclusions. -/
theorem splitReindex_squares :
    (splitIso k τ).hom.toFunctor ⋙ splitReindex i = splitPull i ⋙ (splitIso k σ).hom.toFunctor ∧
    splitReindex i ⋙ (splitIso k σ).inv.toFunctor = (splitIso k τ).inv.toFunctor ⋙ splitPull i :=
  ⟨ReadingTransport.reading (splitIso k τ) (splitIso k σ) _,
    ReadingTransport.assembly (splitIso k τ) (splitIso k σ) _⟩

variable (R : Type u) [CommRing R] [Algebra k R] {A : Diagrams k τ}

/-- The partial inclusions required by a single coefficient map are preserved
under typed restriction, independently of other algebras. -/
theorem allows_reindex (a : Allows R A) : Allows R ((domainPullback i).obj A) :=
  fun p => comap_admits (domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p))
    (A.dom _) (a (i.partialOp p))

/-- The two restrictions give the same value on every point of the changed domain.
A representative of that point determines its value through the original linear map. -/
private theorem value_square (a : Allows R A) (p : σ.Partial)
    (x : (change R ((domainPullback i).obj A) (allows_reindex i R a)).dom p)
    (y : (domainStructure (i.mapScalars (algebraMap k R)) (change R A a)).dom p)
    (hxy : x.val = y.val) :
    (change R ((domainPullback i).obj A) (allows_reindex i R a)).partialValue p x =
      (domainStructure (i.mapScalars (algebraMap k R)) (change R A a)).partialValue p y := by
  let e := domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p)
  let d := domainInputs (extendStructure k R A.toTensorStructure) i.onSort _ _ (i.partialInputs p)
  let q := e.ofSubmodule' (A.dom (i.partialOp p))
  let u := i.partialOutput p
  let j := i.partialOp p
  obtain ⟨z, rfl⟩ := ((allows_reindex i R a).domEquiv R p).surjective x
  let w := q.baseChange k R _ _ z
  have h : a.domEquiv R j w = d.ofSubmodule' ((change R A a).dom j) y := by
    apply Subtype.ext
    exact (image_point R A.toTensorStructure i.onSort _ _ (i.partialInputs p)
      (A.dom j) z).symm.trans (congrArg d hxy)
  have v : ((domainPullback i).obj A).partialValue p =
      (eqToIso (congrArg A.carrier u.symm)).hom.hom.comp
        ((A.partialValue j).comp q.toLinearMap) := rfl
  rw [partial_apply, v, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  change (eqToIso (congrArg A.carrier u.symm)).hom.hom.baseChange R
      ((A.partialValue j).baseChange R w) =
    (eqToIso (congrArg (extendStructure k R A.toTensorStructure).carrier u.symm)).hom.hom
      ((change R A a).partialValue j (d.ofSubmodule' ((change R A a).dom j) y))
  rw [output_transport R A.toTensorStructure u.symm, ← h, partial_apply]
  rfl

/-- The full object square at one allowed map uses no condition on other algebras. -/
theorem coefficient_square_obj (a : Allows R A) :
    change R ((domainPullback i).obj A) (allows_reindex i R a) =
      (domainPullback (i.mapScalars (algebraMap k R))).obj (change R A a) := by
  let L := change R ((domainPullback i).obj A) (allows_reindex i R a)
  let N := (domainPullback (i.mapScalars (algebraMap k R))).obj (change R A a)
  have hr : L.rel = N.rel := funext fun r =>
    image_comap R A.toTensorStructure i.onSort _ _ (i.relationInputs r) (A.rel _)
  have hd : L.dom = N.dom := funext fun p =>
    image_comap R A.toTensorStructure i.onSort _ _ (i.partialInputs p) (A.dom _)
  refine domainData_ext (A := L) (B := N)
    (Functor.congr_obj (coefficient_square (R := R) i.toSubstitution) A.toTensorStructure)
    (heq_of_eq hr) (heq_of_eq hd) ?_
  exact domainValues_heq (X := fun p : σ.Partial => InputTensor R L.carrier (σ.partialArity p).inputs)
    (Y := fun p : σ.Partial => (L.carrier (σ.partialArity p).output : Type u))
    (v := L.partialValue) (w := N.partialValue) hd (value_square i R a)

/-- The square for arbitrary arrows of the flat mode. -/
theorem flat_square [Module.Flat k R] :
    domainPullback i ⋙ flatChange k R σ =
      flatChange k R τ ⋙ domainPullback (i.mapScalars (algebraMap k R)) := by
  have e := fun A : Diagrams k τ => coefficient_square_obj i R (flat R A).2
  refine Functor.hext e ?_
  intro A B f
  exact map_heq R _ _ (e A) (e B) fun _ => HEq.rfl

/-- The entries of a map in a full diagram subcategory determine it after endpoint equality. -/
private theorem full_heq {P : ObjectProperty (Diagrams R σ)}
    {X Y X' Y' : P.FullSubcategory} (f : X ⟶ Y) (g : X' ⟶ Y')
    (e : X = X') (d : Y = Y') (h : HEq f.hom g.hom) : HEq f g := by
  subst X' Y'
  exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))

/-- The same square for arbitrary scalar changes in the split mode. -/
theorem split_square :
    splitPull i ⋙ splitChange k R σ =
      splitChange k R τ ⋙ splitPull (i.mapScalars (algebraMap k R)) := by
  have e := fun A : SplitDiagrams k τ => coefficient_square_obj i R (Split.keeps R A.property).2
  refine Functor.hext (fun A => ObjectProperty.FullSubcategory.ext (e A)) ?_
  intro A B f
  exact full_heq R _ _ (ObjectProperty.FullSubcategory.ext (e A))
    (ObjectProperty.FullSubcategory.ext (e B)) (map_heq R _ _ (e A) (e B) fun _ => HEq.rfl)

/-- The restriction square for local tables in the flat case. -/
theorem flat_tables_square [Module.Flat k R] :
    reindex i ⋙ flatTables k R σ =
      flatTables k R τ ⋙ reindex (i.mapScalars (algebraMap k R)) :=
  ReadingTransport.transport_square (Object.categoryIso k τ) (Object.categoryIso k σ)
    (Object.categoryIso R σ) (Object.categoryIso R τ) (flat_square i R)

/-- The restriction square for local tables in the split case. -/
theorem split_tables_square :
    splitReindex i ⋙ splitTables k R σ =
      splitTables k R τ ⋙ splitReindex (i.mapScalars (algebraMap k R)) :=
  ReadingTransport.transport_square (splitIso k τ) (splitIso k σ) (splitIso R σ) (splitIso R τ)
    (split_square i R)

/-- For generator classes the flat square uses the two canonical tensor comparisons. -/
def flat_quotient_square [Module.Flat k R] :
    reindex i ⋙ ReadingTransport.transport (Object.categoryIso k σ) (Object.categoryIso R σ)
      (presentedFlat k R σ) ≅
    ReadingTransport.transport (Object.categoryIso k τ) (Object.categoryIso R τ)
      (presentedFlat k R τ) ⋙ reindex (i.mapScalars (algebraMap k R)) :=
  Functor.isoWhiskerLeft (reindex i) (flatComparison k R σ) ≪≫
    eqToIso (flat_tables_square i R) ≪≫ Functor.isoWhiskerRight (flatComparison k R τ).symm _

/-- The free presentation also intertwines arbitrary scalar changes on split tables. -/
def split_quotient_square :
    splitReindex i ⋙ ReadingTransport.transport (splitIso k σ) (splitIso R σ)
      (presentedSplit k R σ) ≅
    ReadingTransport.transport (splitIso k τ) (splitIso R τ)
      (presentedSplit k R τ) ⋙ splitReindex (i.mapScalars (algebraMap k R)) :=
  Functor.isoWhiskerLeft (splitReindex i) (splitComparison k R σ) ≪≫
    eqToIso (split_tables_square i R) ≪≫ Functor.isoWhiskerRight (splitComparison k R τ).symm _

namespace Declarations

/-- A declaration selection retains the names of the relations and partial
operations as well as the programs naming the total primitives. -/
def names (E : Type u) (n : SignatureNames σ τ) : SpecifiedDomainSubstitution E σ τ where
  toSubstitution := Substitution.ofNames n
  relation := n.onRel
  partialOp := n.onPartial
  relationInputs := n.relInputs
  partialInputs p := congrArg Arity.inputs (n.partialArity p)
  partialOutput p := congrArg Arity.output (n.partialArity p)

/-- The typing constraints on the extra names are propositions. -/
private theorem determined {E : Type u} (f g : SpecifiedDomainSubstitution E σ τ)
    (t : f.toSubstitution = g.toSubstitution)
    (r : f.relation = g.relation) (d : f.partialOp = g.partialOp) : f = g := by
  cases f
  cases g
  cases t
  cases r
  cases d
  rfl

/-- All name-only substitutions, including the two submodule slots, commute
with application of an arbitrary ring map to the written expressions. -/
theorem names_scalars (n : SignatureNames σ τ) {B C : Type u} [CommRing B] [CommRing C]
    (b : B →+* C) : (names B n).mapScalars b = names C n :=
  determined _ _ (mapScalars_names n b) rfl rfl

variable {L M : Type u} (n : SignatureNames σ τ)
    (p : L → TensorLaw k σ) (q : M → TensorLaw k τ)
    (retained : ∀ l, ∃ m, q m = (p l).rename n)

include retained in
/-- The actual Law at the selected declarations follows from any occurrence
of the renamed Law in the large theory. No model preservation test is assumed. -/
theorem law (B : EquationModels R q) (l : L) :
    ((p l).mapScalars (algebraMap k R)).holds
      ((domainPullback (names R n)).obj B.obj).toTensorStructure := by
  obtain ⟨m, hm⟩ := retained l
  change ((p l).mapScalars (algebraMap k R)).holds
    (structurePullback (Substitution.ofNames n) B.obj.toTensorStructure)
  rw [structurePullback_ofNames, ← TensorLaw.holds_rename_iff,
    TensorLaw.rename_mapScalars, ← hm]
  exact B.property m

/-- Restriction of arbitrary equation models. The action on maps is the
pullback on all relation and partial-value diagrams. -/
def pull : EquationModels R q ⥤ EquationModels R p :=
  ObjectProperty.lift (fun X : Diagrams R σ =>
      ∀ l, ((p l).mapScalars (algebraMap k R)).holds X.toTensorStructure)
    ((show ObjectProperty (Diagrams R τ) from fun X =>
      ∀ l, ((q l).mapScalars (algebraMap k R)).holds X.toTensorStructure).ι ⋙
        domainPullback (names R n))
    (fun B => law R n p q retained B)

/-- The same name selection preserves splittings by transport of retractions. -/
def split : SplitModels q R ⥤ SplitModels p R :=
  ObjectProperty.lift (fun X : Diagrams R σ => Split X ∧
      ∀ l, ((p l).mapScalars (algebraMap k R)).holds X.toTensorStructure)
    ((show ObjectProperty (Diagrams R τ) from fun X => Split X ∧
      ∀ l, ((q l).mapScalars (algebraMap k R)).holds X.toTensorStructure).ι ⋙
        domainPullback (names R n))
    (fun B => ⟨split_reindex _ B.property.1, law R n p q retained ⟨B.obj, B.property.2⟩⟩)

/-- The named restriction on all equation tables. -/
def tables : Equations.Models q R ⥤ Equations.Models p R :=
  ReadingTransport.transport (Equations.modelIso q R) (Equations.modelIso p R)
    (pull R n p q retained)

/-- The restriction of split equation tables. -/
def splitTables : SplitEquationTables q R ⥤ SplitEquationTables p R :=
  ReadingTransport.transport (splitLawIso q R) (splitLawIso p R) (split R n p q retained)

/-- Both reconstructions preserve the entire restriction functor. -/
theorem squares :
    Equations.reading q R ⋙ tables R n p q retained = pull R n p q retained ⋙ Equations.reading p R ∧
    tables R n p q retained ⋙ Equations.assembly p R = Equations.assembly q R ⋙ pull R n p q retained :=
  ⟨ReadingTransport.reading (Equations.modelIso q R) (Equations.modelIso p R) _,
    ReadingTransport.assembly (Equations.modelIso q R) (Equations.modelIso p R) _⟩

/-- Reading and assembly also preserve the restriction of split models. -/
theorem split_squares :
    (splitLawIso q R).hom.toFunctor ⋙ splitTables R n p q retained =
      split R n p q retained ⋙ (splitLawIso p R).hom.toFunctor ∧
    splitTables R n p q retained ⋙ (splitLawIso p R).inv.toFunctor =
      (splitLawIso q R).inv.toFunctor ⋙ split R n p q retained :=
  ⟨ReadingTransport.reading (splitLawIso q R) (splitLawIso p R) _,
    ReadingTransport.assembly (splitLawIso q R) (splitLawIso p R) _⟩

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The square at the underlying diagram of either kind of Law model. -/
private theorem square_obj {B : Diagrams R τ} (a : Allows S B) :
    change S ((domainPullback (names R n)).obj B) (allows_reindex (names R n) S a) =
      (domainPullback (names S n)).obj (change S B a) := by
  simpa only [names_scalars] using coefficient_square_obj (names R n) S a

/-- Any flat scalar extension commutes with restriction on arbitrary equation models. -/
theorem flat_square [Module.Flat R S] :
    pull R n p q retained ⋙ flatLawChange R S p =
      flatLawChange R S q ⋙ pull S n p q retained := by
  have e := fun B : EquationModels R q => square_obj R n S (flat S B.obj).2
  refine Functor.hext (fun B => ObjectProperty.FullSubcategory.ext (e B)) ?_
  intro A B f
  exact full_heq S _ _ (ObjectProperty.FullSubcategory.ext (e A))
    (ObjectProperty.FullSubcategory.ext (e B)) (map_heq S _ _ (e A) (e B) fun _ => HEq.rfl)

/-- Any scalar extension commutes with restriction on split equation models. -/
theorem split_square :
    split R n p q retained ⋙ splitLawChange p R S =
      splitLawChange q R S ⋙ split S n p q retained := by
  have e := fun B : SplitModels q R => square_obj R n S (Split.keeps S B.property.1).2
  refine Functor.hext (fun B => ObjectProperty.FullSubcategory.ext (e B)) ?_
  intro A B f
  exact full_heq S _ _ (ObjectProperty.FullSubcategory.ext (e A))
    (ObjectProperty.FullSubcategory.ext (e B)) (map_heq S _ _ (e A) (e B) fun _ => HEq.rfl)

/-- On all equation tables, the retained declarations yield the same result
whether read before or after a flat change. -/
theorem flat_tables_square [Module.Flat R S] :
    tables R n p q retained ⋙ flatLawTables p R S =
      flatLawTables q R S ⋙ tables S n p q retained :=
  ReadingTransport.transport_square (Equations.modelIso q R) (Equations.modelIso p R)
    (Equations.modelIso p S) (Equations.modelIso q S) (flat_square R n p q retained S)

/-- On split equation tables the identical square holds with no flatness hypothesis. -/
theorem split_tables_square :
    splitTables R n p q retained ⋙ splitLawTables p R S =
      splitLawTables q R S ⋙ splitTables S n p q retained :=
  ReadingTransport.transport_square (splitLawIso q R) (splitLawIso p R)
    (splitLawIso p S) (splitLawIso q S) (split_square R n p q retained S)

end Declarations

end SHIGURE.Reconstruction.TensorDomains.Extension
