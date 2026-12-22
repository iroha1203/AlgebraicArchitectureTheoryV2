import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionNames
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusionFunctors

/-! # Restricting both kinds of Law in Theorem 22.2a(1)

## Implementation notes

In Setting 10.1 the retained declarations must support each retained
equation and inclusion. We use the occurrence of its renaming in the
larger presentation. Choosing occurrence indices would distinguish
duplicate Laws even though the models record only their truth. The
diagram pullback restricts all arrows and transports any splittings.
On tables we use the inverse reading and assembly functors so that the
same pullback determines both the membership and partial value graphs.
The quotient comparison goes through tensor extension because the two
free presentations come with canonical identifications of their generators.
-/

noncomputable section
universe u v w x y

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions.Selection

open CategoryTheory TensorRealization TensorDomainStructure Extension SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {σ τ : Signature.{u}} (P : Laws k σ) (Q : Laws k τ)
    (n : SignatureNames σ τ) (eqs : ∀ l, ∃ j, Q.equation j = (P.equation l).rename n)
    (incs : ∀ i, ∃ j, Q.inclusion j = rename n (P.inclusion i))
    (m : Mode) (R : Type u) [CommRing R] [Algebra k R]

include eqs incs in
/-- Occurrence of both kinds of Law in Setting 10.1 suffices for the
restricted diagram to be a model, with splitting preserved when required. -/
theorem valid_pull (A : Models Q m R) :
    valid P m R ((domainPullback (Declarations.names R n)).obj A.obj) := by
  refine ⟨fun h => split_reindex _ (A.property.1 h),
    Declarations.law R n P.equation Q.equation eqs ⟨A.obj, A.property.2.1⟩, ?_⟩
  intro i
  obtain ⟨j, hj⟩ := incs i
  apply (holds_rename_iff n A.obj (P.inclusion i)).mp
  rw [← hj]
  exact A.property.2.2 j

/-- Restrict the native models of Theorem 22.2a(1) along the retained names. -/
def pull : Models Q m R ⥤ Models P m R :=
  ObjectProperty.lift (valid P m R)
    ((valid Q m R).ι ⋙ domainPullback (Declarations.names R n))
    (valid_pull P Q n eqs incs m R)

/-- Forgetting the two Law tests recovers the diagram pullback on objects and maps. -/
theorem pull_forget :
    pull P Q n eqs incs m R ⋙ (valid P m R).ι =
      (valid Q m R).ι ⋙ domainPullback (Declarations.names R n) := rfl

/-- The restriction functor on the compatible local tables of Theorem 22.2a(1). -/
def reindex : Tables Q m R ⥤ Tables P m R :=
  ReadingTransport.transport (modelIso Q m R) (modelIso P m R) (pull P Q n eqs incs m R)

/-- Both reconstruction functors commute with selection on all comparisons. -/
theorem squares :
    reading Q m R ⋙ reindex P Q n eqs incs m R =
      pull P Q n eqs incs m R ⋙ reading P m R ∧
    reindex P Q n eqs incs m R ⋙ assembly P m R =
      assembly Q m R ⋙ pull P Q n eqs incs m R :=
  ⟨ReadingTransport.reading (modelIso Q m R) (modelIso P m R) _,
    ReadingTransport.assembly (modelIso Q m R) (modelIso P m R) _⟩

/-- Compute all the retained graphs by reading the restriction of the
assembled diagram, independently of the two occurrence proofs. -/
theorem reindex_obj (A : Tables Q m R) :
    ((reindex P Q n eqs incs m R).obj A).obj =
      Object.read ((domainPullback (Declarations.names R n)).obj A.obj.assemble) :=
  reading_obj P m R ((pull P Q n eqs incs m R).obj ((assembly Q m R).obj A))

/-- At a retained sort the assembled graph map is exactly the original
linear comparison, with the two endpoints identified by assembly. -/
theorem reindex_map {A B : Tables Q m R} (f : A ⟶ B) (s : σ.SortType) :
    HEq (((assembly P m R).map ((reindex P Q n eqs incs m R).map f)).hom.val s)
      (((assembly Q m R).map f).hom.val (n.onSort s)) := by
  change HEq (((reindex P Q n eqs incs m R ⋙ assembly P m R).map f).hom.val s) _
  rw [(squares P Q n eqs incs m R).2]
  rfl

/-- A local inclusion query is preserved and reflected even for clauses
outside the retained list of Laws. -/
theorem reindex_tests_iff (A : Tables Q m R) (c : DomainLaws.Clause σ) :
    Tests ((reindex P Q n eqs incs m R).obj A).obj c ↔ Tests A.obj (rename n c) := by
  rw [tests_iff, tests_iff]
  change Holds ((reindex P Q n eqs incs m R ⋙ assembly P m R).obj A).obj c ↔ _
  rw [(squares P Q n eqs incs m R).2]
  exact (holds_rename_iff n A.obj.assemble c).symm

/-- A square of functors into any full subcategory can be checked after
forgetting its object property. Lifting back retains every arrow. -/
theorem eq_of_comp_inclusion {C : Type v} {D : Type w} [Category.{x} C] [Category.{y} D]
    {p : ObjectProperty D} {F G : C ⥤ p.FullSubcategory} (h : F ⋙ p.ι = G ⋙ p.ι) :
    F = G := by
  have lift_eq (U V : C ⥤ D) (a : ∀ X, p (U.obj X)) (b : ∀ X, p (V.obj X))
      (e : U = V) : p.lift U a = p.lift V b := by
    subst V
    rfl
  exact lift_eq _ _ (fun X => (F.obj X).property) (fun X => (G.obj X).property) h

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (a : m = .flat → Module.Flat R S)

/-- The native coefficient square uses flatness in Setting 10.1 and
allows every coefficient map for split diagrams. -/
theorem tensor_square :
    pull P Q n eqs incs m R ⋙ tensor P m R S a =
      tensor Q m R S a ⋙ pull P Q n eqs incs m S := by
  apply eq_of_comp_inclusion
  have e (A : Models Q m R) :
      ((pull P Q n eqs incs m R ⋙ tensor P m R S a).obj A).obj =
        ((tensor Q m R S a ⋙ pull P Q n eqs incs m S).obj A).obj := by
    simpa only [Declarations.names_scalars] using
      coefficient_square_obj (Declarations.names R n) S (keeps Q m R S a A.property).2
  refine Functor.hext e ?_
  intro A B f
  exact map_heq S _ _ (e A) (e B) fun _ => HEq.rfl

/-- Theorem 22.2a(1) on Law tables, including the graph maps of every
comparison, follows by transport of the native coefficient square. -/
theorem tables_square :
    reindex P Q n eqs incs m R ⋙ tables P m R S a =
      tables Q m R S a ⋙ reindex P Q n eqs incs m S :=
  ReadingTransport.transport_square (modelIso Q m R) (modelIso P m R)
    (modelIso P m S) (modelIso Q m S) (tensor_square P Q n eqs incs m R S a)

/-- For the quotient by module relations, the restriction square consists
of the two canonical comparisons with tensor extension and the table square. -/
def quotientSquare :
    reindex P Q n eqs incs m R ⋙ presentedTables P m R S a ≅
      presentedTables Q m R S a ⋙ reindex P Q n eqs incs m S :=
  Functor.isoWhiskerLeft (reindex P Q n eqs incs m R) (comparison P m R S a) ≪≫
    eqToIso (tables_square P Q n eqs incs m R S a) ≪≫
      Functor.isoWhiskerRight (comparison Q m R S a).symm (reindex P Q n eqs incs m S)

/-- Comparing the two presentations after selection agrees with first
comparing them and then using the strict square on tensor tables. -/
theorem quotient_square_comparison :
    quotientSquare P Q n eqs incs m R S a ≪≫
      Functor.isoWhiskerRight (comparison Q m R S a) (reindex P Q n eqs incs m S) =
    Functor.isoWhiskerLeft (reindex P Q n eqs incs m R) (comparison P m R S a) ≪≫
      eqToIso (tables_square P Q n eqs incs m R S a) := by
  rw [quotientSquare, Iso.trans_assoc, Iso.trans_assoc, ← Functor.isoWhiskerRight_trans,
    Iso.symm_self_id, Functor.isoWhiskerRight_refl, Iso.trans_refl]

end SHIGURE.Reconstruction.TensorDomains.Inclusions.Selection
