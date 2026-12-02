import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveReducts
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction

/-!
# Named primitive reducts of native models

Construction 7.5 reads the common declarations at their original names.
The native reduct uses the Part I restriction of structures and its action
on every preserving map. A retained Law follows by soundness of its
renamed derivation. A common signature without required Laws needs only
the names. Endpoints can identify the resulting reduct with the chosen
reference by any structure isomorphism.

## Implementation notes

Retyping a primitive changes its whole ordered arity. For partial operations
the domain and the value are retyped together, so the identification used
to read the value is the actual map of domain subtypes.
-/

open CategoryTheory

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCartesian

variable {K T : Theory.{u}}

/-- The Part I reduct on models and on their carrier maps, with required Laws
discharged by the specified derivations of the named inclusions. -/
def namedReduct (n : SignatureNames K.signature T.signature)
    (laws : ∀ i, Derivation T (n.law (K.law i)).input (n.law (K.law i)).conclusion) :
    (rule T).Category ⥤ (rule K).Category where
  obj A := ⟨n.restrict (show Model T from A).obj, fun i =>
    (n.restrict_law_iff _ _).mpr ((laws i).sound _ (show Model T from A).property)⟩
  map f := ofModelHom (T := K)
    (ObjectProperty.homMk (Copying.restrictNativeMap n (toModelHom f).hom))
  map_id _ := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type u) _ _ (fun _ => rfl))
  map_comp _ _ := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type u) _ _ (fun _ => rfl))

/-- At a selected arity, transporting an entire operation gives the same
value as transporting its input first and its result last. -/
private theorem arrowAt {J : Type u} (X : J → Type u) {a b : Arity J} (h : a = b)
    (f : Assignment X b.inputs ⟶ X b.output) (x : Assignment X a.inputs) :
    cast (congrArg (fun t : Arity J => X t.output) h.symm)
        (f (congrArg Arity.inputs h ▸ x)) =
      (cast (congrArg (fun t : Arity J => Assignment X t.inputs ⟶ X t.output) h.symm) f) x := by
  cases h
  rfl

/-- A predicate on renamed input tuples has the inverse-image subtype as
its source representative and the ambient subtype as its target representative. -/
private def preimageIdentification {X Y : Type u} (g : X ≅ Y) (p : Set Y) :
    PredicateIdentification (predicateMono {x | g.hom x ∈ p})
      (reindexPredicate g.symm (predicateMono p)) where
  iso := Equiv.toIso {
    toFun := fun x => (⟨g.hom x.val, x.property⟩ : p)
    invFun := fun y => ⟨g.inv y.val, by
      change g.hom (g.inv y.val) ∈ p
      rw [inv_hom_id_apply]
      exact y.property⟩
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Subtype.ext (by simp) }
  inclusion := ConcreteCategory.hom_ext (C := Type u) _ _ (fun x => hom_inv_id_apply g x.val)

/-- Retype the whole tuple along its named profile equality, keeping each position. -/
private def retype {J : Type u} (X : J → Type u) {Γ Δ : List J} (h : Γ = Δ)
    (x : Assignment X Γ) : Assignment X Δ := h ▸ x

/-- The native inverse-image identification allows a nondefinitional
equality between the retained and ambient relation profiles. -/
private def relationAt {J : Type u} (X : J → Type u) {Γ Δ : List J} (h : Γ = Δ)
    {A : Type u} (g : A ≅ Assignment X Γ) (p : Set (Assignment X Δ)) :
    PredicateIdentification (predicateMono {x | retype X h (g.hom x) ∈ p})
      (reindexPredicate g.symm (cast (congrArg (fun Λ => MonoOver (Assignment X Λ)) h.symm)
        (predicateMono p))) := by
  cases h
  exact preimageIdentification g p

/-- Bundle the actual native domain mono with the value map at one arity,
so changing arity cannot change the value's domain independently. -/
private def nativePair {J : Type u} (X : J → Type u) (b : Arity J) :=
  Σ p : MonoOver (Assignment X b.inputs), (p.obj.left ⟶ X b.output)

/-- Transport the genuine native partial primitive along its arity equality. -/
private def pairAt {J : Type u} (X : J → Type u) {a b : Arity J} (h : a = b)
    (p : Set (Assignment X b.inputs)) (v : p → X b.output) : nativePair X a :=
  cast (congrArg (nativePair X) h.symm) ⟨predicateMono p, ↾v⟩

/-- The domain comparison evaluates the very same ambient value on its
image. This supplies both dependent projections of a named partial primitive. -/
private def partialAt {J : Type u} (X : J → Type u) {a b : Arity J} (h : a = b)
    {A : Type u} (g : A ≅ Assignment X a.inputs)
    (p : Set (Assignment X b.inputs)) (v : p → X b.output) :
    {d : PredicateIdentification (predicateMono {x | retype X (congrArg Arity.inputs h) (g.hom x) ∈ p})
      (reindexPredicate g.symm (pairAt X h p v).1) //
      d.iso.hom ≫ (pairAt X h p v).2 =
        ↾fun x => cast (congrArg (fun t : Arity J => X t.output) h.symm)
          (v ⟨retype X (congrArg Arity.inputs h) (g.hom x.val), x.property⟩)} := by
  cases h
  exact ⟨preimageIdentification g p, rfl⟩

/-- The native named reduct of an arbitrary theory model realizes all five
fixed primitive projections of Construction 7.5 and reads every map at the
retained sort. The common reference can subsequently be chosen independently. -/
def namedRealization (n : SignatureNames K.signature T.signature)
    (laws : ∀ i, Derivation T (n.law (K.law i)).input (n.law (K.law i)).conclusion) :
    NamedPrimitiveReduct.Realization (rule T) (rule K) n ((inputs K T n.onSort).toSupported) where
  reduct := namedReduct n laws
  carrier _ _ := rfl
  primitives A := by
    let M := (show Model T from A).obj
    let d (p : K.signature.Partial) := partialAt M.carrier (n.partialArity p)
      ((inputs K T n.onSort).input _ M.carrier) (M.partialDomain (n.onPartial p))
      (M.partialValue (n.onPartial p))
    refine {
      total := fun f => ?_
      relation := fun r => relationAt M.carrier (n.relInputs r)
        ((inputs K T n.onSort).input _ M.carrier) (M.relation (n.onRel r))
      domain := fun p => (d p).val
      partialValue := fun p => (d p).property
      quantity := fun q => ?_ }
    · apply ConcreteCategory.hom_ext (C := Type u)
      intro x
      exact arrowAt M.carrier (n.totalArity f) (↾(M.total (n.onTotal f))) (x.mapSorts n.onSort)
    · apply ConcreteCategory.hom_ext (C := Type u)
      intro x
      exact arrowAt M.carrier (n.quantityArity q) (↾(M.quantity (n.onQuantity q))) (x.mapSorts n.onSort)
  map_carrier _ _ := rfl

/-- Construction 7.5 can specify its common vocabulary by a bare signature. -/
def signatureTheory (K : Signature.{u}) : Theory.{u} :=
  ⟨K, PEmpty, fun i => nomatch i⟩

/-- Every named inclusion of the common signature gives a native primitive
reduct, with no Law proof needed for the bare shared vocabulary. -/
def signatureRealization {K : Signature.{u}} (T : Theory.{u}) (n : SignatureNames K T.signature) :
    NamedPrimitiveReduct.Realization (rule T) (rule (signatureTheory K)) n
      ((inputs (signatureTheory K) T n.onSort).toSupported) :=
  namedRealization (K := signatureTheory K) n (fun i => nomatch i)

/-- Specify a native endpoint by a possibly nonidentity isomorphism from
its actual named reduct to the chosen common model. -/
def signatureEndpoint {K : Signature.{u}} (T : Theory.{u}) (n : SignatureNames K T.signature)
    (A : (rule T).Category) (M : (rule (signatureTheory K)).Category)
    (e : (signatureRealization T n).reduct.obj A ≅ M) :
    NamedPrimitiveReduct.Endpoint _ _ _ _ (signatureRealization T n) M :=
  ⟨A, e⟩

end SHIGURE.SemanticChanges.NativeCartesian

end
