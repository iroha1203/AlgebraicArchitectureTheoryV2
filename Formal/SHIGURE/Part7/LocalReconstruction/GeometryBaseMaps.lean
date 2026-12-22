import Formal.SHIGURE.Part7.LocalReconstruction.GeometryBase
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverage

/-! # Source maps and structure comparisons (Example 22.2b)

## Implementation notes

Only the Atom component of these layers has an inverse graph. Object and
operation maps are arbitrary typed functions. Composition of families
uses the image of a finite subset under the Atom embedding. The chosen
family is transported forwards by normalization and extraction, without
requiring reflection of a predicate.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- The primitive comparison components of the first two layers. -/
structure BaseMap (S A : Type u) {I : Type u} (E : I → I → Type u)
    (T B : Type u) {J : Type u} (F : J → J → Type u) where
  /-- Directed map of sources. -/
  source : S → T
  /-- The independent forward and inverse Atom maps give a bijection. -/
  atom : A ≃ B
  /-- Directed object and operation maps. -/
  objects : OnArrows E F

namespace BaseMap

variable {S A I T B J U D K : Type u}
  {E : I → I → Type u} {F : J → J → Type u} {G : K → K → Type u}

/-- No preservation equation is used in specifying the primitive graphs. -/
def rows (S A : Type u) (E : I → I → Type u) (T B : Type u) (F : J → J → Type u) :
    Rows (BaseMap S A E T B F) :=
  ((Rows.graph S T).pair ((Rows.bijection A B).pair (OnArrows.rows E F))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun f => (f.source, f.atom, f.objects)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The identity at all source, Atom and object names and all operations. -/
def identity (S A : Type u) (E : I → I → Type u) : BaseMap S A E S A E :=
  ⟨id, Equiv.refl _, OnArrows.identity E⟩

/-- Componentwise comparison, including composition in reverse order of the inverse graphs. -/
def comp (f : BaseMap S A E T B F) (g : BaseMap T B F U D G) : BaseMap S A E U D G :=
  ⟨g.source ∘ f.source, f.atom.trans g.atom, f.objects.comp g.objects⟩

/-- Image of a finite input family. -/
def family (f : BaseMap S A E T B F) (X : Finset A) : Finset B := X.map f.atom.toEmbedding

/-- Family images commute with the identity. -/
theorem family_id (X : Finset A) : (identity S A E).family X = X :=
  Finset.map_refl

/-- Family images commute with composition. -/
theorem family_comp (f : BaseMap S A E T B F) (g : BaseMap T B F U D G) (X : Finset A) :
    (f.comp g).family X = g.family (f.family X) :=
  (Finset.map_map f.atom.toEmbedding g.atom.toEmbedding X).symm

/-- All first- and second-layer preservation equations on unbundled entries. -/
structure Preserves (f : BaseMap S A E T B F) (s : Base S A) (a : Operations A E)
    (t : Base T B) (b : Operations B F) : Prop where
  /-- Pointed map. -/
  point : f.source s.point = t.point
  /-- Commutation with normalization. -/
  normalize : ∀ x, f.source (s.normalize x) = t.normalize (f.source x)
  /-- Extraction is preserved forwards. -/
  extract : ∀ x y, s.extracts x y → t.extracts (f.source x) (f.atom y)
  /-- Composition relation on every finite family. -/
  related : ∀ X x y, a.related X x y → b.related (f.family X) (f.atom x) (f.atom y)
  /-- Identifications on every finite family. -/
  identified : ∀ X x y, a.identified X x y → b.identified (f.family X) (f.atom x) (f.atom y)
  /-- The map on objects transports all three configuration predicates. -/
  config : ∀ X, (a.formation.config X).transport f.atom =
    b.formation.config (f.objects.obj X)
  /-- Formation commutes with transport of the complete configuration. -/
  form : ∀ U, f.objects.obj (a.formation.form U) = b.formation.form (U.transport f.atom)
  /-- Operation identities and composition. -/
  operations : f.objects.Preserves a.compose b.compose
  /-- Atom action at every operation. -/
  act : ∀ {i j} (u : E i j) x, f.atom (a.act u x) = b.act (f.objects.map u) (f.atom x)

variable {s : Base S A} {a : Operations A E} {t : Base T B} {b : Operations B F}
  {r : Base U D} {c : Operations D G}

/-- The selected family is also preserved. Its membership bits need no separate comparison. -/
theorem Preserves.selected {f : BaseMap S A E T B F} (h : f.Preserves s a t b)
    (hs : s.Valid) (ht : t.Valid) {x : A} (hx : s.member x) : t.member (f.atom x) := by
  have p := h.extract _ _ ((hs.1 x).mp hx)
  rw [h.point] at p
  exact (ht.1 _).mpr p

/-- Identity comparison satisfies every primitive equation. -/
theorem preserves_id (s : Base S A) (a : Operations A E) :
    (identity S A E).Preserves s a s a where
  point := rfl
  normalize _ := rfl
  extract _ _ := id
  related X _ _ h := by rw [family_id]; exact h
  identified X _ _ h := by rw [family_id]; exact h
  config X := Configuration.transport_refl _
  form _ := rfl
  operations := OnArrows.preserves_id _
  act _ _ := rfl

/-- The composite is checked on each actual component, without cancellation of a source map. -/
theorem Preserves.comp {f : BaseMap S A E T B F} {g : BaseMap T B F U D G}
    (h : f.Preserves s a t b) (k : g.Preserves t b r c) :
    (f.comp g).Preserves s a r c where
  point := (congrArg g.source h.point).trans k.point
  normalize x := (congrArg g.source (h.normalize x)).trans (k.normalize _)
  extract x y p := k.extract _ _ (h.extract x y p)
  related X x y p := by rw [family_comp]; exact k.related _ _ _ (h.related X x y p)
  identified X x y p := by rw [family_comp]; exact k.identified _ _ _ (h.identified X x y p)
  config X := by
    exact (Configuration.transport_trans _ _ _).trans
      ((congrArg (fun t => Configuration.transport t g.atom) (h.config X)).trans (k.config _))
  form X := by
    exact ((congrArg g.objects.obj (h.form X)).trans (k.form _)).trans
      (congrArg c.formation.form (Configuration.transport_trans X f.atom g.atom).symm)
  operations := h.operations.comp k.operations
  act u x := (congrArg g.atom (h.act u x)).trans (k.act _ _)

end BaseMap

end SHIGURE.Reconstruction.Geometry
