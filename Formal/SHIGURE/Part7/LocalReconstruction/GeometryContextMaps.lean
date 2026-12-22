import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContext
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverage

/-! # Comparison of contexts, readouts and covers (Example 22.2b)

## Implementation notes

The object and arrow graphs determine the source and target carriers
of each observable comparison. Only those comparisons require ring
isomorphisms. The context functor may identify objects or parallel arrows.
The same functor transports every designated cover together with its
pairwise and triple overlap arrows.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

variable {A B D K P Q : Type u} {E : A → A → Type u} {F : B → B → Type u}
  {G : D → D → Type u} {X : A → Type u} {Y : B → Type u} {Z : D → Type u}

/-- The untested context comparison. -/
structure ContextMap (s : Context K E X) (t : Context P F Y) where
  /-- The directed maps of context objects and arrows. -/
  arrows : OnArrows E F
  /-- Comparison of the observable rings at the indicated pair. -/
  observable : ∀ i, RingIso (s.ring i) (t.ring (arrows.obj i))

namespace ContextMap

variable {s : Context K E X} {t : Context P F Y} {r : Context Q G Z}

/-- Reconstruct the two observable graphs after the object graph. -/
def rows (s : Context K E X) (t : Context P F Y) : Rows (ContextMap s t) :=
  ((OnArrows.rows E F).next
    (V := fun f => ∀ i, RingIso (s.ring i) (t.ring (f.obj i)))
    (fun f => Rows.family fun i =>
      @RingData.iso _ _ (s.ring i) (t.ring (f.obj i)))).pack
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun f => ⟨f.arrows, f.observable⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The identity on contexts and observable rings. -/
def identity (s : Context K E X) : ContextMap s s where
  arrows := OnArrows.identity _
  observable i := by
    letI := s.ring i
    exact RingEquiv.refl _

/-- Composition on actual contexts and ordinary composition on each ring. -/
def comp (f : ContextMap s t) (g : ContextMap t r) : ContextMap s r where
  arrows := f.arrows.comp g.arrows
  observable i := by
    letI := s.ring i
    letI := t.ring (f.arrows.obj i)
    letI := r.ring (g.arrows.obj (f.arrows.obj i))
    exact ((f.observable i).trans (g.observable (f.arrows.obj i)) :
      X i ≃+* Z (g.arrows.obj (f.arrows.obj i)))

/-- The functor, restriction and readout equations. -/
structure Preserves (f : ContextMap s t) (k : K → P) : Prop where
  /-- The typed arrow graph is a functor. -/
  functor : f.arrows.Preserves s.compose t.compose
  /-- Every restriction square commutes. -/
  natural : ∀ {i j} (a : E i j) x,
    f.observable i (s.restrict a x) = t.restrict (f.arrows.map a) (f.observable j x)
  /-- Readouts agree at the corresponding indices. -/
  read : ∀ i x, f.observable i (s.read i x) = t.read (f.arrows.obj i) (k x)

/-- The identity satisfies every comparison test. -/
theorem preserves_id (s : Context K E X) : (identity s).Preserves id :=
  ⟨OnArrows.preserves_id _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Successive restriction and readout comparisons compose. -/
theorem Preserves.comp {f : ContextMap s t} {g : ContextMap t r}
    {k : K → P} {l : P → Q} (h : f.Preserves k) (j : g.Preserves l) :
    (f.comp g).Preserves (l ∘ k) :=
  ⟨h.functor.comp j.functor,
   fun a x => (congrArg (g.observable _) (h.natural a x)).trans (j.natural _ _),
   fun i x => (congrArg (g.observable _) (h.read i x)).trans (j.read _ _)⟩

end ContextMap

namespace Coverage

/-- Preservation of every coverage requirement, its visibility and the entire chosen diagram. -/
structure Preserves (d : Coverage K E) (e : Coverage P F)
    (f : OnArrows E F) (k : K → P) : Prop where
  /-- Each requirement is transported. -/
  required : ∀ i x, d.required i x → e.required (f.obj i) (k x)
  /-- The point remains visible. -/
  visible : ∀ i x, d.visible i x → e.visible (f.obj i) (k x)
  /-- Every specified overlap is retained in the transported cover. -/
  chosen : ∀ p, d.chosen p → e.chosen (p.map f)

/-- Identity preserves coverage. -/
theorem preserves_id (d : Coverage K E) : d.Preserves d (OnArrows.identity E) id :=
  ⟨fun _ _ => id, fun _ _ => id, fun _ => id⟩

/-- Coverage passes through any two comparisons, even for noninvertible context functors. -/
theorem Preserves.comp {a : Coverage K E} {b : Coverage P F} {c : Coverage Q G}
    {f : OnArrows E F} {g : OnArrows F G} {k : K → P} {l : P → Q}
    (h : a.Preserves b f k) (j : b.Preserves c g l) :
    a.Preserves c (f.comp g) (l ∘ k) :=
  ⟨fun i x p => j.required _ _ (h.required i x p),
   fun i x p => j.visible _ _ (h.visible i x p),
   fun p hp => j.chosen _ (h.chosen p hp)⟩

end Coverage

end SHIGURE.Reconstruction.Geometry
