import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Finite.Defs

/-! # Typed paths, face rewrites and three-cells of Setting 11.1

## Implementation notes

Use the free paths of the underlying quiver twice. First a path remembers
the name of every edge, including parallel edges. Then a path in the
rewrite quiver remembers the face and the prefix and suffix of each
application. The rewrite quiver depends on the chosen presentation, so
it is passed explicitly instead of being a global instance.

Only the sets of generators are subject to finiteness in Setting 11.1.
Keeping this condition separate also allows the infinite presentation of
Section 11.12 with the same finite paths and finite rewrite sequences.
-/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

/-- Named edges, with both endpoints available for dependent products. -/
abbrev Edge (V : Type u) [Quiver.{v} V] := Σ s t : V, s ⟶ t

/-- The two-dimensional generators with their typed boundaries. -/
structure Faces (V : Type u) [Quiver.{v} V] where
  /-- Face names. -/
  F : Type w
  /-- Common source. -/
  src : F → V
  /-- Common target. -/
  tgt : F → V
  /-- First path in travel order. -/
  left : ∀ f, Path (src f) (tgt f)
  /-- Second path in travel order. -/
  right : ∀ f, Path (src f) (tgt f)

/-- One oriented face application in its actual context. -/
inductive Step (D : Faces.{u,v,w} V) {s t : V} : Path s t → Path s t → Type (max u v w) where
  /-- Replace the first side by the second. -/
  | positive (f : D.F) (a : Path s (D.src f)) (b : Path (D.tgt f) t) :
      Step D ((a.comp (D.left f)).comp b) ((a.comp (D.right f)).comp b)
  /-- Replace the second side by the first. -/
  | negative (f : D.F) (a : Path s (D.src f)) (b : Path (D.tgt f) t) :
      Step D ((a.comp (D.right f)).comp b) ((a.comp (D.left f)).comp b)

/-- Actual rewrite steps between parallel paths, with no quotient on names. -/
def Faces.steps (D : Faces V) (s t : V) : Quiver (Path s t) := ⟨Step D⟩

/-- A finite sequence of composable contextual rewrites. -/
abbrev Script (D : Faces V) {s t : V} (a b : Path s t) :=
  @Path (Path s t) (D.steps s t) a b

/-- Presentation through degree three. Both scripts have identical
source and target paths, not just the same endpoints. -/
structure Cells (V : Type u) [Quiver.{v} V] extends Faces.{u,v,w} V where
  /-- Names of three-cells. -/
  G : Type t
  /-- Initial vertex. -/
  start : G → V
  /-- Final vertex. -/
  finish : G → V
  /-- Common initial path. -/
  initial : ∀ g, Path (start g) (finish g)
  /-- Common final path. -/
  final : ∀ g, Path (start g) (finish g)
  /-- First sequence of oriented rewrites. -/
  upper : ∀ g, Script toFaces (initial g) (final g)
  /-- Second sequence of oriented rewrites. -/
  lower : ∀ g, Script toFaces (initial g) (final g)

/-- Finiteness of the four generating sets, independent of the number
of paths and of the number of members of a cover. -/
structure Cells.IsFinite (K : Cells V) : Prop where
  /-- Finitely many vertices. -/
  vertices : Finite V
  /-- Finitely many named edges. -/
  edges : Finite (Edge V)
  /-- Finitely many named faces. -/
  faces : Finite K.F
  /-- Finitely many named three-cells. -/
  triples : Finite K.G

end SHIGURE.Ariadne
