import Formal.SHIGURE.Part4.Ariadne.PinPointRecover

/-! # Shared data in the existence test of Proposition 11.10

## Implementation notes

The sigma type keeps both endpoints with the paths and comparison.
A typed map suffices for restriction, even without injectivity.
Each region enforces its own fixed cells and scripts. For existence
only fixed edges, candidate permissions and the shared face laws
are needed. Equal reference operations give equal linear parts.
The original lifts are reconstructed separately by `mem_value_iff`.
Neither finiteness nor a choice of local coordinates is used.
-/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)
variable {Y : Type i} [Quiver.{j} Y] {T : Cells Y}
  (M : Layout T) (P Q : Edge Y → (A ≃ᵃ[k] A)) (d : T.F → A)
  (matchQ : ∀ f, (word Q (T.left f)).linear = (word Q (T.right f)).linear)

/-- The name of a whole-region edge over a shared primitive edge. -/
def link (m : V ⥤q Y) (e : Edge V) : Edge Y := ⟨m.obj e.1, m.obj e.2.1, m.map e.2.2⟩

/-- A face comparison with both typed words, including parallel names. -/
abbrev Law (Y : Type i) [Quiver.{j} Y] (A : Type t) :=
  Σ u v : Y, Path u v × Path u v × A

/-- Only the shared data used to restrict actual repairs are needed
for the existence argument. The original lifts can differ on both
sides. In particular no identification of internal names is used. -/
structure Region (D : Layout K) (R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A)
    (M : Layout T) (Q : Edge Y → (A ≃ᵃ[k] A)) (d : T.F → A) where
  /-- Map on shared primitive names. -/
  map : V ⥤q Y
  /-- An original law in the whole presentation for every shared law. -/
  face : K.F → T.F
  /-- The same two words and specified comparison at their common target. -/
  law : ∀ f, (⟨map.obj (K.src f), map.obj (K.tgt f), map.mapPath (K.left f),
      map.mapPath (K.right f), c f⟩ : Law Y A) =
    ⟨T.src (face f), T.tgt (face f), T.left (face f), T.right (face f), d (face f)⟩
  /-- Each reference is shared literally. -/
  ref : ∀ e, Q (link map e) = R e
  /-- The original fixed edges remain fixed. -/
  fixed : ∀ e ∈ D.P.edges, link map e ∈ M.P.edges
  /-- Shared candidates keep their names. -/
  candidate : ∀ e ∈ D.candidates, link map e ∈ M.candidates

/-- Path evaluation commutes with restriction to shared edge names. -/
theorem word_link (m : V ⥤q Y) (N : Edge Y → (A ≃ᵃ[k] A)) (a : Path x y) :
    word (N ∘ link m) a = word N (m.mapPath a) := by
  induction a with
  | nil => rfl
  | @cons y z a e h =>
    change N (link m ⟨y,z,e⟩) * word (N ∘ link m) a =
      N (link m ⟨y,z,e⟩) * word N (m.mapPath a)
    rw [h]

end SHIGURE.Ariadne.Pin
