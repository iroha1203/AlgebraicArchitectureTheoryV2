import Formal.SHIGURE.Part4.Ariadne.RecodeData

/-! # Paths of comparisons between presentations of the same actual groupoid

## Implementation notes

The intermediate categories need not have the same objects or arrows.
Use separate indices for the coordinate systems and keep the order and
parenthesization of the functor compositions in the syntax of a path.
-/

namespace SHIGURE.Ariadne.Tree
open CategoryTheory Recode
universe w t
variable {A : Type*} [Category A]

/-- In Theorem 11.7, steps 3 and 4, the common actual groupoid A permits
comparison diagrams to freely mix direct changes, identities and
concatenations. The interpretation retains the whole functor. -/
inductive Path : {X Y : Type w} → [Category.{t} X] → [Category.{t} Y] →
    Coding A X → Coding A Y → Type _
  /-- Keep the same presentation. -/
  | stay {X : Type w} [Category.{t} X] (P : Coding A X) : Path P P
  /-- Restore in P and encode in Q as in step 3. -/
  | move {X Y : Type w} [Category.{t} X] [Category.{t} Y]
      (P : Coding A X) (Q : Coding A Y) : Path P Q
  /-- Keep a chosen intermediate representation. -/
  | chain {X Y Z : Type w} [Category.{t} X] [Category.{t} Y] [Category.{t} Z]
      {P : Coding A X} {Q : Coding A Y} {R : Coding A Z}
      (f : Path P Q) (g : Path Q R) : Path P R

variable {X Y Z : Type w} [Category.{t} X] [Category.{t} Y] [Category.{t} Z]
  {P : Coding A X} {Q : Coding A Y} {R : Coding A Z}

/-- Interpret the comparison syntax of step 4 by composing actual
functors. No coherence condition is part of a path. -/
noncomputable def Path.run (f : Path P Q) : X ⥤ Y := by
  induction f with
  | stay => exact 𝟭 _
  | move p q => exact changeTo p q
  | chain _ _ a b => exact a ⋙ b

/-- Theorem 11.7, step 4. Cancellation at each intermediate presentation
reduces any composite to recovery at the start and encoding at the end. -/
theorem Path.direct (f : Path P Q) : f.run = changeTo P Q := by
  induction f with
  | stay p => exact p.get_put.symm
  | move => rfl
  | chain f g hf hg =>
    change f.run ⋙ g.run = _
    rw [hf, hg, Recode.trans]

/-- Theorem 11.7, step 4. Two routes between fixed presentations of A
agree by strict recovery of the intermediate operations and arrows. -/
theorem Path.commutes (f g : Path P Q) : f.run = g.run := f.direct.trans g.direct.symm

/-- Inverse law for step 4. Any return route to the same presentation
undoes the original one by the two identities of the endpoint coding. -/
theorem Path.inverse (f : Path P Q) (g : Path Q P) : f.run ⋙ g.run = 𝟭 _ := by
  rw [f.direct, g.direct, cancel]

end SHIGURE.Ariadne.Tree
