import Formal.SHIGURE.Part5.Diagnostics.OrderedTupleSupport
import Formal.SHIGURE.Part5.Diagnostics.OrderedMovePair

/-!
# 構成16.2a　完全対応を診断比較へ適用する

## Implementation notes

量の値は同型の逆で引き戻してから粗視化する。Law の入力側と結論側の両方で指定評価を照合し、所属条件は移動先の宣言から計算し直す。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)}
  (e : X ≅ Y) (q : X.obj.lang.P.signature.Quantity) (l : X.obj.lang.P.laws.LawName)
  {Γ : List X.obj.lang.P.signature.SortType} (p : Formula X.obj.lang.P.signature Γ)
  {S : Type w} (rows : S → Tuple X q l p)

/-- 構成16.2a の記録の全評価を構成14.4 の完全対応で運んでも変わらない。 -/
theorem tupleData_eq :
    tupleData (e.hom.map.lang.names.onQuantity q) (e.hom.map.lang.laws l)
      (e.hom.map.lang.names.formula p) (tupleEquiv e q l p ∘ rows) = tupleData q l p rows := by
  unfold tupleData
  congr 1
  funext i side s
  exact propext (tupleEquiv_law e q l p (rows s) side)

/-- 構成16.2a の原始観測の引き戻し。定理14.5 の全単射で量の値を戻す。 -/
theorem tupleValue_eq :
    (fun s => (Base.pointEquiv ((Total.projection K (native I)).mapIso e)).symm
      (Native.observe Y (e.hom.map.lang.names.onQuantity q)
        (tupleEquiv e q l p (rows s)).2.1)) =
      (fun s => Native.observe X q (rows s).2.1) := by
  funext s
  rw [tupleEquiv_observe, Equiv.symm_apply_apply]

variable [Finite S] {U : DeclarationContext X.obj.lang.P}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder F.Index] [Finite F.Index]

/-- 構成16.2a の同時移送。有限個の記録の位置を保持し、構成14.4 の同型に従って
移した入力、事実、量、Law、関係と宣言被覆から再び構成した比較が一致する。 -/
theorem tuple_compare {R : Type*} (g : Base.Point X.base → R)
    (a : F.Index → C.Index) (ha : Monotone a) (sub : ∀ i, F.piece i ≤ C.piece (a i))
    (Λ : Type*) [CommRing Λ] :
    let n := voc e
    let q' := e.hom.map.lang.names.onQuantity q
    let l' := e.hom.map.lang.laws l
    let p' := e.hom.map.lang.names.formula p
    let rows' := tupleEquiv e q l p ∘ rows
    let back := (Base.pointEquiv ((Total.projection K (native I)).mapIso e)).symm
    letI : LinearOrder (moveCover n C).Index := inferInstanceAs (LinearOrder C.Index)
    letI : Finite (moveCover n C).Index := inferInstanceAs (Finite C.Index)
    letI : LinearOrder (moveCover n F).Index := inferInstanceAs (LinearOrder F.Index)
    letI : Finite (moveCover n F).Index := inferInstanceAs (Finite F.Index)
    HEq (comparePair (tupleData q' l' p' rows') (fun s => back (Native.observe Y q' (rows' s).2.1))
      g (moveCover n C) (moveCover n F) (tupleRefs q' l' p' ∘ rows')
      a ha (fun i _ h => sub i h) Λ)
      (comparePair (tupleData q l p rows) (fun s => Native.observe X q (rows s).2.1) g C F
        (tupleRefs q l p ∘ rows) a ha sub Λ) := by
  dsimp only [Function.comp_apply]
  rw [tupleData_eq, tupleValue_eq e q l p rows]
  exact move_comparePair (voc e) _ _ C F _ _ (fun s => tupleRefs_map e q l p (rows s))
    g a ha sub Λ

end SHIGURE.Diagnostic.Refinement
