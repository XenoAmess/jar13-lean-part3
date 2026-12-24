module

public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernGeometry
public import FiniteTopologyTopologicalEncoding
public import FiniteTopologyModernMarkedProfile
import all FiniteTopologyLSMarkedThirteenModernContractibleLinks
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Decompose any marked finite order into its two strict links and its incomparable part. -/

namespace FiniteTopology.MarkedOrder.Attachment

open Topology
open ThirteenDualPath.Arithmetic (bits bits_bound bits_testBit)
open ThirteenDualOneOutsider (ideals mem_ideals_iff)
open private card_splitMark from FiniteTopologyLSMarkedThirteenModernContractibleLinks

abbrev Places (l u k : Nat) := ((Fin l ⊕ Fin 1) ⊕ Fin u) ⊕ Fin k

def place (l u k : Nat) : Places l u k ≃ Fin (l+1+u+k) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin u))).trans finSumFinEquiv)
    (Equiv.refl (Fin k))).trans finSumFinEquiv

def mark (l u k : Nat) : Fin (l+1+u+k) := place l u k (.inl (.inl (.inr 0)))

def relation {l u k : Nat} (below above aside : Rows) (down up : Fin k → Nat) :
    Places l u k → Places l u k → Bool
  | .inl (.inl (.inl i)), .inl (.inl (.inl j)) => strict below i j
  | .inl (.inl (.inl _)), .inl (.inl (.inr _)) => true
  | .inl (.inl (.inl _)), .inl (.inr _) => true
  | .inl (.inl (.inl i)), .inr t => (down t).testBit i
  | .inl (.inl (.inr _)), .inl (.inr _) => true
  | .inl (.inr i), .inl (.inr j) => strict above j i
  | .inr t, .inl (.inr j) => (up t).testBit j
  | .inr s, .inr t => strict aside s t
  | _, _ => false

def rows (l u k : Nat) (below above aside : Rows) (down up : Fin k → Nat) : Rows :=
  List.ofFn fun i : Fin (l+1+u+k) => bits (fun j =>
    if small : j < l+1+u+k then
      relation below above aside down up ((place l u k).symm i) ((place l u k).symm ⟨j,small⟩)
    else false) (l+1+u+k)

theorem strict_rows {l u k : Nat} (below above aside : Rows) (down up : Fin k → Nat)
    (i j : Fin (l+1+u+k)) :
    strict (rows l u k below above aside down up) i j =
      relation below above aside down up ((place l u k).symm i) ((place l u k).symm j) := by
  simp only [strict, rows, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some]
  rw [bits_testBit _ j.isLt]
  simp [j.isLt]

theorem covers_actual {P : Type} [PartialOrder P] [Finite P] {x : P}
    {l u k : Nat} {b a c : Rows} {bl : StrictOrder l b} {ab : StrictOrder u a} {s : StrictOrder k c}
    (low : CategoryOrder bl ≃o {y : P // y < x})
    (high : CategoryOrder ab ≃o {y : P // x < y}ᵒᵈ)
    (aside : CategoryOrder s ≃o {y : P // ¬ y ≤ x ∧ ¬ x ≤ y})
    (size : Nat.card P = l+1+u+k) :
    ∃ down : Fin k → Nat, ∃ up : Fin k → Nat,
      (∀ t, down t ∈ ideals l b) ∧ (∀ t, up t ∈ ideals u a) ∧
      ∃ order : StrictOrder (l+1+u+k) (rows l u k b a c down up),
        ∃ iso : CategoryOrder order ≃o P, iso (mark l u k) = x := by
  classical
  let L (i : Fin l) := low i
  let U (i : Fin u) := OrderDual.ofDual (high i)
  let A (i : Fin k) := aside i
  let actual : Places l u k → P :=
    Sum.elim (Sum.elim (Sum.elim (fun i => (L i).val) (fun _ => x)) (fun i => (U i).val))
      (fun i => (A i).val)
  have onto : Function.Surjective actual := by
    intro y
    by_cases below : y < x
    · obtain ⟨i, hi⟩ := low.surjective ⟨y,below⟩
      exact ⟨.inl (.inl (.inl i)), congrArg Subtype.val hi⟩
    by_cases above : x < y
    · obtain ⟨i, hi⟩ := high.surjective (OrderDual.toDual (⟨y,above⟩ : {y : P // x < y}))
      exact ⟨.inl (.inr i), congrArg (fun a => (OrderDual.ofDual a).val) hi⟩
    by_cases eq : y = x
    · exact ⟨.inl (.inl (.inr 0)), eq.symm⟩
    obtain ⟨i, hi⟩ := aside.surjective ⟨y,
      fun le => below (lt_of_le_of_ne le eq),
      fun le => above (lt_of_le_of_ne le (Ne.symm eq))⟩
    exact ⟨.inr i, congrArg Subtype.val hi⟩
  let _ : Fintype P := Fintype.ofFinite _
  let cardinal := Fintype.equivFinOfCardEq
    ((Nat.card_eq_fintype_card (α := P)).symm.trans size)
  have inj : Function.Injective actual := by
    have both : Function.Injective ((place l u k).symm ∘ cardinal ∘ actual) :=
      (Finite.injective_iff_surjective (f := (place l u k).symm ∘ cardinal ∘ actual)).mpr
        ((place l u k).symm.surjective.comp (cardinal.surjective.comp onto))
    exact fun _ _ eq => both (congrArg ((place l u k).symm ∘ cardinal) eq)
  let labels := (place l u k).symm.trans (Equiv.ofBijective actual ⟨inj,onto⟩)
  let encode {n : Nat} (predicate : Fin n → Bool) : Nat :=
    bits (fun i => if h : i < n then predicate ⟨i,h⟩ else false) n
  let down (t : Fin k) := encode (fun i : Fin l => decide ((L i).val < (A t).val))
  let up (t : Fin k) := encode (fun i : Fin u => decide ((A t).val < (U i).val))
  have lowEdge (i j : Fin l) : strict b i j = true ↔ (L i).val < (L j).val :=
    low.lt_iff_lt.symm
  have highEdge (i j : Fin u) : strict a i j = true ↔ (U j).val < (U i).val :=
    high.lt_iff_lt.symm
  have downBit (t : Fin k) (i : Fin l) :
      (down t).testBit i.val = true ↔ (L i).val < (A t).val := by
    simp [down,encode,bits_testBit _ i.isLt,i.isLt]
  have upBit (t : Fin k) (i : Fin u) :
      (up t).testBit i.val = true ↔ (A t).val < (U i).val := by
    simp [up,encode,bits_testBit _ i.isLt,i.isLt]
  have relationSpec (i j : Places l u k) :
      relation b a c down up i j = true ↔ actual i < actual j := by
    rcases i with (((i | i) | i) | i) <;> rcases j with (((j | j) | j) | j)
    · exact lowEdge i j
    · simp [relation, actual, (L i).property]
    · simp [relation, actual, (L i).property.trans (U j).property]
    · exact downBit j i
    · simp [relation, actual, (not_lt_of_ge (L j).property.le)]
    · simp [relation, actual]
    · simp [relation, actual, (U j).property]
    · change false = true ↔ x < (A j).val
      simp only [Bool.false_eq_true, false_iff]
      exact fun edge => (A j).property.2 edge.le
    · simp [relation, actual, (not_lt_of_ge ((L j).property.trans (U i).property).le)]
    · simp [relation, actual, (not_lt_of_ge (U i).property.le)]
    · exact highEdge j i
    · change false = true ↔ (U i).val < (A j).val
      simp only [Bool.false_eq_true, false_iff]
      exact fun edge => (A j).property.2 ((U i).property.le.trans edge.le)
    · change false = true ↔ (A i).val < (L j).val
      simp only [Bool.false_eq_true, false_iff]
      exact fun edge => (A i).property.1 (edge.le.trans (L j).property.le)
    · change false = true ↔ (A i).val < x
      simp only [Bool.false_eq_true, false_iff]
      exact fun edge => (A i).property.1 edge.le
    · exact upBit i j
    · exact aside.lt_iff_lt.symm
  have strictSpec (i j : Fin (l+1+u+k)) :
      strict (rows l u k b a c down up) i j = true ↔ labels i < labels j := by
    rw [strict_rows]
    exact relationSpec ((place l u k).symm i) ((place l u k).symm j)
  let order : StrictOrder (l+1+u+k) (rows l u k b a c down up) :=
    ⟨fun i => Bool.eq_false_iff.mpr fun loop => (lt_irrefl _) ((strictSpec i i).mp loop),
     fun i j k ij jk => (strictSpec i k).mpr (((strictSpec i j).mp ij).trans ((strictSpec j k).mp jk))⟩
  let iso : CategoryOrder order ≃o P := ⟨labels,fun {i j} => by
    let i' : Fin (l+1+u+k) := i
    let j' : Fin (l+1+u+k) := j
    change labels i' ≤ labels j' ↔ i' = j' ∨ strict (rows l u k b a c down up) i' j' = true
    rw [le_iff_eq_or_lt,labels.apply_eq_iff_eq,strictSpec]⟩
  refine ⟨down,up,?_,?_,order,iso,?_⟩
  · intro t
    exact (mem_ideals_iff (down t)).mpr ⟨bits_bound _ _,
      fun i j edge bit => (downBit t i).mpr
        (((lowEdge i j).mp edge).trans ((downBit t j).mp bit))⟩
  · intro t
    exact (mem_ideals_iff (up t)).mpr ⟨bits_bound _ _,
      fun i j edge bit => (upBit t i).mpr
        (((upBit t j).mp bit).trans ((highEdge i j).mp edge))⟩
  · change actual ((place l u k).symm (place l u k (.inl (.inl (.inr 0))))) = x
    rw [Equiv.symm_apply_apply]
    rfl

theorem comparable_outsiders_force_ideal_inclusions {l u k : Nat} {b a c : Rows}
    {down up : Fin k → Nat} (order : StrictOrder (l+1+u+k) (rows l u k b a c down up))
    {i j : Fin k} (related : strict c i j = true) :
    (∀ v : Fin l, (down i).testBit v = true → (down j).testBit v = true) ∧
    (∀ v : Fin u, (up j).testBit v = true → (up i).testBit v = true) := by
  let cut := rows l u k b a c down up
  let out (t : Fin k) := place l u k (.inr t)
  let low (v : Fin l) := place l u k (.inl (.inl (.inl v)))
  let high (v : Fin u) := place l u k (.inl (.inr v))
  have between : strict cut (out i) (out j) = true := by
    rw [show cut = rows l u k b a c down up from rfl, strict_rows]
    simpa only [out,Equiv.symm_apply_apply,relation] using related
  have bottom (v : Fin l) (t : Fin k) : strict cut (low v) (out t) = (down t).testBit v := by
    rw [show cut = rows l u k b a c down up from rfl, strict_rows]
    simp only [low,out,Equiv.symm_apply_apply,relation]
  have top (t : Fin k) (v : Fin u) : strict cut (out t) (high v) = (up t).testBit v := by
    rw [show cut = rows l u k b a c down up from rfl, strict_rows]
    simp only [out,high,Equiv.symm_apply_apply,relation]
  constructor
  · intro v chosen
    rw [← bottom v j]
    exact order.trans _ _ _ ((bottom v i).trans chosen) between
  · intro v chosen
    rw [← top i v]
    exact order.trans _ _ _ between ((top j v).trans chosen)


theorem actual_block_representation (M : MarkedOrder.{0}) [Finite M.Point] :
    let l := Nat.card {y : M.Point // y < M.mark}
    let u := Nat.card {y : M.Point // M.mark < y}
    let k := Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y}
    ∃ b a c : Rows, ∃ down up : Fin k → Nat,
      (∀ t, down t ∈ ideals l b) ∧ (∀ t, up t ∈ ideals u a) ∧
        ∃ order : StrictOrder (l+1+u+k) (rows l u k b a c down up),
          ∃ labels : CategoryOrder order ≃o M.Point, labels (mark l u k) = M.mark := by
  let L := {y : M.Point // y < M.mark}
  let U := {y : M.Point // M.mark < y}
  let O := {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y}
  obtain ⟨b,bl,_,⟨lower⟩⟩ := exists_strictOrder_rows L (n := Nat.card L) rfl
  obtain ⟨a,ab,_,⟨upper⟩⟩ := exists_strictOrder_rows Uᵒᵈ (n := Nat.card U) rfl
  obtain ⟨c,ac,_,⟨outside⟩⟩ := exists_strictOrder_rows O (n := Nat.card O) rfl
  have split := card_splitMark (x := M.mark)
  have total : Nat.card M.Point = Nat.card L + 1 + Nat.card U + Nat.card O := by
    dsimp [L,U,O]
    omega
  let lowerIso : L ≃o CategoryOrder bl := lower
  let upperIso : Uᵒᵈ ≃o CategoryOrder ab := upper
  let outsideIso : O ≃o CategoryOrder ac := outside
  exact ⟨b,a,c,covers_actual lowerIso.symm upperIso.symm outsideIso.symm total⟩

#print axioms covers_actual
#print axioms comparable_outsiders_force_ideal_inclusions
#print axioms actual_block_representation

end FiniteTopology.MarkedOrder.Attachment
