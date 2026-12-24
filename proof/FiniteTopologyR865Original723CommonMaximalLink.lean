module

public import FiniteTopologyModernSharpDropProof
public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure
open R865DeepSixThreshold.RepeatedMiddle

/-- The old two-column rectangle obstruction only needs a height-one order
to label all nonmaximal elements in the two lower classes. -/
theorem not_contractible_upper_of_height_one_square
    {P : Type} [PartialOrder P] [Finite P] (height : HeightLEOne P)
    {l r a b : P} (lr : l ≠ r) (ab : a ≠ b)
    (la : l < a) (ra : r < a) (lb : l < b) (rb : r < b)
    (contractible : ContractibleSpace (WithUpperSet P)) : False := by
  apply no_contractible_square_of_height_one (fun {x y} edge => ?_) lr ab la lb ra rb contractible
  refine ⟨?_,fun min => min.not_lt edge⟩
  intro z zx
  rcases lt_or_eq_of_le zx with strict | same
  · exact (height strict edge).elim
  · exact same.ge

/-- Adding one minimal point makes a height-one order with two common
maximal successors contractible only when that point is least. -/
theorem least_of_contractible_common_maximal_extension
    {U : Type} [PartialOrder U] [Finite U] {v : U} (minimum : IsMin v)
    (oldHeight : HeightLEOne {y : U // y ≠ v})
    (oldLows : ∃ i j : {y : U // y ≠ v}, i ≠ j ∧ ¬ IsMax i ∧ ¬ IsMax j)
    (oldColumns : ∃ a b : {y : U // y ≠ v}, a ≠ b ∧
      ∀ i : {y : U // y ≠ v}, ¬ IsMax i → i < a ∧ i < b)
    (contractible : ContractibleSpace (WithUpperSet U)) :
    ∀ z : U, v ≤ z := by
  classical
  let Old := {y : U // y ≠ v}
  let Keep := {y : U // ¬ (v < y ∧ ¬ IsMax y)}
  have oldMax (z : Old) : IsMax z ↔ IsMax z.val := by
    constructor
    · intro h y zy
      by_cases eq : y = v
      · subst y
        exact minimum zy
      · exact h (show z ≤ (⟨y,eq⟩ : Old) from zy)
    · intro h y zy
      exact h zy
  have keptV : ¬ (v < v ∧ ¬ IsMax v) := fun h => lt_irrefl v h.1
  let pin : Keep := ⟨v,keptV⟩
  let retain (z : U) : Keep := if h : ¬ (v < z ∧ ¬ IsMax z) then ⟨z,h⟩ else pin
  have retainMono : Monotone retain := by
    intro x y le
    by_cases kx : ¬ (v < x ∧ ¬ IsMax x)
    · by_cases ky : ¬ (v < y ∧ ¬ IsMax y)
      · exact show (retain x).val ≤ (retain y).val by simpa only [retain,dif_pos kx,dif_pos ky] using le
      · by_contra outside
        have xy : x < y := lt_of_le_of_ne le (fun eq => ky (eq ▸ kx))
        have xne : x ≠ v := by
          intro eq
          exact outside (show (retain x).val ≤ (retain y).val by
            simpa only [eq,retain,dif_pos keptV,dif_neg ky,pin] using (show v ≤ v from le_rfl))
        have ⟨vy, yNonMax⟩ := not_not.mp ky
        have yne : y ≠ v := vy.ne.symm
        have oldY : ¬ IsMax (⟨y,yne⟩ : Old) := fun max => yNonMax ((oldMax _).mp max)
        obtain ⟨z,yz⟩ := not_isMax_iff.mp oldY
        exact oldHeight (show (⟨x,xne⟩ : Old) < ⟨y,yne⟩ from xy) yz
    · by_cases ky : ¬ (v < y ∧ ¬ IsMax y)
      · have vx : v < x := (not_not.mp kx).1
        exact show (retain x).val ≤ (retain y).val by
          simpa only [retain,dif_neg kx,dif_pos ky,pin] using vx.le.trans le
      · simpa only [retain,dif_neg kx,dif_neg ky] using (show pin ≤ pin from le_rfl)
  let injectOrder : Keep →o U := ⟨Subtype.val,fun _ _ h => h⟩
  let project : U →o Keep := ⟨retain,retainMono⟩
  have fixed (q : Keep) : project (injectOrder q) = q := by
    exact Subtype.ext (show (retain q.val).val = q.val by simp only [retain,dif_pos q.property])
  have keepContracts := upper_contractible_of_order_retract injectOrder project fixed contractible
  have keepHeight : HeightLEOne Keep := by
    intro a b c ab bc
    change a.val < b.val at ab
    change b.val < c.val at bc
    have bn : b.val ≠ v := fun eq => minimum.not_lt (eq ▸ ab)
    have cn : c.val ≠ v := fun eq => minimum.not_lt (eq ▸ bc)
    have an : a.val ≠ v := by
      intro eq
      have vb : v < b.val := Eq.mp (congrArg (fun z : U => z < b.val) eq) ab
      exact b.property ⟨vb,fun maxim => maxim.not_lt bc⟩
    exact oldHeight (show (⟨a.val,an⟩ : Old) < ⟨b.val,bn⟩ from ab)
      (show (⟨b.val,bn⟩ : Old) < ⟨c.val,cn⟩ from bc)
  obtain ⟨i,j,ij,im,jm⟩ := oldLows
  obtain ⟨a,b,ab,columns⟩ := oldColumns
  have topOld {i q : Old} (iq : i < q) : IsMax q := by
    intro z qz
    rcases lt_or_eq_of_le qz with edge | same
    · exact (oldHeight iq edge).elim
    · exact same.ge
  have topA := (oldMax a).mp (topOld (columns i im).1)
  have topB := (oldMax b).mp (topOld (columns i im).2)
  let A : Keep := ⟨a.val,fun h => h.2 topA⟩
  let B : Keep := ⟨b.val,fun h => h.2 topB⟩
  have apartA : A ≠ B := fun eq => ab (Subtype.ext (congrArg (fun z : Keep => z.val) eq))
  obtain ⟨k,kn,vk⟩ : ∃ k : Old, ¬ IsMax k ∧ v < k.val := by
    by_contra! no
    let I : Keep := ⟨i.val,fun h => no i im h.1⟩
    let J : Keep := ⟨j.val,fun h => no j jm h.1⟩
    exact not_contractible_upper_of_height_one_square keepHeight
      (fun eq => ij (Subtype.ext (congrArg (fun z : Keep => z.val) eq))) apartA
      (show I < A from (columns i im).1) (show J < A from (columns j jm).1)
      (show I < B from (columns i im).2) (show J < B from (columns j jm).2) keepContracts
  have va : v < a.val := vk.trans (columns k kn).1
  have vb : v < b.val := vk.trans (columns k kn).2
  have above (w : Old) (wn : ¬ IsMax w) : v < w.val := by
    by_contra no
    let W : Keep := ⟨w.val,fun h => no h.1⟩
    have diff : pin ≠ W := fun eq => w.property (congrArg (fun z : Keep => z.val) eq).symm
    exact not_contractible_upper_of_height_one_square keepHeight diff apartA
      (show pin < A from va) (show W < A from (columns w wn).1)
      (show pin < B from vb) (show W < B from (columns w wn).2) keepContracts
  intro z
  by_contra no
  have ne : z ≠ v := fun same => no same.ge
  have maxim : IsMax z := by
    by_contra contrary
    exact no (above ⟨z,ne⟩ (fun h => contrary ((oldMax _).mp h))).le
  have isolate (y : U) (edge : y ≤ z ∨ z ≤ y) : y = z := by
    rcases edge with yz | zy
    · rcases lt_or_eq_of_le yz with strict | same
      · have yn : y ≠ v := fun eq => no (eq ▸ strict.le)
        have nonMax : ¬ IsMax y := fun h => h.not_lt strict
        exact (no (((above ⟨y,yn⟩ (fun h => nonMax ((oldMax _).mp h))).trans strict).le)).elim
      · exact same
    · exact le_antisymm (maxim zy) zy
  exact ne (eq_of_isolated_in_contractible_upper contractible z isolate v).symm

#print axioms not_contractible_upper_of_height_one_square
#print axioms least_of_contractible_common_maximal_extension

end FiniteTopology.WeakTwoThirteenSevenTwoModern
