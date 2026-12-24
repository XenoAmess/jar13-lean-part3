module

public import FiniteTopologyLSMarkedThirteenDualPathModernClosed
import all FiniteTopologyLSMarkedThirteenModernContractibleLinks
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open private card_splitMark outsider_nonempty marked_contractible_above_card_ge_five
  from FiniteTopologyLSMarkedThirteenModernContractibleLinks

private theorem not_card_one {Q : Type} [PartialOrder Q] [Finite Q]
    (noncontractible : ¬ ContractibleSpace (WithUpperSet Q)) : Nat.card Q ≠ 1 := by
  intro size
  let _ : Fintype Q := Fintype.ofFinite Q
  let e := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := Q)).symm.trans size)
  let inhabits : Nonempty Q := ⟨e.symm 0⟩
  let collapsed : Subsingleton Q := ⟨fun x y => e.injective (Subsingleton.elim (e x) (e y))⟩
  let _ : Nonempty (WithUpperSet Q) := inhabits
  let _ : Subsingleton (WithUpperSet Q) := collapsed
  exact noncontractible inferInstance

/-- The full cardinality constraints before the single-link endpoint classification. -/
theorem single_link_size_constraints
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark)) :
    let l := Nat.card {y : M.Point // y < M.mark}
    let u := Nat.card {y : M.Point // M.mark < y}
    let o := Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y}
    l + u + o = 12 ∧ 0 < o ∧
      ((5 ≤ l ∧ u ≠ 1 ∧
        ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}) ∧
        ¬ ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y})) ∨
      (5 ≤ u ∧ l ≠ 1 ∧
        ¬ ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}) ∧
        ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y}))) := by
  obtain ⟨_,_,nonBeat,before,_⟩ := actual_endpoints M actual
  have card := card_splitMark (x := M.mark)
  have existsOutside := outsider_nonempty (x := M.mark) before.2.1
  have oPositive := Finite.card_pos_iff.mpr existsOutside
  refine ⟨by omega,oPositive,?_⟩
  rcases exactly_one_contractible_strict_link M size actual irred with
    ⟨lower,upper⟩ | ⟨upper,lower⟩
  · exact Or.inl ⟨marked_contractible_below_card_ge_five (not_or.mp nonBeat).2 irred lower,
      not_card_one upper,lower,upper⟩
  · exact Or.inr ⟨marked_contractible_above_card_ge_five nonBeat irred upper,
      not_card_one lower,lower,upper⟩

def allowedSizeProfiles : List (Nat × Nat × Nat) := [
  (5,0,7),(5,2,5),(5,3,4),(5,4,3),(5,5,2),(5,6,1),
  (6,0,6),(6,2,4),(6,3,3),(6,4,2),(6,5,1),
  (7,0,5),(7,2,3),(7,3,2),(7,4,1),
  (8,0,4),(8,2,2),(8,3,1),
  (9,0,3),(9,2,1),(10,0,2),(11,0,1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem mem_allowedSizeProfiles {c q k : Nat}
    (total : c + q + k = 12) (large : 5 ≤ c) (notOne : q ≠ 1) (outside : 0 < k) :
    (c,q,k) ∈ allowedSizeProfiles := by
  have cSmall : c < 13 := by omega
  have qSmall : q < 13 := by omega
  have kSmall : k < 13 := by omega
  have allCases : ∀ x y z : Fin 13, x.val + y.val + z.val = 12 →
      5 ≤ x.val → y.val ≠ 1 → 0 < z.val → (x.val,y.val,z.val) ∈ allowedSizeProfiles := by
    decide +kernel
  exact allCases ⟨c,cSmall⟩ ⟨q,qSmall⟩ ⟨k,kSmall⟩ total large notOne outside

#print axioms single_link_size_constraints
#print axioms mem_allowedSizeProfiles

end FiniteTopology.MarkedOrder.ThirteenOneSide
