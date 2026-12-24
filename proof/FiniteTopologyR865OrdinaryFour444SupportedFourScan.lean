module

public import FiniteTopologyR865OrdinaryFourLocalGeometry
public import FiniteTopologyLSWeakDeletionSortedLayerSupportedUpperFibre
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure
open private accepted_of_scanFiltered from FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

private theorem compatibleScan_of_every_multiset {cache : Array Bool} {options : List Nat}
    {count minimum : Nat} {prior : Rows} {test : Rows → Bool}
    (before : prior.reverse.Pairwise (fun a b => compatible cache a b = true))
    (verify : ∀ rest ∈ maskMultisets options count minimum,
      (prior.reverse ++ rest).Pairwise (fun a b => compatible cache a b = true) →
      test (prior.reverse ++ rest) = true) :
    scanCompatibleMasks options cache count minimum prior test = true := by
  induction count generalizing minimum prior with
  | zero =>
      have member : [] ∈ maskMultisets options 0 minimum := by simp [maskMultisets]
      simpa only [scanCompatibleMasks, List.append_nil] using
        verify [] member (by simpa only [List.append_nil] using before)
  | succ count ih =>
      rw [scanCompatibleMasks.eq_2]
      apply List.all_eq_true.mpr
      intro s present
      by_cases allow : (decide (minimum ≤ s) && prior.all (fun t => compatible cache t s)) = true
      · obtain ⟨within, compatibleWithPrior⟩ := Bool.and_eq_true_iff.mp allow
        simp only [allow, Bool.not_true, Bool.false_or]
        have next : (s :: prior).reverse.Pairwise (fun a b => compatible cache a b = true) := by
          rw [List.reverse_cons, List.pairwise_append]
          refine ⟨before, by simp, ?_⟩
          intro a ha b hb
          have eq : b = s := List.mem_singleton.mp hb
          subst b
          exact List.all_eq_true.mp compatibleWithPrior a (List.mem_reverse.mp ha)
        apply ih next
        intro rest accepted pairwise
        have member : s :: rest ∈ maskMultisets options (count + 1) minimum := by
          simp only [maskMultisets]
          exact List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨present, within⟩,
            List.mem_map.mpr ⟨rest, accepted, rfl⟩⟩
        have rearrange : (s :: prior).reverse ++ rest = prior.reverse ++ s :: rest := by
          simp [List.reverse_cons, List.append_assoc]
        simpa only [rearrange] using verify (s :: rest) member (rearrange ▸ pairwise)
      · simp only [Bool.eq_false_iff.mpr allow, Bool.not_false, Bool.true_or]

private theorem compatibleScan_of_filteredLast {cache : Array Bool} {options : List Nat}
    {count : Nat} {test : Rows → Bool} (done : scanFilteredLast cache count options [] test = true) :
    scanCompatibleMasks options cache count 0 [] test = true := by
  rw [scanFilteredLast_eq] at done
  apply compatibleScan_of_every_multiset (before := by simp)
  intro rest registered pairs
  obtain ⟨counted, sorted, choices⟩ := mem_maskMultisets_iff.mp registered
  exact accepted_of_scanFiltered done counted (fun t m => (choices t m).1) sorted pairs

/-- Filter the last two supports by the lower vertices still needing two upper incidences. -/
def scanSupportedUpperFour (width : Nat) (cache : Array Bool) (options : List Nat)
    (test : Rows → Bool) : Bool :=
  options.all fun a =>
    let later := options.filter fun b => decide (a ≤ b) && compatible cache a b
    later.all fun b =>
      let rest := later.filter fun c => decide (b ≤ c) && compatible cache b c
      scanSupportedUpperLastTwo width cache rest [a,b] test

/-- A checked filtered scan supplies the full compatible scan obligation. -/
theorem ordinaryFourGeometryScan_of_supported_four {width : Nat} {cache : Array Bool}
    {options : List Nat} {initial : Rows} {accept : Rows → Rows → Bool}
    {witnesses : List RankPrefixWitness}
    (known : scanSupportedUpperFour width cache options
      (ordinaryFourGeometryLeaf width accept witnesses initial) = true) :
    scanCompatibleMasks options cache 4 0 []
      (ordinaryFourGeometryLeaf width accept witnesses initial) = true := by
  apply compatibleScan_of_filteredLast
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro a aPresent
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro b bPresent
  have outer := List.all_eq_true.mp known a aPresent
  have selected := List.all_eq_true.mp outer b bPresent
  apply scanFilteredLast_two_of_supported selected
  intro c d insufficient
  simp only [ordinaryFourGeometryLeaf, insufficient, Bool.not_false, Bool.true_or, Bool.or_true]

#print axioms ordinaryFourGeometryScan_of_supported_four

end FiniteTopology.SortedLayerCatalogue