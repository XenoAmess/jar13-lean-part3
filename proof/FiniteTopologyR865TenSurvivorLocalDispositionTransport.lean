module

public import FiniteTopologyR865TenSurvivorLocalDisposition
public import FiniteTopologyR865TenSurvivorDispositionTransport

@[expose] public section

namespace FiniteTopology.R865TenTargetReplay

open Topology

universe u

theorem VerifiedTenSurvivorDisposition.to_checked_old_row {r : Rows}
    (disposition : VerifiedTenSurvivorDisposition r) :
    r = R865ExceptionalTenUnpadded.exceptionalRow ∨ ExcludesSurvivorRow.{u} r := by
  cases disposition with
  | exceptional same => exact Or.inl same
  | profile absent => exact Or.inr (excludesSurvivorRow_of_profile_absence absent)
  | mixed modelOrder checked denies =>
    right
    intro P _ _ _ x weak sourceCover b floor after t path order actual
    obtain ⟨iso⟩ := (isomorphic_iff_orderIso order modelOrder).mp (rowRelabelingCheck_sound checked)
    let transport : CategoryOrder order ≃o CategoryOrder modelOrder := iso
    exact denies (firstMixedCocycleColouring_of_labelled_survivor_core weak sourceCover path
      modelOrder (transport.symm.trans actual))

theorem excludes_ordinary_at_least_three_first_rise_through_eleven_of_verified_rows
    {bank : Array Rows} (coverage : CoversOriginalTallSurvivors.{u} bank)
    (fixed : ∀ row ∈ bank, VerifiedTenSurvivorDisposition row)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 11) (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {b : Nat} (floor : 3 ≤ b)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 b 2) : False :=
  no_actual_first_cover_rise_through_eleven_of_original_ten_targets coverage
    (fun row listed => (fixed row listed).to_checked_old_row) small connected weak sourceCover floor after

#print axioms VerifiedTenSurvivorDisposition.to_checked_old_row
#print axioms excludes_ordinary_at_least_three_first_rise_through_eleven_of_verified_rows

end FiniteTopology.R865TenTargetReplay
