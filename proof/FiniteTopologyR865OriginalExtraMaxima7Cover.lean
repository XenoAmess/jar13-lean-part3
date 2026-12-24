module

public import FiniteTopologyR865OriginalMaximalGroupCoverCheck
public import FiniteTopologyR865OriginalThirteenSevenTwo227Inputs

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology MaximalGroupCover

set_option maxRecDepth 14000
set_option maxHeartbeats 0

private theorem originalExtraMaxima7_checked :
    originalExtraMaxima7.all (fun entry => (entry.2.length == 6) && checkGroups 11 entry.1 entry.2) = true := by
  decide +kernel

theorem original_cover_of_extraMaxima7Check {r : Rows} (ord : StrictOrder 11 r)
    (hit : originalExtraMaxima7Check r = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 6 := by
  obtain ⟨entry, member, compatible⟩ := List.any_eq_true.mp hit
  have equal : entry.1 = r := beq_iff_eq.mp compatible
  obtain ⟨length, checked⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp originalExtraMaxima7_checked entry member)
  cases equal
  simpa only [beq_iff_eq.mp length] using cover_of_checkGroups ord checked

#print axioms original_cover_of_extraMaxima7Check

end FiniteTopology.WeakDeletionAddSixTwoBeat
