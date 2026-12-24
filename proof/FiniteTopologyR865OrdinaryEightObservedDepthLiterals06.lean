module

public import FiniteTopologyR865OrdinaryEightObservedDepthCheck
public import ThirteenNoBeatFilteredShard45
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I211200
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I211201
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I211202
public import ThirteenNoBeatFilteredShard46
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I240000
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I240001
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I240002
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I240003
public import ThirteenNoBeatFilteredShard47
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I249600
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I259200
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I259201
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I259202

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

theorem check_a3b5i2112 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2112.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2112 = fixedDepth_a3b5i2112_0 ++ fixedDepth_a3b5i2112_1 ++ fixedDepth_a3b5i2112_2 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2112_0,checkedFixedDepth_a3b5i2112_1,checkedFixedDepth_a3b5i2112_2,Bool.true_and]

#print axioms check_a3b5i2112

theorem check_a3b5i2400 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2400.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2400 = fixedDepth_a3b5i2400_0 ++ fixedDepth_a3b5i2400_1 ++ fixedDepth_a3b5i2400_2 ++ fixedDepth_a3b5i2400_3 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2400_0,checkedFixedDepth_a3b5i2400_1,checkedFixedDepth_a3b5i2400_2,checkedFixedDepth_a3b5i2400_3,Bool.true_and]

#print axioms check_a3b5i2400

theorem check_a3b5i2496 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2496.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2496 = fixedDepth_a3b5i2496_0 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2496_0,Bool.true_and]

#print axioms check_a3b5i2496

theorem check_a3b5i2592 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2592.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2592 = fixedDepth_a3b5i2592_0 ++ fixedDepth_a3b5i2592_1 ++ fixedDepth_a3b5i2592_2 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2592_0,checkedFixedDepth_a3b5i2592_1,checkedFixedDepth_a3b5i2592_2,Bool.true_and]

#print axioms check_a3b5i2592

end FiniteTopology.WeakTwoThirteenEightTallBoundary
