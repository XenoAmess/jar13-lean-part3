module

public import FiniteTopologyR865OrdinaryEightObservedDepthCheck
public import ThirteenNoBeatFilteredShard48
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I268800
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I268801
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I268802
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I278400
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I278401
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I278402
public import ThirteenNoBeatFilteredShard49
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I288000
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I288001
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I288002
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I288003
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I297600

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

theorem check_a3b5i2688 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2688.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2688 = fixedDepth_a3b5i2688_0 ++ fixedDepth_a3b5i2688_1 ++ fixedDepth_a3b5i2688_2 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2688_0,checkedFixedDepth_a3b5i2688_1,checkedFixedDepth_a3b5i2688_2,Bool.true_and]

#print axioms check_a3b5i2688

theorem check_a3b5i2784 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2784.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2784 = fixedDepth_a3b5i2784_0 ++ fixedDepth_a3b5i2784_1 ++ fixedDepth_a3b5i2784_2 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2784_0,checkedFixedDepth_a3b5i2784_1,checkedFixedDepth_a3b5i2784_2,Bool.true_and]

#print axioms check_a3b5i2784

theorem check_a3b5i2880 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2880.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2880 = fixedDepth_a3b5i2880_0 ++ fixedDepth_a3b5i2880_1 ++ fixedDepth_a3b5i2880_2 ++ fixedDepth_a3b5i2880_3 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2880_0,checkedFixedDepth_a3b5i2880_1,checkedFixedDepth_a3b5i2880_2,checkedFixedDepth_a3b5i2880_3,Bool.true_and]

#print axioms check_a3b5i2880

theorem check_a3b5i2976 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i2976.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i2976 = fixedDepth_a3b5i2976_0 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i2976_0,Bool.true_and]

#print axioms check_a3b5i2976

end FiniteTopology.WeakTwoThirteenEightTallBoundary
