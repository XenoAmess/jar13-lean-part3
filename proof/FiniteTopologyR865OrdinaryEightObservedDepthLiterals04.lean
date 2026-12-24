module

public import FiniteTopologyR865OrdinaryEightObservedDepthCheck
public import ThirteenNoBeatFilteredShard38
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I076800
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I086400
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I086401
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I086402
public import ThirteenNoBeatFilteredShard42
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I153600
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I163200
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I163201
public import FiniteTopologyR865OrdinaryEightObservedDepthIsolatedA3B5I163202

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

theorem check_a3b5i0768 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i0768.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i0768 = fixedDepth_a3b5i0768_0 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i0768_0,Bool.true_and]

#print axioms check_a3b5i0768

theorem check_a3b5i0864 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i0864.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i0864 = fixedDepth_a3b5i0864_0 ++ fixedDepth_a3b5i0864_1 ++ fixedDepth_a3b5i0864_2 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i0864_0,checkedFixedDepth_a3b5i0864_1,checkedFixedDepth_a3b5i0864_2,Bool.true_and]

#print axioms check_a3b5i0864

theorem check_a3b5i1536 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i1536.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i1536 = fixedDepth_a3b5i1536_0 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i1536_0,Bool.true_and]

#print axioms check_a3b5i1536

theorem check_a3b5i1632 :
    ThirteenNoBeatLayout.FilteredShards.a3b5i1632.all (checkObserved 3 5) = true := by
  have same : ThirteenNoBeatLayout.FilteredShards.a3b5i1632 = fixedDepth_a3b5i1632_0 ++ fixedDepth_a3b5i1632_1 ++ fixedDepth_a3b5i1632_2 := rfl
  simpa only [same,List.all_append,checkedFixedDepth_a3b5i1632_0,checkedFixedDepth_a3b5i1632_1,checkedFixedDepth_a3b5i1632_2,Bool.true_and]

#print axioms check_a3b5i1632

end FiniteTopology.WeakTwoThirteenEightTallBoundary
