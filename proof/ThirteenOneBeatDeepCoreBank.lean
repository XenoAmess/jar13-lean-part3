module

public import ThirteenOneBeatCoreQuotientSupport
public import ThirteenOneBeatDeepModel0
public import ThirteenOneBeatDeepModel1
public import ThirteenOneBeatDeepModel2
public import ThirteenOneBeatDeepModel3

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

def deepCoreRows : List Rows := [
[4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0]
]

theorem deep_core_no_first {r : Rows} (ord : StrictOrder 12 r) (listed : r ∈ deepCoreRows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  simp only [deepCoreRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · intro cover
    let xyz := coreOrderIsoFromCoordinates (coordinate := [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10, 11]) ord DeepModel0.order (by decide +kernel)
    exact DeepModel0.no_first (cover.of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr xyz.symm 1)))
  · intro cover
    let xyz := coreOrderIsoFromCoordinates (coordinate := [2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10, 11]) ord DeepModel1.order (by decide +kernel)
    exact DeepModel1.no_first (cover.of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr xyz.symm 1)))
  · intro cover
    let xyz := coreOrderIsoFromCoordinates (coordinate := [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]) ord DeepModel2.order (by decide +kernel)
    exact DeepModel2.no_first (cover.of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr xyz.symm 1)))
  · intro cover
    let xyz := coreOrderIsoFromCoordinates (coordinate := [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]) ord DeepModel3.order (by decide +kernel)
    exact DeepModel3.no_first (cover.of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr xyz.symm 1)))

#print axioms deep_core_no_first

end ThirteenNoBeatLayout.OneBeatCore
