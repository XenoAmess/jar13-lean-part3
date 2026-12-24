module

public import FiniteTopologyTwelveDeepSixFourSeedSift

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open WeakDeletionLevelLayouts

theorem b316_3 : baseTest 3 6 [0,0,0,3] = true := by decide +kernel
theorem b316_5 : baseTest 3 6 [0,0,0,5] = true := by decide +kernel
theorem b316_6 : baseTest 3 6 [0,0,0,6] = true := by decide +kernel
theorem b316_7 : baseTest 3 6 [0,0,0,7] = true := by decide +kernel

theorem cover316 : LayoutCovered 3 1 6 := by
  apply of_base_tests rfl
  intro base h
  have choices : prefixes 3 1 = [[0,0,0,3],[0,0,0,5],[0,0,0,6],[0,0,0,7]] := by decide +kernel
  rw [choices] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact b316_3
  · exact b316_5
  · exact b316_6
  · exact b316_7

#print axioms cover316
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
