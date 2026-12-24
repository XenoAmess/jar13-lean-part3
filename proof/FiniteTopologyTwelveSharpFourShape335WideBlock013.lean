module

public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper03
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper05
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper06
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper07
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper15
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper23
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper27
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper31
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper47
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper55
public import FiniteTopologyTwelveSharpFourShape335WideBlock013Upper63

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock013

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem checked_block : wideSupportLowerBlock 3 3 5 bank initial = true := by
  apply wideSupportLowerBlock_of_firsts (count := 4)
  intro first member
  rw [choices_exact] at member
  simp only [options, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [choices_exact]; exact filter_03
  · rw [choices_exact]; exact filter_05
  · rw [choices_exact]; exact filter_06
  · rw [choices_exact]; exact filter_07
  · rw [choices_exact]; exact filter_15
  · rw [choices_exact]; exact filter_23
  · rw [choices_exact]; exact filter_27
  · rw [choices_exact]; exact filter_31
  · rw [choices_exact]; exact filter_47
  · rw [choices_exact]; exact filter_55
  · rw [choices_exact]; exact filter_63

#print axioms checked_block

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock013
