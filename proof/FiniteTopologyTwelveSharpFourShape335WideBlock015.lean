module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper27
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper31
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper39
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper43
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper47
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper51
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper55
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper59
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper63

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem checked_block : wideSupportLowerBlock 3 3 5 bank initial = true := by
  apply wideSupportLowerBlock_of_firsts (count := 4)
  intro first member
  rw [choices_exact] at member
  simp only [options, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [choices_exact]; exact filter_03
  · rw [choices_exact]; exact filter_05
  · rw [choices_exact]; exact filter_06
  · rw [choices_exact]; exact filter_07
  · rw [choices_exact]; exact filter_15
  · rw [choices_exact]; exact filter_23
  · rw [choices_exact]; exact filter_27
  · rw [choices_exact]; exact filter_31
  · rw [choices_exact]; exact filter_39
  · rw [choices_exact]; exact filter_43
  · rw [choices_exact]; exact filter_47
  · rw [choices_exact]; exact filter_51
  · rw [choices_exact]; exact filter_55
  · rw [choices_exact]; exact filter_59
  · rw [choices_exact]; exact filter_63

#print axioms checked_block

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
