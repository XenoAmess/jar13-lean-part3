module

public import FiniteTopologyTwelveSharpFourShape425WideBlock013Data
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper003
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper005
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper006
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper007
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper009
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper010
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper011
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper012
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper013
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper014
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper015
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper031
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper045
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper046
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper047
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper062
public import FiniteTopologyTwelveSharpFourShape425WideBlock013Upper063

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock013

set_option maxRecDepth 35000

theorem checked_block : wideSupportLowerBlock 4 2 5 bank initial = true := by
  apply wideSupportLowerBlock_of_firsts (count := 4)
  intro first found
  simp only [choices_exact, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part_3
  · exact part_5
  · exact part_6
  · exact part_7
  · exact part_9
  · exact part_10
  · exact part_11
  · exact part_12
  · exact part_13
  · exact part_14
  · exact part_15
  · exact part_31
  · exact part_45
  · exact part_46
  · exact part_47
  · exact part_62
  · exact part_63

#print axioms checked_block

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock013
