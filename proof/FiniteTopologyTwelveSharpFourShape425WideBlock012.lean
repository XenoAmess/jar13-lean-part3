module

public import FiniteTopologyTwelveSharpFourShape425WideBlock012Data
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper003
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper005
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper006
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper007
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper009
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper010
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper011
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper012
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper013
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper014
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper015
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper029
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper030
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper031
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper047
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper062
public import FiniteTopologyTwelveSharpFourShape425WideBlock012Upper063

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock012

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
  · exact part_29
  · exact part_30
  · exact part_31
  · exact part_47
  · exact part_62
  · exact part_63

#print axioms checked_block

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock012
