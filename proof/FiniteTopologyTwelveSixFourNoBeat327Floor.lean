module

public import FiniteTopologyTwelveDeepSixFourAddressSelection
public import FiniteTopologyTwelveSixFourFloorRenamingRG27S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG28S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG31S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG34S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG34S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG40S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG42S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG43S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG45S00
public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 14000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.FiveTips

def selectedRG27S00 : List Rows := pickAt Floor.RG27S00.keys [39, 40, 47, 49, 50, 53, 55, 56]
theorem selectedRG27S00_denied : Floor.Denied selectedRG27S00 := denied_pick Floor.RG27S00.denied [39, 40, 47, 49, 50, 53, 55, 56]

def selectedRG28S00 : List Rows := pickAt Floor.RG28S00.keys [64, 65, 66, 67]
theorem selectedRG28S00_denied : Floor.Denied selectedRG28S00 := denied_pick Floor.RG28S00.denied [64, 65, 66, 67]

def selectedRG31S00 : List Rows := pickAt Floor.RG31S00.keys [74]
theorem selectedRG31S00_denied : Floor.Denied selectedRG31S00 := denied_pick Floor.RG31S00.denied [74]

def selectedRG34S00 : List Rows := pickAt Floor.RG34S00.keys [60, 64, 76, 82, 87, 88, 91]
theorem selectedRG34S00_denied : Floor.Denied selectedRG34S00 := denied_pick Floor.RG34S00.denied [60, 64, 76, 82, 87, 88, 91]

def selectedRG34S01 : List Rows := pickAt Floor.RG34S01.keys [0]
theorem selectedRG34S01_denied : Floor.Denied selectedRG34S01 := denied_pick Floor.RG34S01.denied [0]

def selectedRG40S00 : List Rows := pickAt Floor.RG40S00.keys [66, 68, 78, 82, 86, 87, 89, 93]
theorem selectedRG40S00_denied : Floor.Denied selectedRG40S00 := denied_pick Floor.RG40S00.denied [66, 68, 78, 82, 86, 87, 89, 93]

def selectedRG42S01 : List Rows := pickAt Floor.RG42S01.keys [3, 82, 85]
theorem selectedRG42S01_denied : Floor.Denied selectedRG42S01 := denied_pick Floor.RG42S01.denied [3, 82, 85]

def selectedRG43S00 : List Rows := pickAt Floor.RG43S00.keys [40, 46, 61, 88, 91]
theorem selectedRG43S00_denied : Floor.Denied selectedRG43S00 := denied_pick Floor.RG43S00.denied [40, 46, 61, 88, 91]

def selectedRG45S00 : List Rows := pickAt Floor.RG45S00.keys [10]
theorem selectedRG45S00_denied : Floor.Denied selectedRG45S00 := denied_pick Floor.RG45S00.denied [10]

def selectedRows : List Rows := (((selectedRG27S00 ++ selectedRG28S00) ++ (selectedRG31S00 ++ selectedRG34S00)) ++ ((selectedRG34S01 ++ selectedRG40S00) ++ (selectedRG42S01 ++ (selectedRG43S00 ++ selectedRG45S00))))

theorem selectedRows_denied : Floor.Denied selectedRows :=
  (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append selectedRG27S00_denied selectedRG28S00_denied) (Floor.Denied.append selectedRG31S00_denied selectedRG34S00_denied)) (Floor.Denied.append (Floor.Denied.append selectedRG34S01_denied selectedRG40S00_denied) (Floor.Denied.append selectedRG42S01_denied (Floor.Denied.append selectedRG43S00_denied selectedRG45S00_denied))))

theorem targets_denied : Floor.Denied targets := by
  have locations : targets.all selectedRows.contains = true := by decide +kernel
  intro row member order
  exact (selectedRows_denied) (List.contains_iff_mem.mp (List.all_eq_true.mp locations row member)) order

#print axioms targets_denied

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
