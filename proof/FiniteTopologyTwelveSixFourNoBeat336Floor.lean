module

public import FiniteTopologyTwelveDeepSixFourAddressSelection
public import FiniteTopologyTwelveSixFourFloorRenamingRG45S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG45S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG46S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG46S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG47S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG48S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG49S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG49S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG50S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG50S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG51S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG52S01
public import FiniteTopologyTwelveSixFourNoBeat336Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 14000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.FiveTips

def selectedRG45S00 : List Rows := pickAt Floor.RG45S00.keys [43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 94, 95]
theorem selectedRG45S00_denied : Floor.Denied selectedRG45S00 := denied_pick Floor.RG45S00.denied [43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 94, 95]

def selectedRG45S01 : List Rows := pickAt Floor.RG45S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
theorem selectedRG45S01_denied : Floor.Denied selectedRG45S01 := denied_pick Floor.RG45S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]

def selectedRG46S00 : List Rows := pickAt Floor.RG46S00.keys [66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82]
theorem selectedRG46S00_denied : Floor.Denied selectedRG46S00 := denied_pick Floor.RG46S00.denied [66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82]

def selectedRG46S01 : List Rows := pickAt Floor.RG46S01.keys [9, 10, 11, 15, 25, 26, 30, 37, 38]
theorem selectedRG46S01_denied : Floor.Denied selectedRG46S01 := denied_pick Floor.RG46S01.denied [9, 10, 11, 15, 25, 26, 30, 37, 38]

def selectedRG47S00 : List Rows := pickAt Floor.RG47S00.keys [23, 24, 25]
theorem selectedRG47S00_denied : Floor.Denied selectedRG47S00 := denied_pick Floor.RG47S00.denied [23, 24, 25]

def selectedRG48S01 : List Rows := pickAt Floor.RG48S01.keys [7, 8, 9, 16, 17, 18, 23, 24, 25]
theorem selectedRG48S01_denied : Floor.Denied selectedRG48S01 := denied_pick Floor.RG48S01.denied [7, 8, 9, 16, 17, 18, 23, 24, 25]

def selectedRG49S00 : List Rows := pickAt Floor.RG49S00.keys [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 38, 39, 40, 41, 42, 43, 93, 94, 95]
theorem selectedRG49S00_denied : Floor.Denied selectedRG49S00 := denied_pick Floor.RG49S00.denied [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 38, 39, 40, 41, 42, 43, 93, 94, 95]

def selectedRG49S01 : List Rows := pickAt Floor.RG49S01.keys [0, 19, 20, 31, 32, 61, 62]
theorem selectedRG49S01_denied : Floor.Denied selectedRG49S01 := denied_pick Floor.RG49S01.denied [0, 19, 20, 31, 32, 61, 62]

def selectedRG50S00 : List Rows := pickAt Floor.RG50S00.keys [43]
theorem selectedRG50S00_denied : Floor.Denied selectedRG50S00 := denied_pick Floor.RG50S00.denied [43]

def selectedRG50S01 : List Rows := pickAt Floor.RG50S01.keys [18, 19, 20, 21, 22, 23, 24, 25]
theorem selectedRG50S01_denied : Floor.Denied selectedRG50S01 := denied_pick Floor.RG50S01.denied [18, 19, 20, 21, 22, 23, 24, 25]

def selectedRG51S00 : List Rows := pickAt Floor.RG51S00.keys [11, 12, 13, 14, 15]
theorem selectedRG51S00_denied : Floor.Denied selectedRG51S00 := denied_pick Floor.RG51S00.denied [11, 12, 13, 14, 15]

def selectedRG52S01 : List Rows := pickAt Floor.RG52S01.keys [15, 16, 25, 26, 27]
theorem selectedRG52S01_denied : Floor.Denied selectedRG52S01 := denied_pick Floor.RG52S01.denied [15, 16, 25, 26, 27]

def selectedRows : List Rows := (((selectedRG45S00 ++ (selectedRG45S01 ++ selectedRG46S00)) ++ (selectedRG46S01 ++ (selectedRG47S00 ++ selectedRG48S01))) ++ ((selectedRG49S00 ++ (selectedRG49S01 ++ selectedRG50S00)) ++ (selectedRG50S01 ++ (selectedRG51S00 ++ selectedRG52S01))))

theorem selectedRows_denied : Floor.Denied selectedRows :=
  (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append selectedRG45S00_denied (Floor.Denied.append selectedRG45S01_denied selectedRG46S00_denied)) (Floor.Denied.append selectedRG46S01_denied (Floor.Denied.append selectedRG47S00_denied selectedRG48S01_denied))) (Floor.Denied.append (Floor.Denied.append selectedRG49S00_denied (Floor.Denied.append selectedRG49S01_denied selectedRG50S00_denied)) (Floor.Denied.append selectedRG50S01_denied (Floor.Denied.append selectedRG51S00_denied selectedRG52S01_denied))))

theorem targets_denied : Floor.Denied targets := by
  have locations : targets.all selectedRows.contains = true := by decide +kernel
  intro row member order
  exact (selectedRows_denied) (List.contains_iff_mem.mp (List.all_eq_true.mp locations row member)) order

#print axioms targets_denied

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
