module

public import FiniteTopologyTwelveDeepSixFourAddressSelection
public import FiniteTopologyTwelveSixFourFloorRenamingRG00S06
public import FiniteTopologyTwelveSixFourFloorRenamingRG01S06
public import FiniteTopologyTwelveSixFourFloorRenamingRG03S05
public import FiniteTopologyTwelveSixFourFloorRenamingRG06S05
public import FiniteTopologyTwelveSixFourFloorRenamingRG07S04
public import FiniteTopologyTwelveSixFourFloorRenamingRG09S03
public import FiniteTopologyTwelveSixFourFloorRenamingRG10S02
public import FiniteTopologyTwelveSixFourFloorRenamingRG14S02
public import FiniteTopologyTwelveSixFourFloorRenamingRG17S02
public import FiniteTopologyTwelveSixFourFloorRenamingRG20S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG22S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG26S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG27S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG28S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG29S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG30S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG31S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG31S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG32S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG33S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG33S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG34S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG34S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG35S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG35S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG36S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG37S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG37S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG38S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG38S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG39S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG39S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG40S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG40S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG41S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG41S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG42S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG42S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG42S02
public import FiniteTopologyTwelveSixFourFloorRenamingRG43S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG43S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG44S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG44S01
public import FiniteTopologyTwelveSixFourFloorRenamingRG44S02
public import FiniteTopologyTwelveSixFourFloorRenamingRG45S00
public import FiniteTopologyTwelveSixFourFloorRenamingRG45S01
public import FiniteTopologyTwelveSixFourFloorRenamingRReuseS01
public import FiniteTopologyTwelveSixFourFloorRenamingRReuseS02
public import FiniteTopologyTwelveSixFourFloorRenamingRReuseS03
public import FiniteTopologyTwelveSixFourFloorRenamingRReuseS04

@[expose] public section

set_option maxRecDepth 30000
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Single416Floor

open FiveTips (pickAt denied_pick)

def selectRG00S06 : List Rows := pickAt Floor.RG00S06.keys [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50]
theorem selectRG00S06_denied : Floor.Denied selectRG00S06 :=
  denied_pick Floor.RG00S06.denied [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50]

def selectRG01S06 : List Rows := pickAt Floor.RG01S06.keys [72, 73]
theorem selectRG01S06_denied : Floor.Denied selectRG01S06 :=
  denied_pick Floor.RG01S06.denied [72, 73]

def selectRG03S05 : List Rows := pickAt Floor.RG03S05.keys [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]
theorem selectRG03S05_denied : Floor.Denied selectRG03S05 :=
  denied_pick Floor.RG03S05.denied [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]

def selectRG06S05 : List Rows := pickAt Floor.RG06S05.keys [6, 7, 8]
theorem selectRG06S05_denied : Floor.Denied selectRG06S05 :=
  denied_pick Floor.RG06S05.denied [6, 7, 8]

def selectRG07S04 : List Rows := pickAt Floor.RG07S04.keys [56, 57, 58, 59, 60, 61]
theorem selectRG07S04_denied : Floor.Denied selectRG07S04 :=
  denied_pick Floor.RG07S04.denied [56, 57, 58, 59, 60, 61]

def selectRG09S03 : List Rows := pickAt Floor.RG09S03.keys [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem selectRG09S03_denied : Floor.Denied selectRG09S03 :=
  denied_pick Floor.RG09S03.denied [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def selectRG10S02 : List Rows := pickAt Floor.RG10S02.keys [58, 59]
theorem selectRG10S02_denied : Floor.Denied selectRG10S02 :=
  denied_pick Floor.RG10S02.denied [58, 59]

def selectRG14S02 : List Rows := pickAt Floor.RG14S02.keys [48, 49, 50, 51]
theorem selectRG14S02_denied : Floor.Denied selectRG14S02 :=
  denied_pick Floor.RG14S02.denied [48, 49, 50, 51]

def selectRG17S02 : List Rows := pickAt Floor.RG17S02.keys [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]
theorem selectRG17S02_denied : Floor.Denied selectRG17S02 :=
  denied_pick Floor.RG17S02.denied [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]

def selectRG20S01 : List Rows := pickAt Floor.RG20S01.keys [34, 35]
theorem selectRG20S01_denied : Floor.Denied selectRG20S01 :=
  denied_pick Floor.RG20S01.denied [34, 35]

def selectRG22S01 : List Rows := pickAt Floor.RG22S01.keys [21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem selectRG22S01_denied : Floor.Denied selectRG22S01 :=
  denied_pick Floor.RG22S01.denied [21, 22, 23, 24, 25, 26, 27, 28, 29]

def selectRG26S00 : List Rows := pickAt Floor.RG26S00.keys [24, 25, 26, 27, 31, 32]
theorem selectRG26S00_denied : Floor.Denied selectRG26S00 :=
  denied_pick Floor.RG26S00.denied [24, 25, 26, 27, 31, 32]

def selectRG27S00 : List Rows := pickAt Floor.RG27S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
theorem selectRG27S00_denied : Floor.Denied selectRG27S00 :=
  denied_pick Floor.RG27S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

def selectRG28S00 : List Rows := pickAt Floor.RG28S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]
theorem selectRG28S00_denied : Floor.Denied selectRG28S00 :=
  denied_pick Floor.RG28S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]

def selectRG29S00 : List Rows := pickAt Floor.RG29S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 29, 30, 31, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]
theorem selectRG29S00_denied : Floor.Denied selectRG29S00 :=
  denied_pick Floor.RG29S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 29, 30, 31, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]

def selectRG30S00 : List Rows := pickAt Floor.RG30S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]
theorem selectRG30S00_denied : Floor.Denied selectRG30S00 :=
  denied_pick Floor.RG30S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

def selectRG31S00 : List Rows := pickAt Floor.RG31S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 68, 69, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90]
theorem selectRG31S00_denied : Floor.Denied selectRG31S00 :=
  denied_pick Floor.RG31S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 68, 69, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90]

def selectRG31S01 : List Rows := pickAt Floor.RG31S01.keys [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
theorem selectRG31S01_denied : Floor.Denied selectRG31S01 :=
  denied_pick Floor.RG31S01.denied [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]

def selectRG32S00 : List Rows := pickAt Floor.RG32S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67]
theorem selectRG32S00_denied : Floor.Denied selectRG32S00 :=
  denied_pick Floor.RG32S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67]

def selectRG33S00 : List Rows := pickAt Floor.RG33S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG33S00_denied : Floor.Denied selectRG33S00 :=
  denied_pick Floor.RG33S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG33S01 : List Rows := pickAt Floor.RG33S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
theorem selectRG33S01_denied : Floor.Denied selectRG33S01 :=
  denied_pick Floor.RG33S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]

def selectRG34S00 : List Rows := pickAt Floor.RG34S00.keys [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 52, 53, 54, 55, 56]
theorem selectRG34S00_denied : Floor.Denied selectRG34S00 :=
  denied_pick Floor.RG34S00.denied [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 52, 53, 54, 55, 56]

def selectRG34S01 : List Rows := pickAt Floor.RG34S01.keys [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
theorem selectRG34S01_denied : Floor.Denied selectRG34S01 :=
  denied_pick Floor.RG34S01.denied [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

def selectRG35S00 : List Rows := pickAt Floor.RG35S00.keys [11, 12, 14, 15, 16, 17, 18, 19, 23, 25, 26, 32, 33, 34, 35, 36, 37, 38, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG35S00_denied : Floor.Denied selectRG35S00 :=
  denied_pick Floor.RG35S00.denied [11, 12, 14, 15, 16, 17, 18, 19, 23, 25, 26, 32, 33, 34, 35, 36, 37, 38, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG35S01 : List Rows := pickAt Floor.RG35S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem selectRG35S01_denied : Floor.Denied selectRG35S01 :=
  denied_pick Floor.RG35S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def selectRG36S00 : List Rows := pickAt Floor.RG36S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 69, 70, 72, 73]
theorem selectRG36S00_denied : Floor.Denied selectRG36S00 :=
  denied_pick Floor.RG36S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 69, 70, 72, 73]

def selectRG37S00 : List Rows := pickAt Floor.RG37S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG37S00_denied : Floor.Denied selectRG37S00 :=
  denied_pick Floor.RG37S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG37S01 : List Rows := pickAt Floor.RG37S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
theorem selectRG37S01_denied : Floor.Denied selectRG37S01 :=
  denied_pick Floor.RG37S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def selectRG38S00 : List Rows := pickAt Floor.RG38S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG38S00_denied : Floor.Denied selectRG38S00 :=
  denied_pick Floor.RG38S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG38S01 : List Rows := pickAt Floor.RG38S01.keys [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]
theorem selectRG38S01_denied : Floor.Denied selectRG38S01 :=
  denied_pick Floor.RG38S01.denied [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]

def selectRG39S00 : List Rows := pickAt Floor.RG39S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG39S00_denied : Floor.Denied selectRG39S00 :=
  denied_pick Floor.RG39S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG39S01 : List Rows := pickAt Floor.RG39S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]
theorem selectRG39S01_denied : Floor.Denied selectRG39S01 :=
  denied_pick Floor.RG39S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]

def selectRG40S00 : List Rows := pickAt Floor.RG40S00.keys [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 39, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 74]
theorem selectRG40S00_denied : Floor.Denied selectRG40S00 :=
  denied_pick Floor.RG40S00.denied [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 39, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 73, 74]

def selectRG40S01 : List Rows := pickAt Floor.RG40S01.keys [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
theorem selectRG40S01_denied : Floor.Denied selectRG40S01 :=
  denied_pick Floor.RG40S01.denied [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]

def selectRG41S00 : List Rows := pickAt Floor.RG41S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG41S00_denied : Floor.Denied selectRG41S00 :=
  denied_pick Floor.RG41S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG41S01 : List Rows := pickAt Floor.RG41S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]
theorem selectRG41S01_denied : Floor.Denied selectRG41S01 :=
  denied_pick Floor.RG41S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]

def selectRG42S00 : List Rows := pickAt Floor.RG42S00.keys [0, 1, 2, 3, 9, 10, 11, 20, 21, 22, 23, 24, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95]
theorem selectRG42S00_denied : Floor.Denied selectRG42S00 :=
  denied_pick Floor.RG42S00.denied [0, 1, 2, 3, 9, 10, 11, 20, 21, 22, 23, 24, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95]

def selectRG42S01 : List Rows := pickAt Floor.RG42S01.keys [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 95]
theorem selectRG42S01_denied : Floor.Denied selectRG42S01 :=
  denied_pick Floor.RG42S01.denied [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 95]

def selectRG42S02 : List Rows := pickAt Floor.RG42S02.keys [0, 1, 2, 3, 4, 5, 6, 7, 8]
theorem selectRG42S02_denied : Floor.Denied selectRG42S02 :=
  denied_pick Floor.RG42S02.denied [0, 1, 2, 3, 4, 5, 6, 7, 8]

def selectRG43S00 : List Rows := pickAt Floor.RG43S00.keys [0, 1, 4, 5, 8, 9, 12, 13, 15, 16, 26, 27, 35, 36, 41, 42, 47, 48, 50, 51, 55, 56, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 89, 90, 92, 93, 94, 95]
theorem selectRG43S00_denied : Floor.Denied selectRG43S00 :=
  denied_pick Floor.RG43S00.denied [0, 1, 4, 5, 8, 9, 12, 13, 15, 16, 26, 27, 35, 36, 41, 42, 47, 48, 50, 51, 55, 56, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 89, 90, 92, 93, 94, 95]

def selectRG43S01 : List Rows := pickAt Floor.RG43S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]
theorem selectRG43S01_denied : Floor.Denied selectRG43S01 :=
  denied_pick Floor.RG43S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]

def selectRG44S00 : List Rows := pickAt Floor.RG44S00.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG44S00_denied : Floor.Denied selectRG44S00 :=
  denied_pick Floor.RG44S00.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG44S01 : List Rows := pickAt Floor.RG44S01.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRG44S01_denied : Floor.Denied selectRG44S01 :=
  denied_pick Floor.RG44S01.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRG44S02 : List Rows := pickAt Floor.RG44S02.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 56, 57, 58, 59, 60, 61, 62, 63, 64]
theorem selectRG44S02_denied : Floor.Denied selectRG44S02 :=
  denied_pick Floor.RG44S02.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 56, 57, 58, 59, 60, 61, 62, 63, 64]

def selectRG45S00 : List Rows := pickAt Floor.RG45S00.keys [38, 39, 40, 52, 53, 54, 57, 58, 59, 91, 92, 93]
theorem selectRG45S00_denied : Floor.Denied selectRG45S00 :=
  denied_pick Floor.RG45S00.denied [38, 39, 40, 52, 53, 54, 57, 58, 59, 91, 92, 93]

def selectRG45S01 : List Rows := pickAt Floor.RG45S01.keys [39, 40, 41, 42, 43, 44]
theorem selectRG45S01_denied : Floor.Denied selectRG45S01 :=
  denied_pick Floor.RG45S01.denied [39, 40, 41, 42, 43, 44]

def selectRReuseS01 : List Rows := pickAt Floor.RReuseS01.keys [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRReuseS01_denied : Floor.Denied selectRReuseS01 :=
  denied_pick Floor.RReuseS01.denied [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRReuseS02 : List Rows := pickAt Floor.RReuseS02.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRReuseS02_denied : Floor.Denied selectRReuseS02 :=
  denied_pick Floor.RReuseS02.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRReuseS03 : List Rows := pickAt Floor.RReuseS03.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
theorem selectRReuseS03_denied : Floor.Denied selectRReuseS03 :=
  denied_pick Floor.RReuseS03.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

def selectRReuseS04 : List Rows := pickAt Floor.RReuseS04.keys [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88]
theorem selectRReuseS04_denied : Floor.Denied selectRReuseS04 :=
  denied_pick Floor.RReuseS04.denied [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88]

def selectedKeys : List Rows :=
  (((((selectRG00S06 ++ (selectRG01S06 ++ selectRG03S05)) ++ (selectRG06S05 ++ (selectRG07S04 ++ selectRG09S03))) ++ ((selectRG10S02 ++ (selectRG14S02 ++ selectRG17S02)) ++ (selectRG20S01 ++ (selectRG22S01 ++ selectRG26S00)))) ++ (((selectRG27S00 ++ (selectRG28S00 ++ selectRG29S00)) ++ (selectRG30S00 ++ (selectRG31S00 ++ selectRG31S01))) ++ ((selectRG32S00 ++ (selectRG33S00 ++ selectRG33S01)) ++ ((selectRG34S00 ++ selectRG34S01) ++ (selectRG35S00 ++ selectRG35S01))))) ++ ((((selectRG36S00 ++ (selectRG37S00 ++ selectRG37S01)) ++ (selectRG38S00 ++ (selectRG38S01 ++ selectRG39S00))) ++ ((selectRG39S01 ++ (selectRG40S00 ++ selectRG40S01)) ++ (selectRG41S00 ++ (selectRG41S01 ++ selectRG42S00)))) ++ (((selectRG42S01 ++ (selectRG42S02 ++ selectRG43S00)) ++ (selectRG43S01 ++ (selectRG44S00 ++ selectRG44S01))) ++ ((selectRG44S02 ++ (selectRG45S00 ++ selectRG45S01)) ++ ((selectRReuseS01 ++ selectRReuseS02) ++ (selectRReuseS03 ++ selectRReuseS04))))))

theorem selected_denied : Floor.Denied selectedKeys :=
  (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append selectRG00S06_denied (Floor.Denied.append selectRG01S06_denied selectRG03S05_denied)) (Floor.Denied.append selectRG06S05_denied (Floor.Denied.append selectRG07S04_denied selectRG09S03_denied))) (Floor.Denied.append (Floor.Denied.append selectRG10S02_denied (Floor.Denied.append selectRG14S02_denied selectRG17S02_denied)) (Floor.Denied.append selectRG20S01_denied (Floor.Denied.append selectRG22S01_denied selectRG26S00_denied)))) (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append selectRG27S00_denied (Floor.Denied.append selectRG28S00_denied selectRG29S00_denied)) (Floor.Denied.append selectRG30S00_denied (Floor.Denied.append selectRG31S00_denied selectRG31S01_denied))) (Floor.Denied.append (Floor.Denied.append selectRG32S00_denied (Floor.Denied.append selectRG33S00_denied selectRG33S01_denied)) (Floor.Denied.append (Floor.Denied.append selectRG34S00_denied selectRG34S01_denied) (Floor.Denied.append selectRG35S00_denied selectRG35S01_denied))))) (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append selectRG36S00_denied (Floor.Denied.append selectRG37S00_denied selectRG37S01_denied)) (Floor.Denied.append selectRG38S00_denied (Floor.Denied.append selectRG38S01_denied selectRG39S00_denied))) (Floor.Denied.append (Floor.Denied.append selectRG39S01_denied (Floor.Denied.append selectRG40S00_denied selectRG40S01_denied)) (Floor.Denied.append selectRG41S00_denied (Floor.Denied.append selectRG41S01_denied selectRG42S00_denied)))) (Floor.Denied.append (Floor.Denied.append (Floor.Denied.append selectRG42S01_denied (Floor.Denied.append selectRG42S02_denied selectRG43S00_denied)) (Floor.Denied.append selectRG43S01_denied (Floor.Denied.append selectRG44S00_denied selectRG44S01_denied))) (Floor.Denied.append (Floor.Denied.append selectRG44S02_denied (Floor.Denied.append selectRG45S00_denied selectRG45S01_denied)) (Floor.Denied.append (Floor.Denied.append selectRReuseS01_denied selectRReuseS02_denied) (Floor.Denied.append selectRReuseS03_denied selectRReuseS04_denied))))))

#print axioms selected_denied

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Single416Floor
