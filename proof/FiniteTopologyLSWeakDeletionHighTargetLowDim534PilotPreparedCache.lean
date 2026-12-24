module

public import FiniteTopologyLSWeakDeletionCanonicalPreparedBankReplay

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim534PilotInitial : Rows := [0, 0, 0, 0, 0, 3, 3, 3]
def lowDim534PilotCompatibility : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
def lowDim534PilotUpperChoices : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 135, 139, 143, 147, 151, 155, 159, 163, 167, 171, 175, 179, 183, 187, 191, 195, 199, 203, 207, 211, 215, 219, 223, 227, 231, 235, 239, 243, 247, 251, 255]

private theorem lowDim534PilotInitial_order : orderCheck 8 (transposeRows lowDim534PilotInitial) = true := by
  decide +kernel

private theorem lowDim534PilotMaskRange : List.range 256 = [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79], [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95], [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111], [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143], [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159], [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175], [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191], [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207], [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223], [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239], [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]].flatten := by
  rfl

private theorem lowDim534CacheBlock00 :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock00 :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] := by
  decide +kernel

private theorem lowDim534CacheBlock01 :
    ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock01 :
    ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
  decide +kernel

private theorem lowDim534CacheBlock02 :
    ([32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock02 :
    ([32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [39, 43, 47] := by
  decide +kernel

private theorem lowDim534CacheBlock03 :
    ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock03 :
    ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [51, 55, 59, 63] := by
  decide +kernel

private theorem lowDim534CacheBlock04 :
    ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock04 :
    ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [71, 75, 79] := by
  decide +kernel

private theorem lowDim534CacheBlock05 :
    ([80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock05 :
    ([80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [83, 87, 91, 95] := by
  decide +kernel

private theorem lowDim534CacheBlock06 :
    ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock06 :
    ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [99, 103, 107, 111] := by
  decide +kernel

private theorem lowDim534CacheBlock07 :
    ([112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock07 :
    ([112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [115, 119, 123, 127] := by
  decide +kernel

private theorem lowDim534CacheBlock08 :
    ([128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock08 :
    ([128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [135, 139, 143] := by
  decide +kernel

private theorem lowDim534CacheBlock09 :
    ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock09 :
    ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [147, 151, 155, 159] := by
  decide +kernel

private theorem lowDim534CacheBlock10 :
    ([160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock10 :
    ([160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [163, 167, 171, 175] := by
  decide +kernel

private theorem lowDim534CacheBlock11 :
    ([176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock11 :
    ([176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [179, 183, 187, 191] := by
  decide +kernel

private theorem lowDim534CacheBlock12 :
    ([192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock12 :
    ([192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [195, 199, 203, 207] := by
  decide +kernel

private theorem lowDim534CacheBlock13 :
    ([208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock13 :
    ([208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [211, 215, 219, 223] := by
  decide +kernel

private theorem lowDim534CacheBlock14 :
    ([224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock14 :
    ([224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [227, 231, 235, 239] := by
  decide +kernel

private theorem lowDim534CacheBlock15 :
    ([240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List Nat).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) =
      [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] := by
  decide +kernel

private theorem lowDim534OptsBlock15 :
    ([240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] : List Nat).filter
      (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) =
      [243, 247, 251, 255] := by
  decide +kernel

theorem lowDim534PilotCompatibility_eq : commonCache lowDim534PilotInitial = lowDim534PilotCompatibility := by
  have width : lowDim534PilotInitial.length = 8 := rfl
  apply Array.toList_inj.mp
  simp only [commonCache, width, replayArrayMap, replayRange, List.toList_toArray,
    lowDim534PilotInitial_order, Bool.true_and]
  change (List.range 256).map (contractsMask 8 (transposeRows lowDim534PilotInitial)) = _
  rw [lowDim534PilotMaskRange]
  simp only [List.flatten_cons, List.flatten_nil, List.map_append, List.map_nil,
    lowDim534CacheBlock00, lowDim534CacheBlock01, lowDim534CacheBlock02, lowDim534CacheBlock03, lowDim534CacheBlock04, lowDim534CacheBlock05, lowDim534CacheBlock06, lowDim534CacheBlock07, lowDim534CacheBlock08, lowDim534CacheBlock09, lowDim534CacheBlock10, lowDim534CacheBlock11, lowDim534CacheBlock12, lowDim534CacheBlock13, lowDim534CacheBlock14, lowDim534CacheBlock15] <;> rfl

theorem lowDim534PilotUpperChoices_eq : upperChoices lowDim534PilotInitial = lowDim534PilotUpperChoices := by
  unfold upperChoices
  change (List.range 256).filter
    (fun s => s != 0 && lowerClosed lowDim534PilotInitial s && nonprincipalLower lowDim534PilotInitial s) = _
  rw [lowDim534PilotMaskRange]
  simp only [List.flatten_cons, List.flatten_nil, List.filter_append, List.filter_nil,
    lowDim534OptsBlock00, lowDim534OptsBlock01, lowDim534OptsBlock02, lowDim534OptsBlock03, lowDim534OptsBlock04, lowDim534OptsBlock05, lowDim534OptsBlock06, lowDim534OptsBlock07, lowDim534OptsBlock08, lowDim534OptsBlock09, lowDim534OptsBlock10, lowDim534OptsBlock11, lowDim534OptsBlock12, lowDim534OptsBlock13, lowDim534OptsBlock14, lowDim534OptsBlock15] <;> rfl

#print axioms lowDim534PilotCompatibility_eq
#print axioms lowDim534PilotUpperChoices_eq

end FiniteTopology.HighTarget
