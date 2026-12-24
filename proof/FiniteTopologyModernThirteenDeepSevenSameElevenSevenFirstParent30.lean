module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstLookup

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Parent30

def rows : Rows := [2032, 1008, 1136, 1920, 0, 0, 0, 0, 0, 0, 0]

def indices0 : List Nat := [47328, 47344, 47345, 47360, 47346, 47361, 47362, 47376, 47347, 47392, 47393, 47408, 47394, 47409, 47410, 47440, 47348, 47395, 47396, 47411, 47397, 47412, 47413, 47441, 47363, 47414, 47415, 47456, 47416, 47457, 47458, 47472, 47349, 47398, 47399, 47417, 47400, 47418, 47419, 47442, 47364, 47420, 47421, 47459, 47422, 47460, 47461, 47473, 47365, 47423, 47424, 47462, 47425, 47463, 47464, 47474, 47377, 47443, 47444, 47475, 47445, 47476, 47477, 47488, 47504, 47520, 47521, 47536, 47522, 47537, 47538, 47552, 47523, 47568, 47569, 47584, 47570, 47585, 47586, 47616, 47524, 47571, 47572, 47587, 47573, 47588, 47589, 47617, 47539, 47590, 47591, 47632, 47592, 47633, 47634, 47648, 47525, 47574, 47575, 47593, 47576, 47594, 47595, 47618, 47540, 47596, 47597, 47635, 47598, 47636, 47637, 47649, 47541, 47599, 47600, 47638, 47601, 47639, 47640, 47650, 47553, 47619, 47620, 47651, 47621, 47652, 47653, 4929, 4928]

theorem at0 : (beatInsertionDescriptorsAt 11 rows 0).map (appendDownUp 11 rows) =
    inputRows indices0 := by decide +kernel

def indices1 : List Nat := [22624, 22640, 22641, 22656, 22642, 22657, 22658, 22672, 22643, 22688, 22689, 22704, 22690, 22705, 22706, 22736, 22644, 22691, 22692, 22707, 22693, 22708, 22709, 22737, 22659, 22710, 22711, 22752, 22712, 22753, 22754, 22768, 22645, 22694, 22695, 22713, 22696, 22714, 22715, 22738, 22660, 22716, 22717, 22755, 22718, 22756, 22757, 22769, 22661, 22719, 22720, 22758, 22721, 22759, 22760, 22770, 22673, 22739, 22740, 22771, 22741, 22772, 22773, 4881, 4880]

theorem at1 : (beatInsertionDescriptorsAt 11 rows 1).map (appendDownUp 11 rows) =
    inputRows indices1 := by decide +kernel

def indices2 : List Nat := [4945, 4963, 4964, 4979, 4965, 4980, 4981, 4993, 5009, 5027, 5028, 5043, 5029, 5044, 5045, 4915, 4912]

theorem at2 : (beatInsertionDescriptorsAt 11 rows 2).map (appendDownUp 11 rows) =
    inputRows indices2 := by decide +kernel

def indices3 : List Nat := [4944, 4960, 4961, 4976, 4962, 4977, 4978, 4992, 5008, 5024, 5025, 5040, 5026, 5041, 5042, 4914, 4913]

theorem at3 : (beatInsertionDescriptorsAt 11 rows 3).map (appendDownUp 11 rows) =
    inputRows indices3 := by decide +kernel

def indices4 : List Nat := [52875, 4864, 47344, 22640, 52848, 4963, 47667, 22787, 52870]

theorem at4 : (beatInsertionDescriptorsAt 11 rows 4).map (appendDownUp 11 rows) =
    inputRows indices4 := by decide +kernel

def indices5 : List Nat := [52874, 4865, 47345, 22641, 52849, 4964, 47668, 22788, 52871]

theorem at5 : (beatInsertionDescriptorsAt 11 rows 5).map (appendDownUp 11 rows) =
    inputRows indices5 := by decide +kernel

def indices6 : List Nat := [52873, 4866, 47346, 22642, 52850, 4965, 47669, 22789, 52872]

theorem at6 : (beatInsertionDescriptorsAt 11 rows 6).map (appendDownUp 11 rows) =
    inputRows indices6 := by decide +kernel

def indices7 : List Nat := [52869, 4867, 47347, 22643, 52851, 4960, 47664, 22784, 52864]

theorem at7 : (beatInsertionDescriptorsAt 11 rows 7).map (appendDownUp 11 rows) =
    inputRows indices7 := by decide +kernel

def indices8 : List Nat := [52868, 4868, 47348, 22644, 52852, 4961, 47665, 22785, 52865]

theorem at8 : (beatInsertionDescriptorsAt 11 rows 8).map (appendDownUp 11 rows) =
    inputRows indices8 := by decide +kernel

def indices9 : List Nat := [52867, 4869, 47349, 22645, 52853, 4962, 47666, 22786, 52866]

theorem at9 : (beatInsertionDescriptorsAt 11 rows 9).map (appendDownUp 11 rows) =
    inputRows indices9 := by decide +kernel

def indices10 : List Nat := [48513, 4896, 47504, 5009, 47681, 5008, 47680, 5360, 48512]

theorem at10 : (beatInsertionDescriptorsAt 11 rows 10).map (appendDownUp 11 rows) =
    inputRows indices10 := by decide +kernel


def indices : Fin 11 → List Nat := (#v[indices0, indices1, indices2, indices3, indices4, indices5, indices6, indices7, indices8, indices9, indices10] : Vector (List Nat) 11).get

theorem complete (w : Fin 11) :
    (beatInsertionDescriptorsAt 11 rows w).map (appendDownUp 11 rows) = inputRows (indices w) := by
  fin_cases w
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10

def audited : VerifiedParent := ⟨rows,indices,complete⟩

end Parent30

#print axioms Parent30.at0
#print axioms Parent30.at1
#print axioms Parent30.at2
#print axioms Parent30.at3
#print axioms Parent30.at4
#print axioms Parent30.at5
#print axioms Parent30.at6
#print axioms Parent30.at7
#print axioms Parent30.at8
#print axioms Parent30.at9
#print axioms Parent30.at10

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
