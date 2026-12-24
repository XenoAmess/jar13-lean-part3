module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstLookup

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Parent40

def rows : Rows := [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0]

def indices0 : List Nat := [46448, 46464, 46465, 46480, 46466, 46496, 46497, 46512, 46467, 46498, 46499, 46513, 46481, 46514, 46515, 46528, 46468, 46500, 46501, 46516, 46502, 46544, 46545, 46560, 46503, 46546, 46547, 46561, 46517, 46562, 46563, 46576, 46469, 46504, 46505, 46518, 46506, 46548, 46549, 46564, 46507, 46550, 46551, 46565, 46519, 46566, 46567, 46577, 46482, 46520, 46521, 46529, 46522, 46568, 46569, 46578, 46523, 46570, 46571, 46579, 46530, 46580, 46581, 17, 16]

theorem at0 : (beatInsertionDescriptorsAt 11 rows 0).map (appendDownUp 11 rows) =
    inputRows indices0 := by decide +kernel

def indices1 : List Nat := [66, 88, 89, 100, 90, 120, 121, 136, 91, 122, 123, 137, 101, 138, 139, 146, 162, 184, 185, 196, 186, 216, 217, 232, 187, 218, 219, 233, 197, 234, 235, 53, 48]

theorem at1 : (beatInsertionDescriptorsAt 11 rows 1).map (appendDownUp 11 rows) =
    inputRows indices1 := by decide +kernel

def indices2 : List Nat := [65, 84, 85, 98, 86, 116, 117, 132, 87, 118, 119, 133, 99, 134, 135, 145, 161, 180, 181, 194, 182, 212, 213, 228, 183, 214, 215, 229, 195, 230, 231, 52, 49]

theorem at2 : (beatInsertionDescriptorsAt 11 rows 2).map (appendDownUp 11 rows) =
    inputRows indices2 := by decide +kernel

def indices3 : List Nat := [64, 80, 81, 96, 82, 112, 113, 128, 83, 114, 115, 129, 97, 130, 131, 144, 160, 176, 177, 192, 178, 208, 209, 224, 179, 210, 211, 225, 193, 226, 227, 51, 50]

theorem at3 : (beatInsertionDescriptorsAt 11 rows 3).map (appendDownUp 11 rows) =
    inputRows indices3 := by decide +kernel

def indices4 : List Nat := [46619, 0, 46464, 88, 46600, 84, 46596, 244, 46616]

theorem at4 : (beatInsertionDescriptorsAt 11 rows 4).map (appendDownUp 11 rows) =
    inputRows indices4 := by decide +kernel

def indices5 : List Nat := [46618, 1, 46465, 89, 46601, 85, 46597, 245, 46617]

theorem at5 : (beatInsertionDescriptorsAt 11 rows 5).map (appendDownUp 11 rows) =
    inputRows indices5 := by decide +kernel

def indices6 : List Nat := [46615, 2, 46466, 90, 46602, 80, 46592, 242, 46612]

theorem at6 : (beatInsertionDescriptorsAt 11 rows 6).map (appendDownUp 11 rows) =
    inputRows indices6 := by decide +kernel

def indices7 : List Nat := [46614, 3, 46467, 91, 46603, 81, 46593, 243, 46613]

theorem at7 : (beatInsertionDescriptorsAt 11 rows 7).map (appendDownUp 11 rows) =
    inputRows indices7 := by decide +kernel

def indices8 : List Nat := [46611, 4, 46468, 86, 46598, 82, 46594, 240, 46608]

theorem at8 : (beatInsertionDescriptorsAt 11 rows 8).map (appendDownUp 11 rows) =
    inputRows indices8 := by decide +kernel

def indices9 : List Nat := [46610, 5, 46469, 87, 46599, 83, 46595, 241, 46609]

theorem at9 : (beatInsertionDescriptorsAt 11 rows 9).map (appendDownUp 11 rows) =
    inputRows indices9 := by decide +kernel

def indices10 : List Nat := [1137, 32, 162, 161, 258, 160, 257, 256, 1136]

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

end Parent40

#print axioms Parent40.at0
#print axioms Parent40.at1
#print axioms Parent40.at2
#print axioms Parent40.at3
#print axioms Parent40.at4
#print axioms Parent40.at5
#print axioms Parent40.at6
#print axioms Parent40.at7
#print axioms Parent40.at8
#print axioms Parent40.at9
#print axioms Parent40.at10

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
