module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstLookup

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Parent41

def rows : Rows := [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0]

def indices0 : List Nat := [48624, 48640, 48641, 48656, 48642, 48672, 48673, 48688, 48643, 48674, 48675, 48689, 48657, 48690, 48691, 48704, 48644, 48676, 48677, 48692, 48678, 48720, 48721, 48736, 48679, 48722, 48723, 48737, 48693, 48738, 48739, 48752, 48645, 48680, 48681, 48694, 48682, 48724, 48725, 48740, 48683, 48726, 48727, 48741, 48695, 48742, 48743, 48753, 48658, 48696, 48697, 48705, 48698, 48744, 48745, 48754, 48699, 48746, 48747, 48755, 48706, 48756, 48757, 48768, 48784, 48800, 48801, 48816, 48802, 48832, 48833, 48848, 48803, 48834, 48835, 48849, 48817, 48850, 48851, 48864, 48804, 48836, 48837, 48852, 48838, 48880, 48881, 48896, 48839, 48882, 48883, 48897, 48853, 48898, 48899, 48912, 48805, 48840, 48841, 48854, 48842, 48884, 48885, 48900, 48843, 48886, 48887, 48901, 48855, 48902, 48903, 48913, 48818, 48856, 48857, 48865, 48858, 48904, 48905, 48914, 48859, 48906, 48907, 48915, 48866, 48916, 48917, 5841, 5840]

theorem at0 : (beatInsertionDescriptorsAt 11 rows 0).map (appendDownUp 11 rows) =
    inputRows indices0 := by decide +kernel

def indices1 : List Nat := [5858, 5880, 5881, 5892, 5882, 5912, 5913, 5928, 5883, 5914, 5915, 5929, 5893, 5930, 5931, 5938, 5954, 5976, 5977, 5988, 5978, 6008, 6009, 6024, 5979, 6010, 6011, 6025, 5989, 6026, 6027, 5829, 5824]

theorem at1 : (beatInsertionDescriptorsAt 11 rows 1).map (appendDownUp 11 rows) =
    inputRows indices1 := by decide +kernel

def indices2 : List Nat := [5857, 5876, 5877, 5890, 5878, 5908, 5909, 5924, 5879, 5910, 5911, 5925, 5891, 5926, 5927, 5937, 5953, 5972, 5973, 5986, 5974, 6004, 6005, 6020, 5975, 6006, 6007, 6021, 5987, 6022, 6023, 5828, 5825]

theorem at2 : (beatInsertionDescriptorsAt 11 rows 2).map (appendDownUp 11 rows) =
    inputRows indices2 := by decide +kernel

def indices3 : List Nat := [5856, 5872, 5873, 5888, 5874, 5904, 5905, 5920, 5875, 5906, 5907, 5921, 5889, 5922, 5923, 5936, 5952, 5968, 5969, 5984, 5970, 6000, 6001, 6016, 5971, 6002, 6003, 6017, 5985, 6018, 6019, 5827, 5826]

theorem at3 : (beatInsertionDescriptorsAt 11 rows 3).map (appendDownUp 11 rows) =
    inputRows indices3 := by decide +kernel

def indices4 : List Nat := [48971, 5792, 48640, 5880, 48936, 5876, 48932, 6036, 48968]

theorem at4 : (beatInsertionDescriptorsAt 11 rows 4).map (appendDownUp 11 rows) =
    inputRows indices4 := by decide +kernel

def indices5 : List Nat := [48970, 5793, 48641, 5881, 48937, 5877, 48933, 6037, 48969]

theorem at5 : (beatInsertionDescriptorsAt 11 rows 5).map (appendDownUp 11 rows) =
    inputRows indices5 := by decide +kernel

def indices6 : List Nat := [48967, 5794, 48642, 5882, 48938, 5872, 48928, 6034, 48964]

theorem at6 : (beatInsertionDescriptorsAt 11 rows 6).map (appendDownUp 11 rows) =
    inputRows indices6 := by decide +kernel

def indices7 : List Nat := [48966, 5795, 48643, 5883, 48939, 5873, 48929, 6035, 48965]

theorem at7 : (beatInsertionDescriptorsAt 11 rows 7).map (appendDownUp 11 rows) =
    inputRows indices7 := by decide +kernel

def indices8 : List Nat := [48963, 5796, 48644, 5878, 48934, 5874, 48930, 6032, 48960]

theorem at8 : (beatInsertionDescriptorsAt 11 rows 8).map (appendDownUp 11 rows) =
    inputRows indices8 := by decide +kernel

def indices9 : List Nat := [48962, 5797, 48645, 5879, 48935, 5875, 48931, 6033, 48961]

theorem at9 : (beatInsertionDescriptorsAt 11 rows 9).map (appendDownUp 11 rows) =
    inputRows indices9 := by decide +kernel

def indices10 : List Nat := [52961, 5808, 48784, 5954, 48946, 5953, 48945, 6050, 48978, 5952, 48944, 6049, 48977, 6048, 48976, 23072, 52960]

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

end Parent41

#print axioms Parent41.at0
#print axioms Parent41.at1
#print axioms Parent41.at2
#print axioms Parent41.at3
#print axioms Parent41.at4
#print axioms Parent41.at5
#print axioms Parent41.at6
#print axioms Parent41.at7
#print axioms Parent41.at8
#print axioms Parent41.at9
#print axioms Parent41.at10

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
