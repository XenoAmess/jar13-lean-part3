module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstLookup

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Parent32

def rows : Rows := [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0]

def indices0 : List Nat := [46896, 46912, 46913, 46928, 46914, 46929, 46930, 46944, 46960, 46976, 46977, 46992, 46978, 46993, 46994, 47008, 46961, 46979, 46980, 46995, 46981, 46996, 46997, 47009, 47024, 47040, 47041, 47056, 47042, 47057, 47058, 47072, 46962, 46982, 46983, 46998, 46984, 46999, 47000, 47010, 47088, 47104, 47105, 47120, 47106, 47121, 47122, 47136, 47089, 47107, 47108, 47123, 47109, 47124, 47125, 47137, 47152, 47168, 47169, 47184, 47170, 47185, 47186, 47200, 46963, 46985, 46986, 47001, 46987, 47002, 47003, 47011, 47090, 47110, 47111, 47126, 47112, 47127, 47128, 47138, 47091, 47113, 47114, 47129, 47115, 47130, 47131, 47139, 47153, 47171, 47172, 47187, 47173, 47188, 47189, 47201, 47025, 47043, 47044, 47059, 47045, 47060, 47061, 47073, 47154, 47174, 47175, 47190, 47176, 47191, 47192, 47202, 47155, 47177, 47178, 47193, 47179, 47194, 47195, 47203, 47216, 47232, 47233, 47248, 47234, 47249, 47250, 4577, 4576]

theorem at0 : (beatInsertionDescriptorsAt 11 rows 0).map (appendDownUp 11 rows) =
    inputRows indices0 := by decide +kernel

def indices1 : List Nat := [4673, 4691, 4692, 4707, 4693, 4708, 4709, 4721, 4738, 4758, 4759, 4774, 4760, 4775, 4776, 4786, 4739, 4761, 4762, 4777, 4763, 4778, 4779, 4787, 4801, 4819, 4820, 4835, 4821, 4836, 4837, 4547, 4544]

theorem at1 : (beatInsertionDescriptorsAt 11 rows 1).map (appendDownUp 11 rows) =
    inputRows indices1 := by decide +kernel

def indices2 : List Nat := [4672, 4688, 4689, 4704, 4690, 4705, 4706, 4720, 4736, 4752, 4753, 4768, 4754, 4769, 4770, 4784, 4737, 4755, 4756, 4771, 4757, 4772, 4773, 4785, 4800, 4816, 4817, 4832, 4818, 4833, 4834, 4546, 4545]

theorem at2 : (beatInsertionDescriptorsAt 11 rows 2).map (appendDownUp 11 rows) =
    inputRows indices2 := by decide +kernel

def indices3 : List Nat := [4592, 4608, 4609, 4624, 4610, 4640, 4641, 4656, 4611, 4642, 4643, 4657, 4625, 4658, 4659, 4561, 4560]

theorem at3 : (beatInsertionDescriptorsAt 11 rows 3).map (appendDownUp 11 rows) =
    inputRows indices3 := by decide +kernel

def indices4 : List Nat := [52837, 4512, 46912, 4691, 47283, 4688, 47280, 22608, 52832]

theorem at4 : (beatInsertionDescriptorsAt 11 rows 4).map (appendDownUp 11 rows) =
    inputRows indices4 := by decide +kernel

def indices5 : List Nat := [52836, 4513, 46913, 4692, 47284, 4689, 47281, 22609, 52833]

theorem at5 : (beatInsertionDescriptorsAt 11 rows 5).map (appendDownUp 11 rows) =
    inputRows indices5 := by decide +kernel

def indices6 : List Nat := [52835, 4514, 46914, 4693, 47285, 4690, 47282, 22610, 52834]

theorem at6 : (beatInsertionDescriptorsAt 11 rows 6).map (appendDownUp 11 rows) =
    inputRows indices6 := by decide +kernel

def indices7 : List Nat := [47319, 4528, 46960, 4738, 47298, 4608, 47264, 4850, 47316]

theorem at7 : (beatInsertionDescriptorsAt 11 rows 7).map (appendDownUp 11 rows) =
    inputRows indices7 := by decide +kernel

def indices8 : List Nat := [47318, 4529, 46961, 4739, 47299, 4609, 47265, 4851, 47317]

theorem at8 : (beatInsertionDescriptorsAt 11 rows 8).map (appendDownUp 11 rows) =
    inputRows indices8 := by decide +kernel

def indices9 : List Nat := [47315, 4530, 46962, 4736, 47296, 4610, 47266, 4848, 47312]

theorem at9 : (beatInsertionDescriptorsAt 11 rows 9).map (appendDownUp 11 rows) =
    inputRows indices9 := by decide +kernel

def indices10 : List Nat := [47314, 4531, 46963, 4737, 47297, 4611, 47267, 4849, 47313]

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

end Parent32

#print axioms Parent32.at0
#print axioms Parent32.at1
#print axioms Parent32.at2
#print axioms Parent32.at3
#print axioms Parent32.at4
#print axioms Parent32.at5
#print axioms Parent32.at6
#print axioms Parent32.at7
#print axioms Parent32.at8
#print axioms Parent32.at9
#print axioms Parent32.at10

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
