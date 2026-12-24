module

public import FiniteTopologyR865ElevenRoofFourMixedModel00265MaskWindow007
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008506 : MaskForcesClause (m := 20) fixedMasks 780 270336 := by
  exact ColourTree.checkMasks_sound (.leaf 21) 780 270336 (by decide +kernel)
theorem forces_008508 : MaskForcesClause (m := 20) fixedMasks 4872 270340 := by
  exact ColourTree.checkMasks_sound (.pivot 19 (.leaf 25) (.pivot 10 (.pivot 11 (.pivot 4 (.leaf 16) (.pivot 14 (.pivot 5 (.leaf 20) (.pivot 7 (.pivot 17 (.leaf 212) (.pivot 1 (.leaf 8) (.leaf 57))) (.pivot 6 (.pivot 15 (.leaf 15) (.pivot 1 (.pivot 16 (.leaf 191) (.pivot 0 (.leaf 9) (.leaf 77))) (.leaf 156))) (.pivot 15 (.leaf 15) (.pivot 0 (.pivot 1 (.pivot 16 (.pivot 17 (.leaf 27) (.leaf 67)) (.leaf 19)) (.leaf 156)) (.leaf 183)))))) (.pivot 7 (.pivot 0 (.pivot 1 (.leaf 8) (.pivot 17 (.pivot 5 (.leaf 20) (.pivot 6 (.leaf 9) (.pivot 15 (.leaf 211) (.leaf 13)))) (.leaf 57))) (.pivot 6 (.pivot 17 (.pivot 16 (.leaf 103) (.leaf 77)) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 147))) (.pivot 1 (.pivot 6 (.pivot 5 (.leaf 20) (.pivot 17 (.pivot 0 (.leaf 9) (.pivot 16 (.leaf 22) (.leaf 77))) (.leaf 92))) (.pivot 17 (.pivot 5 (.leaf 20) (.pivot 0 (.pivot 16 (.leaf 27) (.leaf 17)) (.leaf 147))) (.leaf 92))) (.leaf 152))))) (.pivot 15 (.pivot 5 (.pivot 14 (.leaf 181) (.pivot 0 (.pivot 1 (.pivot 16 (.leaf 66) (.pivot 6 (.leaf 9) (.pivot 4 (.leaf 16) (.leaf 17)))) (.pivot 16 (.leaf 66) (.pivot 4 (.leaf 16) (.pivot 6 (.leaf 9) (.leaf 17))))) (.pivot 1 (.pivot 17 (.leaf 96) (.pivot 4 (.leaf 16) (.pivot 6 (.pivot 7 (.leaf 8) (.leaf 92)) (.leaf 147)))) (.pivot 4 (.leaf 16) (.pivot 6 (.pivot 16 (.leaf 19) (.leaf 77)) (.leaf 147)))))) (.pivot 6 (.pivot 7 (.pivot 0 (.leaf 9) (.pivot 16 (.pivot 17 (.leaf 103) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 77))) (.pivot 17 (.pivot 1 (.pivot 16 (.leaf 22) (.pivot 0 (.leaf 9) (.leaf 77))) (.leaf 161)) (.leaf 149))) (.pivot 7 (.pivot 16 (.pivot 0 (.pivot 17 (.leaf 106) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 148)) (.leaf 143)) (.pivot 16 (.pivot 17 (.pivot 0 (.pivot 1 (.leaf 27) (.leaf 161)) (.leaf 148)) (.leaf 149)) (.leaf 143))))) (.leaf 69))) (.pivot 14 (.pivot 4 (.pivot 11 (.pivot 17 (.pivot 7 (.leaf 92) (.pivot 1 (.leaf 87) (.pivot 5 (.leaf 20) (.pivot 15 (.leaf 107) (.leaf 156))))) (.pivot 0 (.pivot 16 (.leaf 125) (.pivot 6 (.leaf 9) (.pivot 5 (.leaf 20) (.pivot 7 (.pivot 1 (.leaf 8) (.leaf 57)) (.leaf 103))))) (.pivot 1 (.pivot 5 (.leaf 20) (.pivot 7 (.leaf 8) (.pivot 6 (.pivot 15 (.leaf 107) (.leaf 67)) (.leaf 132)))) (.leaf 57)))) (.pivot 15 (.pivot 5 (.leaf 13) (.pivot 6 (.pivot 17 (.pivot 1 (.leaf 87) (.pivot 7 (.leaf 92) (.leaf 161))) (.pivot 7 (.pivot 0 (.leaf 9) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 149))) (.pivot 16 (.pivot 0 (.leaf 125) (.leaf 148)) (.leaf 143)))) (.leaf 69))) (.pivot 7 (.pivot 6 (.pivot 0 (.leaf 9) (.pivot 11 (.pivot 17 (.pivot 16 (.leaf 103) (.leaf 77)) (.pivot 1 (.leaf 8) (.leaf 57))) (.pivot 15 (.pivot 16 (.pivot 5 (.leaf 19) (.leaf 10)) (.leaf 77)) (.leaf 69)))) (.pivot 16 (.pivot 0 (.pivot 17 (.leaf 106) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 182)) (.leaf 175))) (.pivot 17 (.pivot 6 (.pivot 1 (.pivot 0 (.leaf 9) (.pivot 16 (.leaf 22) (.leaf 77))) (.leaf 160)) (.pivot 16 (.pivot 0 (.pivot 1 (.leaf 27) (.leaf 160)) (.leaf 182)) (.leaf 175))) (.leaf 154)))) (.leaf 108)))) 4872 270340 (by decide +kernel)
theorem forces_008769 : MaskForcesClause (m := 20) fixedMasks 776 274436 := by
  exact ColourTree.checkMasks_sound (.pivot 10 (.pivot 11 (.pivot 1 (.pivot 17 (.pivot 0 (.pivot 16 (.leaf 27) (.pivot 4 (.pivot 14 (.leaf 87) (.pivot 15 (.leaf 99) (.pivot 6 (.leaf 9) (.pivot 5 (.leaf 10) (.leaf 19))))) (.pivot 5 (.pivot 6 (.leaf 9) (.pivot 14 (.leaf 98) (.leaf 17))) (.pivot 6 (.leaf 9) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 19)) (.leaf 17)))))) (.pivot 4 (.pivot 14 (.leaf 87) (.pivot 15 (.leaf 99) (.pivot 16 (.pivot 6 (.leaf 22) (.pivot 5 (.leaf 10) (.leaf 183))) (.leaf 77)))) (.pivot 5 (.pivot 14 (.leaf 98) (.pivot 6 (.pivot 16 (.leaf 22) (.leaf 77)) (.leaf 147))) (.pivot 6 (.pivot 16 (.leaf 22) (.leaf 77)) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 183)) (.leaf 147)))))) (.pivot 0 (.pivot 7 (.leaf 8) (.pivot 16 (.pivot 4 (.pivot 15 (.leaf 124) (.pivot 5 (.leaf 10) (.leaf 67))) (.pivot 5 (.pivot 14 (.leaf 59) (.leaf 92)) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 67)) (.leaf 92)))) (.pivot 6 (.leaf 9) (.leaf 103)))) (.pivot 7 (.leaf 8) (.pivot 6 (.pivot 16 (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 15 (.leaf 129) (.leaf 67))) (.pivot 14 (.pivot 5 (.leaf 45) (.pivot 15 (.leaf 15) (.leaf 67))) (.leaf 92))) (.leaf 77)) (.leaf 132))))) (.pivot 0 (.pivot 16 (.pivot 17 (.pivot 7 (.leaf 106) (.pivot 4 (.pivot 15 (.leaf 124) (.pivot 5 (.leaf 10) (.leaf 156))) (.pivot 5 (.pivot 14 (.leaf 59) (.leaf 152)) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 156)) (.leaf 152))))) (.leaf 57)) (.pivot 17 (.pivot 7 (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 14 (.leaf 92) (.pivot 6 (.leaf 9) (.pivot 15 (.leaf 100) (.leaf 19))))) (.pivot 5 (.pivot 14 (.leaf 46) (.pivot 6 (.leaf 9) (.leaf 17))) (.pivot 6 (.leaf 9) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 19)) (.leaf 17))))) (.pivot 6 (.leaf 9) (.leaf 180))) (.leaf 57))) (.pivot 17 (.pivot 7 (.pivot 4 (.pivot 14 (.leaf 92) (.pivot 15 (.leaf 100) (.pivot 5 (.leaf 10) (.pivot 6 (.pivot 16 (.leaf 103) (.leaf 77)) (.leaf 183))))) (.pivot 14 (.pivot 5 (.leaf 46) (.pivot 15 (.leaf 15) (.pivot 6 (.pivot 16 (.leaf 103) (.leaf 77)) (.leaf 183)))) (.pivot 6 (.pivot 16 (.leaf 103) (.leaf 77)) (.leaf 147)))) (.pivot 6 (.pivot 16 (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 15 (.leaf 129) (.leaf 156))) (.pivot 14 (.pivot 5 (.leaf 45) (.pivot 15 (.leaf 15) (.leaf 156))) (.leaf 152))) (.leaf 77)) (.leaf 1))) (.leaf 57)))) (.pivot 15 (.pivot 5 (.pivot 17 (.pivot 1 (.leaf 96) (.pivot 7 (.leaf 67) (.pivot 0 (.pivot 16 (.leaf 66) (.pivot 6 (.leaf 9) (.leaf 180))) (.pivot 6 (.pivot 16 (.leaf 19) (.leaf 77)) (.leaf 1))))) (.pivot 0 (.pivot 16 (.leaf 66) (.pivot 1 (.pivot 6 (.leaf 9) (.pivot 7 (.leaf 8) (.leaf 103))) (.leaf 57))) (.pivot 1 (.pivot 7 (.leaf 8) (.pivot 6 (.pivot 16 (.leaf 19) (.leaf 77)) (.leaf 132))) (.leaf 57)))) (.pivot 7 (.pivot 6 (.pivot 1 (.leaf 8) (.pivot 17 (.pivot 16 (.leaf 103) (.pivot 0 (.leaf 9) (.leaf 77))) (.leaf 57))) (.pivot 16 (.pivot 0 (.pivot 17 (.leaf 106) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 23)) (.leaf 141))) (.pivot 17 (.pivot 1 (.pivot 6 (.pivot 0 (.leaf 9) (.pivot 16 (.leaf 22) (.leaf 77))) (.pivot 16 (.pivot 0 (.leaf 27) (.leaf 23)) (.leaf 141))) (.leaf 115)) (.leaf 137)))) (.leaf 35))) (.pivot 14 (.pivot 4 (.pivot 17 (.pivot 1 (.leaf 87) (.pivot 7 (.leaf 92) (.pivot 5 (.pivot 15 (.leaf 13) (.pivot 11 (.pivot 0 (.pivot 16 (.leaf 125) (.pivot 6 (.leaf 9) (.leaf 180))) (.pivot 6 (.pivot 16 (.leaf 17) (.leaf 77)) (.leaf 1))) (.leaf 35))) (.pivot 11 (.pivot 0 (.pivot 16 (.leaf 125) (.pivot 6 (.leaf 9) (.leaf 180))) (.pivot 6 (.pivot 16 (.leaf 17) (.leaf 77)) (.leaf 1))) (.leaf 115))))) (.pivot 0 (.pivot 16 (.leaf 125) (.pivot 11 (.pivot 1 (.pivot 6 (.leaf 9) (.pivot 7 (.leaf 8) (.leaf 103))) (.leaf 57)) (.pivot 5 (.pivot 15 (.leaf 13) (.leaf 35)) (.pivot 7 (.pivot 6 (.leaf 9) (.leaf 141)) (.leaf 137))))) (.pivot 11 (.pivot 1 (.pivot 7 (.leaf 8) (.pivot 6 (.pivot 16 (.leaf 17) (.leaf 77)) (.leaf 132))) (.leaf 57)) (.pivot 5 (.pivot 15 (.leaf 13) (.leaf 35)) (.pivot 7 (.pivot 6 (.pivot 15 (.pivot 1 (.leaf 8) (.leaf 57)) (.leaf 35)) (.leaf 23)) (.leaf 137)))))) (.pivot 7 (.pivot 6 (.pivot 15 (.pivot 17 (.pivot 16 (.leaf 103) (.pivot 0 (.leaf 9) (.leaf 77))) (.pivot 1 (.leaf 8) (.leaf 57))) (.pivot 11 (.pivot 1 (.leaf 8) (.pivot 17 (.pivot 0 (.leaf 9) (.pivot 16 (.leaf 103) (.leaf 77))) (.leaf 57))) (.leaf 35))) (.pivot 16 (.pivot 0 (.pivot 15 (.pivot 17 (.leaf 106) (.pivot 1 (.leaf 8) (.leaf 57))) (.pivot 11 (.pivot 17 (.leaf 106) (.pivot 1 (.leaf 8) (.leaf 57))) (.leaf 35))) (.leaf 85)) (.leaf 168))) (.pivot 17 (.pivot 1 (.pivot 6 (.pivot 15 (.pivot 5 (.leaf 96) (.pivot 0 (.leaf 9) (.pivot 16 (.leaf 22) (.leaf 77)))) (.pivot 11 (.pivot 0 (.leaf 9) (.pivot 16 (.leaf 22) (.leaf 77))) (.leaf 35))) (.pivot 16 (.pivot 0 (.leaf 27) (.leaf 85)) (.leaf 168))) (.leaf 88)) (.leaf 146)))) (.leaf 83))) 776 274436 (by decide +kernel)
theorem forces_008507 : MaskForcesClause (m := 20) fixedMasks 776 270340 := by
  exact mask_tree_join 12 forces_008508 forces_008769
theorem forces_008505 : MaskForcesClause (m := 20) fixedMasks 776 270336 := by
  exact mask_tree_join 2 forces_008506 forces_008507

#print axioms forces_008506
#print axioms forces_008508
#print axioms forces_008769
#print axioms forces_008507
#print axioms forces_008505

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_009184 : MaskForcesClause (m := 20) fixedMasks 520 270592 := by
  exact ColourTree.checkMasks_sound (.pivot 5 (.pivot 4 (.pivot 17 (.pivot 14 (.pivot 1 (.leaf 87) (.pivot 7 (.leaf 92) (.pivot 16 (.pivot 15 (.leaf 13) (.pivot 11 (.pivot 0 (.leaf 125) (.pivot 6 (.leaf 17) (.leaf 1))) (.leaf 74))) (.pivot 0 (.pivot 6 (.leaf 9) (.leaf 109)) (.leaf 133))))) (.pivot 15 (.pivot 16 (.pivot 0 (.leaf 66) (.pivot 10 (.pivot 1 (.leaf 96) (.pivot 7 (.leaf 67) (.pivot 6 (.leaf 19) (.leaf 1)))) (.leaf 108))) (.pivot 10 (.pivot 1 (.leaf 96) (.pivot 7 (.leaf 67) (.pivot 0 (.pivot 6 (.leaf 9) (.leaf 109)) (.leaf 133)))) (.leaf 108))) (.pivot 11 (.pivot 10 (.leaf 10) (.leaf 108)) (.leaf 74)))) (.pivot 16 (.pivot 14 (.pivot 0 (.leaf 125) (.pivot 15 (.leaf 13) (.pivot 11 (.pivot 6 (.leaf 17) (.pivot 1 (.pivot 7 (.leaf 8) (.leaf 42)) (.leaf 119))) (.leaf 74)))) (.pivot 10 (.pivot 11 (.leaf 10) (.pivot 15 (.pivot 0 (.leaf 66) (.pivot 7 (.pivot 1 (.leaf 8) (.pivot 6 (.leaf 19) (.leaf 119))) (.leaf 42))) (.leaf 74))) (.leaf 108))) (.pivot 7 (.pivot 1 (.leaf 8) (.pivot 6 (.pivot 0 (.leaf 9) (.leaf 27)) (.leaf 109))) (.leaf 42)))) (.pivot 10 (.pivot 17 (.pivot 16 (.pivot 15 (.pivot 0 (.leaf 66) (.pivot 1 (.leaf 96) (.pivot 7 (.leaf 67) (.pivot 6 (.leaf 19) (.leaf 1))))) (.pivot 11 (.pivot 14 (.pivot 0 (.leaf 59) (.pivot 1 (.leaf 98) (.pivot 7 (.leaf 46) (.pivot 6 (.leaf 45) (.leaf 1))))) (.leaf 81)) (.leaf 74))) (.pivot 1 (.pivot 15 (.leaf 96) (.pivot 11 (.pivot 14 (.leaf 98) (.leaf 81)) (.leaf 74))) (.pivot 7 (.pivot 15 (.leaf 67) (.pivot 11 (.pivot 6 (.pivot 0 (.leaf 9) (.pivot 14 (.leaf 46) (.leaf 81))) (.leaf 109)) (.leaf 74))) (.pivot 0 (.pivot 6 (.leaf 9) (.leaf 109)) (.leaf 133))))) (.pivot 7 (.pivot 0 (.pivot 16 (.pivot 15 (.leaf 66) (.pivot 11 (.pivot 14 (.leaf 59) (.leaf 81)) (.leaf 74))) (.pivot 6 (.leaf 9) (.leaf 109))) (.pivot 1 (.leaf 8) (.pivot 6 (.pivot 2 (.pivot 11 (.pivot 14 (.pivot 16 (.leaf 45) (.leaf 27)) (.leaf 81)) (.pivot 15 (.pivot 16 (.leaf 19) (.leaf 27)) (.leaf 74))) (.leaf 57)) (.leaf 119)))) (.leaf 42))) (.leaf 128))) (.pivot 11 (.pivot 4 (.pivot 17 (.pivot 16 (.pivot 14 (.pivot 0 (.leaf 125) (.pivot 1 (.leaf 87) (.pivot 7 (.leaf 92) (.pivot 6 (.leaf 17) (.leaf 1))))) (.pivot 10 (.pivot 15 (.pivot 0 (.leaf 124) (.pivot 1 (.leaf 99) (.pivot 7 (.leaf 100) (.pivot 6 (.leaf 129) (.leaf 1))))) (.leaf 38)) (.leaf 108))) (.pivot 14 (.pivot 1 (.leaf 87) (.pivot 7 (.leaf 92) (.pivot 0 (.pivot 6 (.leaf 9) (.leaf 109)) (.leaf 133)))) (.pivot 10 (.pivot 15 (.pivot 1 (.leaf 99) (.pivot 7 (.leaf 100) (.pivot 0 (.pivot 6 (.leaf 9) (.leaf 109)) (.leaf 133)))) (.leaf 38)) (.leaf 108)))) (.pivot 7 (.pivot 1 (.leaf 8) (.pivot 0 (.pivot 16 (.pivot 14 (.leaf 125) (.pivot 10 (.pivot 15 (.leaf 124) (.leaf 38)) (.leaf 108))) (.pivot 6 (.leaf 9) (.leaf 109))) (.pivot 6 (.pivot 2 (.pivot 14 (.pivot 16 (.leaf 17) (.leaf 27)) (.pivot 10 (.pivot 15 (.pivot 16 (.leaf 129) (.leaf 27)) (.leaf 38)) (.leaf 108))) (.leaf 57)) (.leaf 119)))) (.leaf 42))) (.pivot 10 (.pivot 15 (.pivot 14 (.leaf 15) (.leaf 81)) (.leaf 38)) (.leaf 128))) (.leaf 49))) 520 270592 (by decide +kernel)
theorem forces_008504 : MaskForcesClause (m := 20) fixedMasks 520 270336 := by
  exact mask_tree_join 8 forces_008505 forces_009184
theorem forces_009448 : MaskForcesClause (m := 20) fixedMasks 768 270344 := by
  exact ColourTree.checkMasks_sound (.pivot 19 (.pivot 12 (.leaf 25) (.pivot 2 (.pivot 17 (.pivot 1 (.leaf 58) (.pivot 7 (.leaf 53) (.pivot 4 (.pivot 5 (.pivot 14 (.leaf 201) (.pivot 10 (.pivot 15 (.leaf 202) (.pivot 11 (.leaf 10) (.leaf 35))) (.leaf 83))) (.pivot 6 (.pivot 14 (.leaf 201) (.pivot 10 (.pivot 15 (.pivot 0 (.leaf 18) (.pivot 11 (.pivot 16 (.leaf 129) (.leaf 130)) (.leaf 41))) (.leaf 157)) (.leaf 83))) (.pivot 11 (.pivot 14 (.leaf 201) (.pivot 10 (.pivot 0 (.pivot 15 (.pivot 16 (.leaf 176) (.leaf 178)) (.leaf 157)) (.leaf 1)) (.leaf 83))) (.leaf 41)))) (.pivot 10 (.pivot 15 (.pivot 5 (.leaf 202) (.pivot 11 (.pivot 14 (.leaf 15) (.leaf 158)) (.leaf 41))) (.pivot 11 (.pivot 0 (.pivot 5 (.pivot 6 (.leaf 18) (.pivot 14 (.pivot 16 (.leaf 40) (.leaf 178)) (.leaf 158))) (.leaf 157)) (.pivot 6 (.pivot 5 (.pivot 14 (.pivot 16 (.leaf 45) (.leaf 130)) (.leaf 158)) (.leaf 157)) (.leaf 1))) (.leaf 35))) (.leaf 159))))) (.pivot 1 (.pivot 7 (.leaf 24) (.pivot 5 (.pivot 4 (.pivot 14 (.leaf 201) (.pivot 10 (.pivot 15 (.leaf 202) (.pivot 11 (.leaf 10) (.leaf 35))) (.leaf 83))) (.pivot 10 (.pivot 15 (.leaf 202) (.pivot 11 (.pivot 6 (.pivot 0 (.leaf 18) (.pivot 14 (.pivot 16 (.leaf 45) (.leaf 130)) (.leaf 92))) (.pivot 0 (.pivot 14 (.pivot 16 (.leaf 40) (.leaf 103)) (.leaf 92)) (.leaf 135))) (.leaf 35))) (.leaf 146))) (.pivot 11 (.pivot 4 (.pivot 14 (.leaf 201) (.pivot 10 (.pivot 6 (.pivot 0 (.leaf 18) (.pivot 15 (.pivot 16 (.leaf 129) (.leaf 130)) (.leaf 67))) (.pivot 0 (.pivot 15 (.pivot 16 (.leaf 176) (.leaf 103)) (.leaf 67)) (.leaf 135))) (.leaf 83))) (.pivot 10 (.pivot 6 (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 67)) (.leaf 92)) (.pivot 14 (.pivot 15 (.leaf 15) (.leaf 67)) (.leaf 92))) (.leaf 146))) (.leaf 137)))) (.leaf 63))) (.leaf 0))) (.pivot 0 (.pivot 1 (.pivot 2 (.pivot 10 (.pivot 11 (.pivot 16 (.pivot 14 (.pivot 4 (.leaf 90) (.pivot 5 (.leaf 40) (.pivot 17 (.leaf 27) (.pivot 6 (.leaf 18) (.pivot 15 (.leaf 15) (.pivot 7 (.leaf 24) (.leaf 67))))))) (.pivot 7 (.leaf 24) (.pivot 15 (.pivot 4 (.leaf 176) (.pivot 17 (.leaf 27) (.leaf 92))) (.pivot 17 (.leaf 27) (.pivot 4 (.pivot 5 (.leaf 10) (.leaf 67)) (.leaf 92)))))) (.pivot 6 (.leaf 18) (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 7 (.leaf 24) (.pivot 15 (.pivot 17 (.leaf 134) (.leaf 103)) (.leaf 19)))) (.pivot 14 (.pivot 5 (.pivot 17 (.leaf 170) (.pivot 7 (.leaf 24) (.leaf 103))) (.pivot 15 (.leaf 15) (.leaf 19))) (.leaf 17))))) (.pivot 15 (.pivot 5 (.pivot 16 (.leaf 26) (.pivot 17 (.leaf 138) (.pivot 6 (.leaf 18) (.pivot 7 (.leaf 24) (.leaf 103))))) (.pivot 7 (.leaf 24) (.pivot 17 (.pivot 6 (.leaf 18) (.pivot 16 (.leaf 27) (.leaf 143))) (.leaf 149)))) (.leaf 69))) (.pivot 14 (.pivot 4 (.pivot 16 (.leaf 90) (.pivot 6 (.leaf 18) (.pivot 11 (.pivot 7 (.leaf 24) (.pivot 17 (.leaf 169) (.leaf 103))) (.pivot 5 (.pivot 15 (.leaf 13) (.leaf 69)) (.leaf 143))))) (.pivot 7 (.leaf 24) (.pivot 17 (.pivot 6 (.leaf 18) (.pivot 16 (.leaf 27) (.leaf 175))) (.leaf 154)))) (.leaf 108))) (.leaf 4)) (.pivot 17 (.pivot 7 (.pivot 2 (.pivot 16 (.leaf 177) (.pivot 11 (.pivot 10 (.pivot 12 (.pivot 14 (.leaf 212) (.pivot 4 (.leaf 16) (.pivot 5 (.leaf 20) (.pivot 6 (.leaf 18) (.leaf 17))))) (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 15 (.leaf 100) (.pivot 6 (.leaf 18) (.leaf 19)))) (.pivot 6 (.leaf 18) (.pivot 14 (.pivot 5 (.leaf 46) (.pivot 15 (.leaf 15) (.leaf 19))) (.leaf 17))))) (.pivot 14 (.pivot 4 (.leaf 92) (.pivot 6 (.leaf 18) (.leaf 175))) (.leaf 108))) (.pivot 15 (.pivot 6 (.leaf 18) (.pivot 5 (.leaf 67) (.leaf 143))) (.leaf 69)))) (.leaf 4)) (.pivot 4 (.pivot 11 (.pivot 2 (.pivot 10 (.pivot 5 (.leaf 10) (.pivot 15 (.pivot 16 (.leaf 176) (.pivot 6 (.leaf 18) (.leaf 178))) (.leaf 157))) (.pivot 14 (.pivot 16 (.leaf 90) (.pivot 6 (.leaf 18) (.leaf 178))) (.leaf 108))) (.leaf 4)) (.pivot 15 (.pivot 2 (.pivot 5 (.pivot 14 (.leaf 13) (.pivot 10 (.pivot 6 (.leaf 18) (.pivot 16 (.leaf 26) (.leaf 178))) (.leaf 108))) (.leaf 41)) (.leaf 4)) (.leaf 69))) (.pivot 10 (.pivot 14 (.pivot 11 (.pivot 2 (.pivot 5 (.pivot 16 (.leaf 40) (.pivot 6 (.leaf 18) (.leaf 178))) (.pivot 15 (.leaf 15) (.leaf 157))) (.leaf 4)) (.pivot 15 (.pivot 2 (.pivot 5 (.pivot 16 (.leaf 26) (.pivot 6 (.leaf 18) (.leaf 178))) (.leaf 41)) (.leaf 4)) (.leaf 69))) (.leaf 158)) (.leaf 164)))) (.leaf 60))) (.pivot 16 (.pivot 6 (.pivot 17 (.pivot 14 (.pivot 15 (.pivot 4 (.leaf 17) (.pivot 7 (.leaf 103) (.pivot 10 (.pivot 5 (.leaf 19) (.pivot 2 (.pivot 1 (.leaf 136) (.pivot 11 (.leaf 15) (.leaf 41))) (.leaf 4))) (.pivot 1 (.pivot 2 (.leaf 136) (.leaf 4)) (.leaf 164))))) (.pivot 11 (.pivot 2 (.pivot 1 (.leaf 136) (.pivot 7 (.leaf 103) (.pivot 4 (.leaf 17) (.pivot 10 (.pivot 5 (.leaf 45) (.leaf 157)) (.leaf 164))))) (.leaf 4)) (.leaf 69))) (.pivot 10 (.pivot 15 (.pivot 7 (.leaf 103) (.pivot 2 (.pivot 1 (.leaf 136) (.pivot 4 (.pivot 5 (.leaf 19) (.pivot 11 (.leaf 129) (.leaf 41))) (.leaf 158))) (.leaf 4))) (.pivot 11 (.pivot 2 (.pivot 1 (.leaf 136) (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 7 (.leaf 103) (.leaf 157))) (.pivot 7 (.leaf 103) (.leaf 158)))) (.leaf 4)) (.leaf 69))) (.leaf 108))) (.pivot 1 (.pivot 10 (.pivot 11 (.pivot 14 (.pivot 12 (.leaf 191) (.pivot 2 (.pivot 5 (.leaf 45) (.pivot 15 (.leaf 15) (.pivot 7 (.leaf 24) (.leaf 67)))) (.leaf 0))) (.pivot 4 (.pivot 2 (.pivot 5 (.leaf 10) (.pivot 7 (.leaf 24) (.pivot 15 (.leaf 129) (.leaf 67)))) (.leaf 4)) (.pivot 2 (.pivot 7 (.leaf 24) (.leaf 92)) (.leaf 4)))) (.pivot 15 (.pivot 5 (.leaf 19) (.pivot 7 (.pivot 2 (.leaf 24) (.leaf 4)) (.leaf 149))) (.leaf 69))) (.pivot 14 (.pivot 4 (.leaf 17) (.pivot 7 (.pivot 2 (.leaf 24) (.leaf 4)) (.leaf 154))) (.leaf 108))) (.leaf 60))) (.pivot 11 (.pivot 10 (.pivot 2 (.pivot 1 (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 7 (.leaf 24) (.pivot 15 (.pivot 17 (.leaf 134) (.leaf 135)) (.leaf 173)))) (.pivot 14 (.pivot 5 (.pivot 17 (.leaf 170) (.pivot 7 (.leaf 24) (.leaf 135))) (.pivot 15 (.leaf 15) (.leaf 173))) (.leaf 172))) (.pivot 17 (.pivot 7 (.pivot 14 (.pivot 15 (.leaf 15) (.pivot 5 (.leaf 46) (.leaf 173))) (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 15 (.leaf 100) (.leaf 173))) (.leaf 172))) (.leaf 1)) (.leaf 60))) (.leaf 4)) (.pivot 4 (.pivot 14 (.pivot 17 (.pivot 2 (.pivot 7 (.leaf 92) (.pivot 1 (.leaf 169) (.leaf 1))) (.leaf 4)) (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 24) (.leaf 135)) (.leaf 4)) (.leaf 60))) (.leaf 108)) (.leaf 174))) (.pivot 5 (.pivot 15 (.pivot 4 (.pivot 17 (.pivot 14 (.leaf 13) (.pivot 10 (.pivot 2 (.pivot 1 (.leaf 138) (.pivot 7 (.leaf 67) (.leaf 1))) (.leaf 4)) (.leaf 108))) (.pivot 1 (.pivot 2 (.pivot 14 (.leaf 13) (.pivot 10 (.pivot 7 (.leaf 24) (.leaf 135)) (.leaf 108))) (.leaf 4)) (.leaf 60))) (.pivot 10 (.pivot 17 (.pivot 2 (.pivot 1 (.leaf 138) (.pivot 7 (.leaf 67) (.leaf 1))) (.leaf 4)) (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 24) (.leaf 135)) (.leaf 4)) (.leaf 60))) (.leaf 174))) (.leaf 69)) (.leaf 43)))) (.leaf 104)))) 768 270344 (by decide +kernel)
theorem forces_010045 : MaskForcesClause (m := 20) fixedMasks 512 270600 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 0 (.pivot 5 (.pivot 4 (.pivot 17 (.pivot 14 (.leaf 92) (.pivot 15 (.leaf 67) (.pivot 11 (.pivot 10 (.leaf 10) (.leaf 108)) (.leaf 74)))) (.pivot 1 (.pivot 15 (.pivot 14 (.leaf 13) (.pivot 10 (.pivot 16 (.leaf 73) (.pivot 12 (.pivot 19 (.leaf 202) (.pivot 2 (.leaf 88) (.leaf 4))) (.pivot 6 (.leaf 1) (.leaf 109)))) (.leaf 108))) (.pivot 11 (.pivot 10 (.leaf 10) (.pivot 14 (.pivot 6 (.leaf 1) (.pivot 16 (.leaf 114) (.leaf 109))) (.leaf 108))) (.leaf 74))) (.leaf 63))) (.pivot 10 (.pivot 17 (.pivot 15 (.leaf 67) (.pivot 11 (.pivot 14 (.leaf 46) (.leaf 81)) (.leaf 74))) (.pivot 1 (.pivot 15 (.pivot 16 (.leaf 73) (.pivot 6 (.leaf 1) (.leaf 109))) (.pivot 11 (.pivot 6 (.leaf 1) (.pivot 14 (.pivot 16 (.leaf 47) (.leaf 109)) (.leaf 81))) (.leaf 74))) (.leaf 63))) (.leaf 128))) (.pivot 11 (.pivot 10 (.pivot 15 (.pivot 17 (.pivot 4 (.leaf 100) (.pivot 14 (.leaf 15) (.leaf 81))) (.pivot 1 (.pivot 4 (.pivot 16 (.leaf 122) (.pivot 6 (.leaf 1) (.leaf 109))) (.pivot 14 (.leaf 15) (.leaf 81))) (.leaf 63))) (.leaf 38)) (.pivot 14 (.pivot 4 (.pivot 17 (.leaf 92) (.pivot 1 (.pivot 16 (.leaf 114) (.pivot 6 (.leaf 1) (.leaf 109))) (.leaf 63))) (.leaf 128)) (.leaf 108))) (.leaf 49))) (.pivot 6 (.pivot 16 (.pivot 15 (.pivot 5 (.leaf 19) (.pivot 4 (.pivot 14 (.leaf 17) (.pivot 10 (.pivot 11 (.leaf 129) (.leaf 49)) (.leaf 108))) (.pivot 10 (.pivot 11 (.pivot 17 (.leaf 103) (.pivot 14 (.leaf 15) (.leaf 81))) (.leaf 49)) (.leaf 128)))) (.pivot 11 (.pivot 14 (.pivot 17 (.leaf 103) (.pivot 4 (.leaf 17) (.pivot 1 (.pivot 10 (.pivot 5 (.leaf 45) (.leaf 38)) (.leaf 128)) (.leaf 63)))) (.pivot 10 (.pivot 17 (.leaf 103) (.pivot 1 (.pivot 4 (.pivot 5 (.leaf 10) (.leaf 38)) (.leaf 81)) (.leaf 63))) (.leaf 108))) (.leaf 74))) (.leaf 130)) (.leaf 30))) (.pivot 1 (.pivot 0 (.pivot 17 (.pivot 10 (.pivot 11 (.pivot 4 (.pivot 5 (.leaf 10) (.pivot 15 (.pivot 6 (.leaf 126) (.pivot 12 (.pivot 19 (.leaf 68) (.pivot 16 (.leaf 27) (.leaf 109))) (.pivot 16 (.leaf 27) (.leaf 109)))) (.leaf 38))) (.pivot 14 (.pivot 15 (.leaf 15) (.pivot 5 (.pivot 6 (.leaf 167) (.pivot 16 (.leaf 27) (.leaf 109))) (.leaf 38))) (.leaf 81))) (.pivot 5 (.pivot 15 (.pivot 6 (.leaf 121) (.pivot 16 (.leaf 27) (.leaf 109))) (.leaf 74)) (.leaf 49))) (.pivot 4 (.pivot 14 (.pivot 5 (.pivot 15 (.leaf 13) (.pivot 19 (.leaf 201) (.pivot 11 (.pivot 6 (.leaf 127) (.pivot 16 (.leaf 27) (.leaf 109))) (.leaf 69)))) (.pivot 11 (.pivot 16 (.leaf 27) (.pivot 6 (.leaf 127) (.leaf 109))) (.leaf 49))) (.leaf 108)) (.leaf 128))) (.leaf 42)) (.pivot 6 (.pivot 16 (.pivot 4 (.pivot 5 (.pivot 15 (.leaf 19) (.pivot 11 (.pivot 14 (.leaf 17) (.pivot 10 (.leaf 10) (.leaf 108))) (.leaf 74))) (.pivot 11 (.pivot 14 (.leaf 17) (.pivot 10 (.pivot 15 (.leaf 129) (.leaf 38)) (.leaf 108))) (.leaf 49))) (.pivot 10 (.pivot 5 (.pivot 15 (.leaf 19) (.pivot 11 (.pivot 14 (.leaf 45) (.leaf 81)) (.leaf 74))) (.pivot 11 (.pivot 15 (.pivot 14 (.leaf 15) (.leaf 81)) (.leaf 38)) (.leaf 49))) (.leaf 128))) (.leaf 130)) (.leaf 30))) (.leaf 3))) 512 270600 (by decide +kernel)
theorem forces_009447 : MaskForcesClause (m := 20) fixedMasks 512 270344 := by
  exact mask_tree_join 8 forces_009448 forces_010045

#print axioms forces_009184
#print axioms forces_008504
#print axioms forces_009448
#print axioms forces_010045
#print axioms forces_009447

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008503 : MaskForcesClause (m := 20) fixedMasks 512 270336 := by
  exact mask_tree_join 3 forces_008504 forces_009447
theorem forces_010306 : MaskForcesClause (m := 20) fixedMasks 0 270848 := by
  exact ColourTree.checkMasks_sound (.pivot 8 (.pivot 5 (.pivot 4 (.pivot 17 (.pivot 16 (.pivot 14 (.pivot 15 (.leaf 13) (.pivot 12 (.pivot 7 (.leaf 92) (.pivot 6 (.leaf 17) (.pivot 11 (.leaf 20) (.leaf 74)))) (.pivot 11 (.pivot 2 (.pivot 0 (.leaf 90) (.pivot 1 (.leaf 169) (.pivot 7 (.leaf 92) (.pivot 6 (.leaf 17) (.leaf 1))))) (.pivot 7 (.leaf 92) (.pivot 1 (.pivot 6 (.leaf 17) (.pivot 0 (.leaf 27) (.leaf 75))) (.leaf 56)))) (.leaf 35)))) (.pivot 10 (.pivot 15 (.pivot 7 (.leaf 67) (.pivot 2 (.pivot 0 (.leaf 26) (.pivot 1 (.leaf 138) (.pivot 6 (.leaf 19) (.leaf 1)))) (.pivot 12 (.leaf 16) (.pivot 1 (.pivot 6 (.leaf 19) (.pivot 0 (.leaf 27) (.leaf 75))) (.leaf 56))))) (.pivot 12 (.leaf 16) (.pivot 11 (.leaf 10) (.leaf 35)))) (.leaf 108))) (.pivot 14 (.pivot 15 (.leaf 13) (.pivot 11 (.pivot 2 (.pivot 1 (.leaf 169) (.pivot 7 (.leaf 92) (.pivot 0 (.pivot 6 (.leaf 18) (.leaf 102)) (.leaf 105)))) (.pivot 7 (.leaf 92) (.pivot 6 (.pivot 0 (.pivot 1 (.leaf 127) (.pivot 12 (.leaf 20) (.leaf 56))) (.leaf 77)) (.leaf 102)))) (.leaf 74))) (.pivot 10 (.pivot 12 (.leaf 16) (.pivot 2 (.pivot 15 (.pivot 1 (.leaf 138) (.pivot 7 (.leaf 67) (.pivot 0 (.pivot 6 (.leaf 18) (.leaf 102)) (.leaf 105)))) (.pivot 11 (.leaf 10) (.leaf 35))) (.pivot 3 (.pivot 11 (.leaf 10) (.pivot 15 (.pivot 6 (.pivot 1 (.pivot 0 (.leaf 121) (.leaf 77)) (.pivot 7 (.leaf 67) (.leaf 56))) (.leaf 102)) (.leaf 35))) (.leaf 0)))) (.leaf 108)))) (.pivot 7 (.pivot 1 (.pivot 16 (.pivot 12 (.pivot 10 (.leaf 16) (.pivot 14 (.pivot 0 (.leaf 114) (.pivot 15 (.leaf 13) (.pivot 11 (.leaf 20) (.leaf 74)))) (.leaf 108))) (.pivot 15 (.pivot 0 (.leaf 73) (.pivot 14 (.leaf 13) (.pivot 10 (.pivot 2 (.leaf 24) (.pivot 6 (.leaf 19) (.leaf 75))) (.leaf 83)))) (.pivot 11 (.pivot 14 (.pivot 0 (.leaf 114) (.pivot 2 (.leaf 24) (.pivot 6 (.leaf 17) (.leaf 75)))) (.pivot 10 (.leaf 10) (.leaf 83))) (.leaf 35)))) (.pivot 2 (.leaf 24) (.pivot 0 (.pivot 6 (.leaf 1) (.leaf 102)) (.leaf 77)))) (.pivot 3 (.pivot 16 (.pivot 14 (.pivot 15 (.leaf 13) (.pivot 11 (.pivot 2 (.pivot 0 (.leaf 90) (.pivot 6 (.leaf 17) (.leaf 179))) (.leaf 57)) (.leaf 74))) (.pivot 10 (.pivot 11 (.leaf 10) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 26) (.pivot 6 (.leaf 19) (.leaf 179))) (.leaf 57)) (.leaf 74))) (.leaf 108))) (.pivot 6 (.pivot 2 (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 10 (.leaf 10) (.pivot 14 (.pivot 0 (.leaf 18) (.leaf 27)) (.leaf 83)))) (.pivot 15 (.pivot 14 (.leaf 13) (.pivot 10 (.pivot 0 (.leaf 18) (.leaf 27)) (.leaf 108))) (.leaf 74))) (.leaf 57)) (.leaf 102))) (.leaf 63))) (.leaf 52))) (.pivot 10 (.pivot 14 (.pivot 17 (.pivot 16 (.pivot 12 (.pivot 7 (.leaf 212) (.pivot 6 (.leaf 191) (.pivot 1 (.pivot 2 (.leaf 32) (.pivot 11 (.leaf 20) (.pivot 15 (.leaf 181) (.leaf 74)))) (.pivot 0 (.pivot 15 (.leaf 181) (.pivot 11 (.leaf 20) (.leaf 74))) (.leaf 1))))) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 26) (.pivot 1 (.leaf 138) (.pivot 7 (.leaf 67) (.pivot 6 (.leaf 19) (.leaf 1))))) (.pivot 7 (.leaf 67) (.pivot 1 (.pivot 6 (.leaf 19) (.pivot 0 (.leaf 27) (.leaf 75))) (.leaf 56)))) (.pivot 11 (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 1 (.leaf 170) (.pivot 7 (.leaf 46) (.pivot 6 (.leaf 45) (.leaf 1))))) (.pivot 7 (.leaf 46) (.pivot 1 (.pivot 0 (.leaf 27) (.pivot 3 (.pivot 6 (.leaf 45) (.leaf 75)) (.leaf 0))) (.leaf 56)))) (.leaf 35)))) (.pivot 12 (.pivot 7 (.leaf 212) (.pivot 1 (.pivot 2 (.leaf 32) (.pivot 0 (.pivot 6 (.pivot 11 (.leaf 20) (.pivot 15 (.leaf 121) (.leaf 74))) (.leaf 102)) (.leaf 77))) (.pivot 6 (.pivot 0 (.pivot 11 (.leaf 20) (.pivot 15 (.leaf 181) (.leaf 74))) (.leaf 105)) (.leaf 102)))) (.pivot 2 (.pivot 15 (.pivot 1 (.leaf 138) (.pivot 7 (.leaf 67) (.pivot 0 (.pivot 6 (.leaf 18) (.leaf 102)) (.leaf 105)))) (.pivot 11 (.pivot 1 (.leaf 170) (.pivot 6 (.pivot 0 (.leaf 18) (.pivot 3 (.pivot 7 (.leaf 46) (.leaf 105)) (.leaf 130))) (.leaf 102))) (.leaf 35))) (.pivot 3 (.pivot 11 (.pivot 7 (.leaf 46) (.pivot 1 (.pivot 6 (.pivot 0 (.leaf 167) (.leaf 77)) (.leaf 102)) (.leaf 56))) (.pivot 15 (.pivot 6 (.pivot 1 (.pivot 0 (.leaf 121) (.leaf 77)) (.pivot 7 (.leaf 67) (.leaf 56))) (.leaf 102)) (.leaf 35))) (.leaf 0))))) (.pivot 16 (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 2 (.pivot 0 (.leaf 40) (.pivot 6 (.leaf 45) (.pivot 7 (.pivot 1 (.leaf 24) (.leaf 179)) (.leaf 52)))) (.pivot 1 (.pivot 7 (.pivot 0 (.leaf 47) (.pivot 6 (.leaf 45) (.leaf 75))) (.leaf 52)) (.leaf 57)))) (.pivot 15 (.pivot 2 (.pivot 0 (.leaf 26) (.pivot 6 (.leaf 19) (.pivot 7 (.pivot 1 (.leaf 24) (.leaf 179)) (.leaf 52)))) (.pivot 7 (.pivot 1 (.pivot 12 (.leaf 181) (.pivot 0 (.leaf 73) (.pivot 6 (.leaf 19) (.leaf 75)))) (.leaf 57)) (.leaf 52))) (.leaf 74))) (.pivot 7 (.pivot 1 (.pivot 2 (.leaf 24) (.pivot 0 (.pivot 6 (.leaf 1) (.leaf 102)) (.leaf 77))) (.pivot 3 (.pivot 6 (.pivot 2 (.pivot 15 (.pivot 0 (.leaf 18) (.leaf 27)) (.pivot 11 (.pivot 0 (.leaf 18) (.leaf 27)) (.leaf 74))) (.leaf 57)) (.leaf 102)) (.leaf 63))) (.leaf 52)))) (.leaf 165)) (.leaf 82))) (.pivot 11 (.pivot 15 (.pivot 10 (.pivot 7 (.pivot 4 (.pivot 12 (.leaf 16) (.pivot 16 (.pivot 17 (.leaf 100) (.pivot 2 (.pivot 0 (.leaf 176) (.pivot 6 (.leaf 129) (.pivot 1 (.leaf 24) (.leaf 179)))) (.pivot 1 (.pivot 0 (.leaf 122) (.pivot 6 (.leaf 129) (.leaf 75))) (.leaf 57)))) (.pivot 2 (.pivot 17 (.leaf 100) (.pivot 1 (.leaf 24) (.pivot 3 (.pivot 6 (.pivot 0 (.leaf 18) (.leaf 27)) (.leaf 102)) (.leaf 63)))) (.pivot 3 (.pivot 17 (.leaf 100) (.pivot 0 (.pivot 1 (.pivot 6 (.leaf 1) (.leaf 102)) (.leaf 57)) (.leaf 77))) (.leaf 0))))) (.pivot 14 (.leaf 15) (.leaf 165))) (.pivot 17 (.pivot 16 (.pivot 4 (.pivot 2 (.pivot 0 (.leaf 176) (.pivot 1 (.leaf 134) (.pivot 6 (.leaf 129) (.leaf 1)))) (.pivot 12 (.leaf 16) (.pivot 1 (.pivot 6 (.leaf 129) (.pivot 0 (.leaf 27) (.leaf 75))) (.leaf 56)))) (.pivot 14 (.leaf 15) (.leaf 165))) (.pivot 1 (.pivot 4 (.pivot 2 (.leaf 134) (.pivot 0 (.pivot 6 (.leaf 126) (.leaf 102)) (.leaf 77))) (.pivot 14 (.leaf 15) (.leaf 165))) (.pivot 6 (.pivot 0 (.pivot 2 (.leaf 18) (.pivot 14 (.leaf 15) (.pivot 4 (.pivot 12 (.leaf 16) (.leaf 56)) (.leaf 152)))) (.leaf 105)) (.leaf 102)))) (.leaf 52))) (.pivot 4 (.pivot 14 (.pivot 17 (.pivot 16 (.pivot 7 (.leaf 92) (.pivot 2 (.pivot 0 (.leaf 90) (.pivot 1 (.leaf 169) (.pivot 6 (.leaf 17) (.leaf 1)))) (.pivot 12 (.leaf 107) (.pivot 1 (.pivot 0 (.leaf 27) (.pivot 3 (.pivot 6 (.leaf 17) (.leaf 75)) (.leaf 0))) (.leaf 56))))) (.pivot 7 (.leaf 92) (.pivot 1 (.pivot 2 (.leaf 169) (.pivot 3 (.pivot 6 (.pivot 0 (.leaf 127) (.leaf 77)) (.leaf 102)) (.pivot 0 (.pivot 6 (.leaf 127) (.leaf 102)) (.leaf 77)))) (.pivot 6 (.pivot 0 (.pivot 2 (.leaf 18) (.pivot 12 (.leaf 107) (.leaf 56))) (.leaf 105)) (.leaf 102))))) (.pivot 16 (.pivot 2 (.pivot 0 (.leaf 90) (.pivot 7 (.pivot 1 (.leaf 24) (.pivot 6 (.leaf 17) (.leaf 179))) (.leaf 52))) (.pivot 7 (.pivot 1 (.pivot 12 (.leaf 107) (.pivot 0 (.leaf 114) (.pivot 6 (.leaf 17) (.leaf 75)))) (.leaf 57)) (.leaf 52))) (.pivot 3 (.pivot 7 (.pivot 2 (.pivot 6 (.pivot 1 (.leaf 24) (.pivot 0 (.leaf 18) (.leaf 27))) (.leaf 102)) (.pivot 1 (.pivot 6 (.pivot 0 (.leaf 1) (.leaf 77)) (.leaf 102)) (.leaf 57))) (.leaf 52)) (.pivot 0 (.pivot 1 (.pivot 6 (.pivot 7 (.leaf 1) (.leaf 52)) (.leaf 102)) (.leaf 63)) (.leaf 130))))) (.leaf 108)) (.leaf 82))) (.leaf 166)) (.leaf 14))) (.leaf 89)) 0 270848 (by decide +kernel)
theorem forces_008502 : MaskForcesClause (m := 20) fixedMasks 0 270336 := by
  exact mask_tree_join 9 forces_008503 forces_010306
theorem forces_005472 : MaskForcesClause (m := 20) fixedMasks 0 262144 := by
  exact mask_tree_join 13 forces_005473 forces_008502
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 18 forces_000001 forces_005472

#print axioms forces_008503
#print axioms forces_010306
#print axioms forces_008502
#print axioms forces_005472
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0]

def facets : List Nat := [132, 136, 144, 160, 257, 258, 260, 264, 272, 288, 513, 514, 592, 608, 1025, 1026, 1028, 1032, 1104, 1120]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[80, 544, 576, 1056, 1088], [132], [136], [257], [513], [258], [144], [514], [264], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨195, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨12682, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨270730, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786444, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528778, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786826, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨787200, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨650, ⟨[(3,7), (5,7), (3,8), (5,8)], [136]⟩⟩,
  .edge ⟨585, ⟨[(2,7), (5,7), (2,8), (5,8)], [132]⟩⟩,
  .edge ⟨3120, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨14880, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨530976, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨49200, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨10784, ⟨[(1,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨52224, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5392, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨82000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨325, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨98400, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨6432, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨780, ⟨[(4,7), (5,7), (4,8), (5,8)], [144]⟩⟩,
  .edge ⟨197194, ⟨[(3,7), (5,7), (2,8), (5,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨6245, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨390, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨529152, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98597, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨196611, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨157446, ⟨[(3,7), (4,7), (4,8), (5,8), (0,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨14441, ⟨[(4,6), (5,6), (2,7), (5,7), (1,8), (2,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨270665, ⟨[(4,6), (5,6), (2,7), (5,7), (2,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨63008, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨152582, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨87045, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨58912, ⟨[(1,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨301056, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨91909, ⟨[(2,7), (4,7), (4,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨353285, ⟨[(4,6), (5,6), (2,7), (4,7), (0,9), (5,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨295200, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨10540, ⟨[(4,7), (5,7), (1,8), (4,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85285, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨10410, ⟨[(3,7), (5,7), (1,8), (3,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨393600, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩,
  .edge ⟨10345, ⟨[(2,7), (5,7), (1,8), (2,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨91145, ⟨[(2,7), (5,7), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨85088, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨150688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨85155, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13056, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨272672, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨393868, ⟨[(4,7), (5,7), (3,8), (5,8), (3,10), (4,10)], [144]⟩⟩,
  .edge ⟨871721, ⟨[(4,6), (5,6), (2,7), (5,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨402048, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨656000, ⟨[(3,8), (5,8), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨611337, ⟨[(4,6), (5,6), (2,7), (5,7), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨659462, ⟨[(4,6), (5,6), (3,7), (4,7), (3,10), (5,10)], [136]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12934, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨393222, ⟨[(3,7), (4,7), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨656134, ⟨[(3,7), (4,7), (4,8), (5,8), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨85545, ⟨[(2,7), (5,7), (1,8), (5,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨655370, ⟨[(3,7), (5,7), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨655756, ⟨[(4,7), (5,7), (3,8), (4,8), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨871973, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (5,8), (0,9), (1,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨401418, ⟨[(4,6), (5,6), (3,7), (5,7), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659840, ⟨[(4,6), (5,6), (3,8), (4,8), (3,10), (5,10)], [264]⟩⟩,
  .edge ⟨393994, ⟨[(3,7), (5,7), (4,8), (5,8), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨98857, ⟨[(2,7), (5,7), (1,8), (5,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨164000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨563200, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨567296, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨787078, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨885285, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (5,8), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨178186, ⟨[(4,6), (5,6), (3,7), (5,7), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨98467, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨305152, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨12869, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨94741, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (5,8), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨327685, ⟨[(2,7), (4,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨111141, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (5,8), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨298256, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13840, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨278800, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨9744, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨283648, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨803344, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5205, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨201877, ⟨[(2,7), (4,7), (0,8), (3,8), (0,9), (4,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨147994, ⟨[(3,7), (5,7), (0,8), (5,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5270, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [136]⟩⟩,
  .edge ⟨271104, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82197, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨822800, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (1,9), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨147600, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨202917, ⟨[(2,7), (4,7), (1,8), (3,8), (1,9), (4,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨104453, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨819744, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164394, ⟨[(3,7), (5,7), (1,8), (5,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨806432, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (1,9), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨151082, ⟨[(3,7), (5,7), (1,8), (5,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨167450, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨167056, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨852544, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨336448, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196800, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨851977, ⟨[(4,6), (5,6), (2,7), (5,7), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨336515, ⟨[(4,6), (5,6), (2,7), (3,7), (3,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨197257, ⟨[(2,7), (5,7), (3,8), (5,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨55568, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨287744, ⟨[(4,6), (5,6), (0,9), (5,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨328000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨328457, ⟨[(2,7), (5,7), (4,8), (5,8), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨281888, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨152773, ⟨[(2,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨87238, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨82067, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨6310, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [136]⟩⟩,
  .edge ⟨211113, ⟨[(4,6), (5,6), (2,7), (5,7), (1,8), (3,8), (1,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨95875, ⟨[(4,6), (5,6), (2,7), (3,7), (3,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨95808, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨393539, ⟨[(2,7), (3,7), (2,8), (4,8), (3,10), (4,10)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786761, ⟨[(4,6), (5,6), (2,7), (5,7), (2,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨163939, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨101523, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨59920, ⟨[(0,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨101913, ⟨[(2,7), (5,7), (0,8), (5,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨82457, ⟨[(2,7), (5,7), (0,8), (5,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨166995, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨147539, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨271632, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨101456, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨335881, ⟨[(4,6), (5,6), (2,7), (5,7), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨113216, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨393413, ⟨[(2,7), (4,7), (2,8), (3,8), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨328067, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨167190, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨401609, ⟨[(4,6), (5,6), (2,7), (5,7), (2,8), (3,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196934, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨399520, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨164134, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨6700, ⟨[(4,7), (5,7), (1,8), (5,8), (1,9), (4,9)], [144]⟩⟩,
  .edge ⟨328268, ⟨[(4,7), (5,7), (2,8), (5,8), (2,10), (4,10)], [144]⟩⟩,
  .edge ⟨333920, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨334377, ⟨[(2,7), (5,7), (1,8), (5,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨338016, ⟨[(4,6), (5,6), (1,8), (2,8), (1,9), (5,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨282156, ⟨[(4,7), (5,7), (1,8), (5,8), (0,9), (1,9), (0,10), (4,10)], [144]⟩⟩,
  .edge ⟨530537, ⟨[(4,6), (5,6), (2,7), (5,7), (1,8), (2,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨398480, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨278613, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨272485, ⟨[(4,6), (5,6), (2,7), (4,7), (1,8), (2,8), (1,9), (5,9)], [132]⟩⟩,
  .edge ⟨403616, ⟨[(4,6), (5,6), (1,8), (3,8), (1,9), (5,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨157251, ⟨[(2,7), (3,7), (2,8), (5,8), (0,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨284720, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278678, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [136]⟩⟩,
  .edge ⟨91712, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨402576, ⟨[(4,6), (5,6), (0,8), (3,8), (0,9), (5,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨300080, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨295078, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [136]⟩⟩,
  .edge ⟨303274, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (3,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨286874, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (3,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨13466, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (3,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨271510, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (3,8), (0,9), (5,9)], [136]⟩⟩,
  .edge ⟨272550, ⟨[(4,6), (5,6), (3,7), (4,7), (1,8), (3,8), (1,9), (5,9)], [136]⟩⟩,
  .edge ⟨802970, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (3,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529562, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (3,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9370, ⟨[(3,7), (5,7), (0,8), (3,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨287248, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨303648, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨150627, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332880, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨147734, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨150822, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨13401, ⟨[(4,6), (5,6), (2,7), (5,7), (0,8), (2,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨286809, ⟨[(4,6), (5,6), (2,7), (5,7), (0,8), (2,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨303209, ⟨[(4,6), (5,6), (2,7), (5,7), (1,8), (2,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9305, ⟨[(2,7), (5,7), (0,8), (2,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨336976, ⟨[(4,6), (5,6), (0,8), (2,8), (0,9), (5,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101653, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨196997, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨336074, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (3,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨401987, ⟨[(4,6), (5,6), (2,7), (3,7), (2,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨327878, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [136]⟩⟩,
  .edge ⟨54560, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨271445, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (2,8), (0,9), (5,9)], [132]⟩⟩,
  .edge ⟨295013, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58668, ⟨[(4,7), (5,7), (1,8), (4,8), (0,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨12617, ⟨[(4,6), (5,6), (2,7), (5,7), (2,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨549888, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨665760, ⟨[(1,8), (3,8), (1,9), (5,9), (3,10), (5,10)], [258]⟩⟩,
  .edge ⟨664720, ⟨[(0,8), (3,8), (0,9), (5,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨659779, ⟨[(4,6), (5,6), (2,7), (3,7), (2,8), (4,8), (3,10), (5,10)], [132]⟩⟩,
  .edge ⟨594240, ⟨[(4,6), (5,6), (2,8), (4,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨87360, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206954, ⟨[(3,7), (5,7), (1,8), (2,8), (1,9), (5,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨599120, ⟨[(0,8), (2,8), (0,9), (5,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨600160, ⟨[(1,8), (2,8), (1,9), (5,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨664659, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (5,9), (3,10), (5,10)], [132]⟩⟩,
  .edge ⟨665894, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (5,9), (3,10), (5,10)], [136]⟩⟩,
  .edge ⟨665699, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (5,9), (3,10), (5,10)], [132]⟩⟩,
  .edge ⟨540956, ⟨[(4,7), (5,7), (0,8), (4,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9500, ⟨[(4,7), (5,7), (0,8), (4,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557356, ⟨[(4,7), (5,7), (1,8), (4,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨541200, ⟨[(0,8), (5,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨557600, ⟨[(1,8), (5,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529936, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨59676, ⟨[(4,7), (5,7), (0,8), (4,8), (1,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨156682, ⟨[(3,7), (5,7), (0,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨58538, ⟨[(3,7), (5,7), (1,8), (3,8), (0,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨173114, ⟨[(3,7), (5,7), (0,8), (1,8), (0,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨157754, ⟨[(3,7), (5,7), (0,8), (1,8), (1,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨59546, ⟨[(3,7), (5,7), (0,8), (3,8), (1,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨174090, ⟨[(3,7), (5,7), (1,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨170368, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨152960, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨176426, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (4,8), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨160026, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (4,8), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨157312, ⟨[(3,8), (5,8), (0,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨174720, ⟨[(3,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨174854, ⟨[(3,7), (4,7), (4,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨92217, ⟨[(2,7), (5,7), (0,8), (1,8), (1,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨107577, ⟨[(2,7), (5,7), (0,8), (1,8), (0,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨600357, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (5,9), (2,10), (5,10)], [132]⟩⟩,
  .edge ⟨600227, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (5,9), (2,10), (5,10)], [132]⟩⟩,
  .edge ⟨589833, ⟨[(2,7), (5,7), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨594307, ⟨[(4,6), (5,6), (2,7), (3,7), (3,8), (4,8), (2,10), (5,10)], [132]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨599317, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (5,9), (2,10), (5,10)], [132]⟩⟩,
  .edge ⟨599187, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (5,9), (2,10), (5,10)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BVglAmLbAKATAAFRAACyADRLAAIXAAAcAAKfAAFMABwVAANJAACkAAPdAADYABBjAAshAAbHAAUBAAEEAAWDAAB-AAYNAADMAAaPAABoAAACAAdPAABoAAlFAAgDAAByAAiNAADMAAkBAACaAAACAAnNAADMAArDAAqBAAA2AAAkAAAwAA4FAAvPAABoAAxDAAByAA3ZAA2BAA1NAACWAAAiAADkAADWABABAA7PAABoAA_DAA-NAAFmAAAiAAAwAAC0ABbhABaPABNDABGNAADMABIBAADSABMFABLZAABwAADWAAAkABZFABUHABRBAACaABTNAADMAAD-ABWNAADMABYBAACaAAD-AAFSAAC4ABvPABoFABnZABgDAABwABmBABjHAAAAABlNAACWAAAiAAA2AADWABuBABtDABsNAAACAAAiAAFSAAC0AAC4ACiPABzjAABoACNhACCDAB3NAADMAB5BAADSACBFACAdAB9JAAEwAB_ZAABwAAAgAAAeAAAkACGJACFdAAFKAAAeACMFACJBAACaACLNAADMAAD8AAEMACRJACQdAAFKAAAeACbFACaZACVDAABwACZNACYBAACWAAA2AAECAAAgAChBACgDACfNAAACAAECAAEMAAFgACmJACldAAFKAAAeADQZAC_hAC0FACrHAAAAACzjACuBAACaACwDAAByACyNAADMAAACAADIAC-jAC9DAC4HAAB-AC6NAADMAC8BAAA2AAAkAAAwAADIADPjADIFADDDAAByADHBADGNAACWAAECAAD0ADOBADNNADMDAAFmAAAwAAECAAFgAADIAAAgAGlJADUVAACkADWdAAFKAEejADxhADaPAABoADqDADdHAAB-ADfNAADMADhFAAByADnfADkXAACUADmBAAA2AAAkADpBAAA2AAAkADwFADtBAACaADvNAADMAAACAAAwAEJXAD0fAACUAEAFAD3PAABoAD5DAAByAD_ZAD-BAD9NAACWAAAmAACSAAFqAEIBAEHNAEEPAABoAEGDAAFmAAAwAAAmAAA0AEdZAEUFAENDAAByAEPPAABoAETBAESNAACWAABaAABeAEcBAEbNAEYPAABoAEaDAAFmAAAwAABaAABQAAAoAFmhAFPZAE4FAEjHAAAAAEvXAEmfAABGAEoNAADMAEsDAErPAABwAACGAEuBAACaAADyAE3PAEyDAABwAE0NAADMAE2BAACaAAFOAABcAFGfAE7XAABGAFFDAE-NAADMAFEBAFBHAAEEAFDPAADSAABcAAAkAAFUAFODAFNPAFKBAADSAFMNAADMAAAkAACGAAEUAFlPAFaDAFTNAADMAFVBAADSAFZXAFYfAACUAAFqAAAoAFkFAFdBAACaAFfNAADMAFjXAFifAACUAADyAAAoAABAAAGoAGSZAF_fAFqXAABGAF2FAF1PAFuDAABwAF0BAFxHAAAAAFzNAACWAABaAAA2AABcAF-BAF9DAF8PAF7NAAACAABaAABcAAFUAABQAGJFAGIPAGDDAABwAGHNAGGBAACWAAA2AAAmAACGAGRBAGQDAGPPAGONAAACAAAmAACGAAEUAAA0AGkPAGjNAGcDAGXBAAACAGbfAGaXAACUAAAoAAFqAGiFAGhXAGgfAACUAAFqAAAoAABAAAF-AAGoAIJjAGoPAABoAHcDAGrHAAB-AHDhAGuNAADMAGwFAAByAG6XAGzfAACUAG5dAG2VAADYAG4BAAA2AAAkAAAaAHCZAHBVAG-dAACmAHABAAA2AAAkAAAUAAAoAHRdAHGVAADYAHQXAHJfAACUAHLFAAByAHPBAHONAAFmAAAmAAA0AAAUAHbfAHUXAACUAHWFAAByAHaBAHZNAAFmAAAiAAC0AAAaAHkhAHjFAHgBAACaAHiNAADMAAACAAAwAH-ZAHzfAHoXAABGAHsdAHrVAACmAAAUAHyBAHxFAHwNAACWAAAiAAAwAADkAH9BAH8dAH3VAACmAH7FAH6NAACWAAAmAAAwAAAaAACSAIIVAIBdAADYAIHBAIGfAIFXAACUAAAoAAAaAADkAAAgAJFhAIsdAINVAADYAIrZAIeFAIRHAAAAAIdXAIUfAABGAIWNAADMAIaDAIZPAABwAACGAIcBAACaAADyAAAUAIifAIhXAABGAAAUAIqDAIpPAImBAADSAIoNAADMAAAkAACGAAEUAAAgAJEfAIvXAACUAI7FAI6PAIzNAADMAI1BAACaAI5DAI4ZAABwAAAoAAD-AAC4AJDDAJCPAI_BAADSAJBNAADMAAAkAAC4AAFSAAAaAJhdAJIVAADYAJOfAJNZAJMXAABGAAAUAAAgAJgPAJZFAJYZAJTDAABwAJXNAJWBAACWAAA2AAAmAAAgAJfBAJeDAJdNAAACAAAmAAEUAAA0AACGAJ_fAJ4ZAJlXAABGAJvFAJuPAJpDAABwAJtNAJsBAACWAAA2AAAiAAC4AJ3BAJ2DAJ1PAJ0NAAACAAAiAAC4AAFSAAC0AJ-PAJ9NAJ8XAACUAAAoAAAiAAC4AAAaAXcHAOHRALuPAKFDAAAGAKvBAKINAAA8AKKhAAEEAKcJAKNVAAEAAKVLAKQXAABiAKSfAABMAKUdAACiAAAeAKbfAKYXAACUAKadAACiAABaAAAmAKmLAKfXAABiAKldAKiVAADYAKkfAABMAAECAAAiAKufAKpXAACUAKtdAKsVAADYAAAUAAAiAAAmAKxjAABUALJVAK0JAAEAAK2dAADYAK-LAK5XAABiAK9hAK8NAADaAAD-AAA2ALIfALHnALCXAACKALGNALFhAADaAAA2AAD-AAGSAAAaALTXALMLAABiALOfAACUALSNALRhAADaAAA2AADyALfJALWdAACiALefALZLAABMALdNALchAADaAAA2AAFOAAAeALtLALifAABMALsNALnZALmhAADaAAA2ALrnALqhAADaAAA2AACIAAD8AAAUAMgBALxNAAA8ALzhAAEEAMNfAL2XAACUAMCdAL5VAADYAMBjAL8DAAB-AL-JAACiAMALAABMAAAUAADOAMMjAMLJAMGDAAB-AMIVAAEAAMKLAABMAABaAAAiAADOAMfLAMYJAMRVAAEAAMTXAABiAMXjAMWdAACiAAAeAADOAMedAMbVAADYAMdXAABiAAECAAAiAAAmANELAMjXAABiAMxVAMmdAADYAMoJAAEAAMwjAMrDAAB-AMvhAMuNAADaAAACAADkAAC4AMzfAABMAM_jAM2DAAB-AM6JAM5dAACiAAAeAM-hAM9NAADaAAACAAD0ANDJANCdAACiAAAeAADIANgJANHVAAEAANZjANKDAAB-ANUfANNXAACUANTNANQdAACiANShAADaAABeAAACANYhANXNAADaAAACAACSANffANcXAACUANedAACiAABcAACGAN-jANjDAAB-ANvfANmXAACUANuVANpdAADYANtNANshAADaAADkAAACAAAUAN9dANyVAADYAN8hAN3ZAN2NAADaAAACAN7nAN6FAAAIAACwAAGUAACSAAAaAOGdAOFfAOCXAACUAOEVAADYAAAUAACGAAC4AVHnARsBAOLhAADQAP3NAO6XAOPLAABWAORfAACKAOjJAOUVAAFcAOcjAOXDAAB4AOZFAAAIAObPAAEOAAAwAOeFAAAIAOiDAOhPAAACAACGAAEUAOvjAOmDAAB4AOoFAAAIAOudAOrVAADYAOtPAAEOAAAwAAAaAO5dAOyVAADYAO0FAAAIAO4DAO3PAAACAACGAAEUAAAaAPOVAO9JAAFcAO_dAADYAPHjAPCDAAB4APEFAAAIAPGPAAEOAAAwAPJFAAAIAPNPAPMDAAACAAFSAAC4APQFAAAIAPiDAPTjAAB4APVPAAACAPddAPYJAAFYAPcLAPbfAAFaAADIAAAUAPhfAPgLAAFaAABcAAAeAPuJAPldAAFYAPpLAPofAAFaAAAeAPtjAPsPAAEOAAAwAAFUAP2LAP1PAPyfAAFaAP0jAAEOAAEMAAAwAAAUAQpjAP6DAAB4AQEVAP9dAADYAQDJAQAPAAE0AQCFAAAIAAAwAAAiAQOXAQHfAACKAQNLAQKPAAEqAQMFAAAIAAAwAAAmAQedAQVJAQSFAAAIAQUPAAC4AAAwAQXFAAAIAQdLAQcPAQbfAACGAAECAAAwAAAUAQoZAQhFAAAAAQnLAQmfAQlPAACGAAAwAAAeAABaAAF-ARJdAQsVAADYAQ8fAQvXAACKAQxFAAAIAQ7DAQ2JAQ1PAAE8AADOAQ6LAQ5PAAE6AADOAAAUAAEQARIPAQ_FAAAIARHDARCJAAE8ARGLARFXAABSAAECAAAmAAEQAADOARZfARMXAACKAROFAAAIARYDARXPARWJARTVAAFIARVLAAE6AABaAAAiAADOAAEQARrJARqPARhVAReDAAFIARgFAAAIAAEQARpLARkFAAAIARoDARnXAABSAAAeAAEQAAAmAADOAAAiATeDARvjAAB4ASvPASMJARzVAAFIAR1dAAE8ASBXAR4fAACKAR6FAAAIAR8LAABSASAhAR_NAAFkAAAkAAA0ASDFAAAIASHLASGfAAE6AAAeASLhASKNAAFkAAAkAABQAScXASPfAACKASRFAAAIASTLAABSASbdASWVAADYASaNASZhAAFkAAA0AAAkAAAaASeFAAAIASmVAShdAADYASlhASkNAAFkAAAkAAC0ASuLASpfAAE6ASthASsNAAFkAAAkAAFgAAAUASxFAAAIATdhAS6XAS1fAACKAS5NAS4LAAEeAACGAAAkATCVAS9dAADYATBJATANAAFeAAAkAAC4ATUZATNJATMNATHdAAAiATLLATKfAAAmAAAeAABcAAAkATTLATSfATRNAAAmAAAkAADIAAAUATcdATbJATaLATZNAAAiAAAkAAAoAAAgAAGoAAFiATgFAAAIAT8VATjdAADYATtJATsPATnjAAE0ATrNATqhAAFeAAA2AAAkAAAwAT7hAT6NAT1XATyLAAEeAT0fAACKAAAaAT5PAT4jAADOAAFSAAAwAAAkAAC0AUSXAT_fAACKAUJLAUIPAUDjAAEqAUHNAUGhAAEeAAA2AAAkAAAwAURhAUQjAUPNAUOPAADOAAAwAAAkAAEUAAA0AUqhAUpNAUgJAUXdAAAiAUbLAUafAAAmAAAeAUfjAUePAADOAAAwAAFUAUoLAUnPAUkfAAAmAUmjAADOAAEMAAAwAAAUAAAkAU6dAU5PAU0fAUzjAUwJAAC4AUyLAACGAAAUAAA2AU4JAU3jAAC4AAA2AAFgAAAwAVGJAVFLAVEjAVDNAVCfAVBPAACGAAAwAAAeAAAkAAA2AABQAAC0AXbZAVKFAAAAAWSjAVNDAAB-AWRPAVyLAVRXAAESAVfJAVUVAAEkAVaNAVXdAAC4AVZfAACGAAAeAVcdAAC4AVefAACGAAAeAVxdAViVAACmAVqNAVlBAAEOAVnfAACGAVphAADOAAFgAVwBAVtfAACGAVvhAAEEAAECAAAkAAGSAWIJAV1VAAEkAWHfAV4XAABGAWANAV7BAAEOAV9dAAC4AV_hAADOAABQAWGBAWDdAAC4AWFhAAEEAABaAAAkAAGUAWQdAWLVAACmAWPfAWOXAABGAAAUAAGUAAGSAAAwAXaDAXZPAW0JAWXVAAE-AWtfAWaXAABGAWkBAWdNAAACAWfLAAE6AWhdAAE8AWjhAAEEAABaAWmLAAE6AWsNAWpdAAE8AWrhAAFkAABQAAAkAWzLAWwXAABSAWydAAE8AAAeAAGUAXQLAXDNAW4XAABSAXCdAW7VAACmAW9BAAACAW_fAAE6AXBhAAFkAAFgAAGSAXPdAXGVAACmAXIfAAE6AXOBAXLXAABSAXNhAAEEAAECAAAkAAGSAXYdAXTVAACmAXXfAXWXAABGAAAUAAGUAAGSAABqAAB0AAAyAbkRAY3LAXgXAABiAXoJAXjVAAEAAXlfAABMAXndAACiAAAeAYIjAXrPAABUAYHDAX8BAXvNAADuAXxFAAByAX5dAX0VAADYAX2fAABMAX4hAAA2AAECAX7hAAA2AAAiAYAhAX_NAADaAAASAYGdAYDVAADYAYFfAABMAAD4AAD6AAAQAYghAYXdAYMVAADYAYOfAABMAYWDAYVPAYSBAAEKAYUNAADaAAASAADIAADGAYfDAYePAYbBAAEKAYdNAADaAAASAAC4AACuAYudAYjVAADYAYlfAABMAYtBAYsDAYrPAYqNAAACAAECAADIAADGAAD4AY2BAY1DAY0PAYzNAAACAAAiAAC4AACuAAD6AaLJAY6VAAEAAZajAY9PAABUAZPBAZODAZBNAADuAZDFAAByAZJXAZGfAACUAZIhAAA2AAAmAZLdAACiAZNhAAA2AABaAAAQAZThAZSNAADaAAASAZZfAZWXAACUAZYdAACiAAB2AACEAZ0hAZtDAZiPAZfBAAEKAZhNAADaAAASAZsfAZlXAACUAZnNAADaAZrBAZqdAACiAABcAAASAACGAZzfAZwXAACUAZydAACiAADEAADAAaCfAZ3XAACUAZ5dAACiAaBBAaADAZ_PAZ-NAAACAABaAABcAADEAAB2AaKBAaJDAaIPAaHNAAACAAAmAACGAADAAACEAazjAaWhAaPPAABUAaVDAaSNAADaAaUBAAA2AAASAAAQAamdAaZVAADYAalXAacfAACUAakBAafPAABUAajDAaiNAADuAAAmAAAQAACEAAAUAayBAaxfAaqXAACUAawNAatDAADuAavPAABUAAAQAAAiAAAaAAD6AbRdAa6fAa3XAACUAa5VAADYAAAUAbGhAa9VAADYAbFDAbEPAbBBAAEKAbDNAADaAAASAACGAADAAbQBAbJVAADYAbPDAbOPAbNNAAACAAAmAACGAADAAACEAbjDAbiPAbZhAbWBAAEKAbYNAADaAAASAbhfAbcXAACUAbgBAbfNAAACAAAiAAD6AAAaAAC4AACuAmKFAiFZAd4VAbpdAACmAcrJAcEPAbtjAAEkAbvDAACwAb1NAbyhAAFQAb0BAACqAAA2Ab9fAb4XAABGAb8BAb7hAACaAAAsAAASAcDLAcCBAcBhAACaAAAsAAASAADAAcWNAcHhAAFQAcJBAACqAcRfAcMXAABGAcQjAcPDAAByAAAQAADUAcVjAcUDAAByAAAQAADUAcifAcZXAABGAchDAccjAAByAcgBAcfhAACaAADOAAASAAAQAcmjAclDAAByAAAQAcqhAcpBAACaAAASAADOAdXjAdEBAc7XAc4LAcxPAAESAczNAAAuAc1fAABGAc3DAAByAAAQAc6fAABGAAAaAc9DAAByAdDPAdANAAEIAdChAACaAAAiAAAQAdWhAdPXAdMLAdJPAAESAdLNAAEaAAASAdOfAABGAAAaAdRDAAByAdVNAdUPAADOAAAQAAASAAD6Ad3DAd2PAdnLAdcXAADmAdiBAdfNAAACAdhhAACaAAAiAdmhAdlNAAFoAAASAAD6Ad1fAdqXAABGAdwBAdtNAAACAdvhAACaAAAiAd0hAdzNAAFoAAASAAD6AAAaAAC4AACuAfCXAd7fAABGAefLAeMPAd_jAAESAeBDAADmAeHNAeEhAAEaAeGBAAAuAAA2AeLBAeKhAACaAAAsAAASAeWNAePhAAEaAeRBAAAuAeVjAeUDAAByAAAQAADUAeeDAeZjAAByAedhAecBAACaAAASAADOAAAQAezjAeqBAejDAAByAepPAemNAAEIAeohAACaAAAmAAAQAeyhAetDAAByAexNAewPAADOAAAQAAASAACEAfBDAfAPAe7BAe4NAAACAe6hAACaAAAmAe_hAe-NAAFoAAASAACEAACGAADAAgkDAfzBAfGjAAByAfYPAfJNAAACAfLhAACaAfTJAfOdAAEwAfSLAfRfAAE4AAAeAABaAfXLAfWfAAE4AAECAAAUAfoJAffdAfcNAAEmAfehAACaAADOAfnLAfmfAfjNAAFuAflhAACaAADOAAAeAABcAfydAfxfAfwLAftNAAFuAfvhAACaAADOAAAUAADIAAC4AgRhAf2jAAByAf6PAf5NAAFoAAASAgIJAgDLAgCNAf_dAAAiAgBfAAAmAAAeAAASAgHdAgGNAAAiAAASAABcAgQLAgPdAgONAgNfAAAmAADIAAASAAC4AAAUAgTjAAByAgjPAgeJAgbLAgYdAAEwAgafAAE4AAAeAgddAAEwAAB2AgifAghLAAE4AAAUAAD4AADUAhOjAg5BAg4PAgpNAAEIAgrhAACaAgzJAgudAAC4AgyLAgxfAACGAAAeAABaAg3LAg2fAACGAAECAAAUAAAQAhNPAg-hAg9NAADOAAASAhIJAhFLAhCdAAC4AhEfAACGAAAeAhHdAAC4AAB2AhMfAhLLAACGAAAUAAD4AAAQAhsBAhhJAhaLAhXNAhUdAAEmAhWfAAFuAAAeAhZhAACaAAAsAhgdAhdNAAEmAhfhAACaAAAsAADEAhrdAhqfAhlhAACaAhpNAhoLAAFuAAAUAAAsAADGAACuAiEhAh7JAh2LAh1NAhydAAAiAh0fAAAmAAAeAAASAh6NAh5dAAAiAADEAAASAiDdAiCfAiBNAiALAAAmAAAUAAASAADGAACuAAA2AmJnAjwVAiJdAADYAi3JAicPAiNjAAE0AiVNAiQhAAFeAiSBAAFsAiUDAAFAAAA2AiXDAAFAAibBAiahAACaAAAsAAASAimNAifhAAFeAihBAAFsAiljAikDAAByAAAQAADUAi2BAivXAiqfAACKAishAACaAiuLAAAUAAAmAizjAiyDAAByAAAQAi1hAACaAADOAAASAjPXAi6fAACKAjOLAjBNAi-hAAEeAjABAAEoAAD6AjJjAjEPAAEqAjIBAjHDAAByAAAQAAASAjNDAjMPAAFCAAC4AACuAAAaAjnjAjcBAjTDAAByAjbLAjaPAjXNAAEIAjZfAACGAADWAAAQAAAoAjmhAjlNAjkLAjhPAADOAjjDAAByAAAQAAAoAAASAAD6AjvPAjuDAjtLAjsfAAE4AADWAAAoAACuAAC4Ak-XAjzfAACKAkbLAkINAj_PAj4hAAEeAj6jAAEqAj8BAAEoAj-DAAFCAAA2AkBhAAEeAkDBAAEoAkHjAkGDAAByAAAQAADUAkSPAkLjAAEqAkNDAAFCAkRhAkQBAACaAAASAAAsAkaBAkVhAACaAkZjAkYDAAByAAAQAADOAAASAk9dAkuBAklDAkkJAkhNAAEmAkjhAACaAAAmAAAgAktjAksJAkpNAAEmAkrPAAC4AAAQAAAgAADAAk2DAk1hAk0JAkzNAAAiAAASAAAgAACEAk8hAk7NAk6JAAAiAAAgAAASAACEAAFqAmIJAlrdAlWPAlDDAAEwAlNNAlGjAAC4AlMLAlJBAAEmAlLhAAAiAAA2AAAoAlVLAlQjAAC4AlUBAlThAACaAAAsAAASAAAoAlgBAlZNAAEmAldjAlcDAAByAAAQAlfhAACaAADOAlqDAljjAAByAlpLAloNAlnfAAAaAAGmAAASAAAoAAAQAmHLAmCPAl5NAl4fAlxBAAFuAlzDAAE4Al1hAAAmAl3jAACGAAA2AAAeAmBfAl8DAAE4AmAhAl_BAACaAAASAAF-AAAeAmGjAmFDAAByAAAQAAGoAAAoAAAgAAAyAAAqBBRTAtmnAmPRAAAOAprHAmSFAAAIAn-BAmVhAADQAnJJAmYdAACoAm6LAmbfAAC-AmrPAmeDAAAQAmmVAmhZAAGWAmjNAAASAmljAABqAAEQAmoNAAASAmqjAABqAAEQAmtNAAASAmzVAmyjAmxDAAB4AAAwAADOAm5ZAm4DAm3XAAAYAAAeAAAwAAF-AnCPAm9DAAAQAm_jAABqAnBNAAASAAEQAnGjAnFDAAB4AAAwAnINAAASAADOAnbLAnMfAAC-AnONAAASAnUjAnRPAABqAnTDAAB4AAAwAnadAnZPAnYDAAAQAAEQAADOAAAiAndNAAASAn9dAn8fAntZAniXAABGAnoDAnlPAAAQAnnVAACmAAAUAnsPAnrVAACmAAAUAAAwAn1DAnwPAAAQAn0VAnzXAAAeAAAoAAAgAn7PAn6VAn5XAAAeAAAoAAAgAAAwAAAmAAAiAo4JAoBdAACoAopLAoEfAAC-AoYPAoHjAABqAoRVAoKZAAGWAoMDAAAQAoQhAoPNAADKAAAkAAA2AoVhAoUNAADKAAAkAoXDAAAQAAA2AooNAobhAADKAojZAoiDAofVAAGWAohXAAAYAAAeAAAwAonjAomDAAB4AAAwAAFiAAAkAovjAosPAABqAouDAAB4AAAwAozhAoyNAADKAAAkAo3PAo2DAAAQAAA2AAFiApKLAo7fAAC-ApBjAo-PAABqApADAAB4AAAwApFhApENAADKAAAkApJPApIDAAAQAAA2AAFiApOhApNNAADKAAAkApqdAppfApeZApTXAABGApZDApWPAAAQApYjAAB4AAFiApdPApcjAABqAAA2AAAwApkPApjVApiXAAAeAAAoAAAgApoDApnjAAB4AAFiAAAwAAA0AAC0ArlZAqWLApvfAAC-Ap3JApydAACoAp0VAAGWAp2XAAAYAAAeAp5XAAAYAqRFAqEDAp9jAABuAp_PAACMAqDVAqCdAACmAAC4AADIAqMVAqHdAACmAqLPAqKjAABqAAGkAAGiAqQPAqPjAABqAAGkAAFIAqVVAqUdAACmAAGYAAGOAq4JAqZdAACoAqbVAAGWAqrXAqefAABGAqqFAqlDAqijAABuAqkPAACMAACGAqpPAqojAABqAAGaAAGcAAFwAq3FAqyDAqvjAABuAqxPAACMAABcAq2jAq1PAABqAABSAAGaAABOArcFArHDAq8jAABuAq-PAACMArGfArBXAABGArFdArEVAACmAAAUAAC4AACGArTXArKfAABGArSdArNVAACmArRPArQjAABqAAGeAAFIAAAaArbVArWdAACmArajArZPAABqAABSAAGgAAAUArkXArffAABGArjdAriVAACmAAGOAAAaAABOAtlFAsWLArpfAAC-Ar_JArsdAACoAr2DArvPAACMArxjAAByAr1VAr0XAAAUAAGmAAGoAr6jAr5PAABqAAAEAr-XAr9VAAAUAAGaAACQAsLDAsCPAACMAsKVAsFjAAByAsJdAsIXAADCAAGmAAC4AAAgAsVPAsOjAABqAsUXAsTVAsSdAADCAAGsAAAgAACQAAAEAs-JAsZdAACoAszPAsoNAsdjAABqAsfDAACMAsnfAsihAADKAsmVAslXAAC2AAAoAAGaAAGqAsyXAsrjAABqAstDAACMAsxfAswVAAC2AAGaAAGqAAAoAs9DAs2jAAByAs8XAs7VAs6fAAC2AACGAAGoAAAoAAAEAtYDAtNNAtCPAACMAtEjAAByAtMXAtLdAtKVAtJfAAAeAACGAAAgAAC4AAAoAtXBAtQhAACaAtWdAtTPAACMAtVjAAByAADOAAAiAAFyAtkPAtbjAABqAtjXAtiVAthdAtgfAAAeAAGqAAGsAAAgAAAoAAAEAAAAA2OHAwnRAugjAtrDAACCAttPAABUAtzhAtwBAADcAtyNAADaAAACAuXXAuOVAt_LAt4dAADeAt6JAAAUAt-BAt9NAAASAAAiAADkAuJfAuCJAACeAuEdAAAeAuIBAuHNAAASAAAiAADkAuNBAuMNAAASAAAmAACSAuSJAuRdAACiAAF0AuWBAuVNAAASAAGCAAHCAuffAuaLAABMAueBAudNAAASAAGEAAG6AACKAvWhAujBAADcAulNAADaAvNXAvAVAuxLAuqdAADeAusJAAAUAuwDAuvPAAAQAAC4AAD-Au7fAu0JAACeAu2dAAAeAu6DAu5PAAAQAAC4AAD-Au_DAu-PAAAQAACGAADyAvIDAvDPAAAQAvHJAvGdAACiAAF0AAF4AvMJAvLdAACiAAF0AAGGAvVfAvQLAABMAvUDAvTPAAAQAAF2AAGKAACKAwaXAv9dAvmLAvbVAADeAvdJAACiAvfFAAAqAvlPAviDAAAQAvkZAAAoAABuAAF4Av0fAvpJAACiAvrVAAAeAvzPAvuDAAAQAvyBAvxNAAASAAGCAAA2AAF4Av8PAv3DAAAQAv7NAv6BAAASAAA2AAAmAACGAwNJAwMVAwBLAAAUAwDfAACeAwLNAwGBAAASAwKDAwJPAAAQAACGAAA2AAAmAAF0AwZPAwYNAwRFAAAqAwTDAAAQAwXZAwWBAAASAAA2AABuAAAiAAC4AwmfAwdLAABMAwlPAwkNAwhDAAAQAwjBAAASAAA2AAGEAAF2AACKAzVjAxAhAwxBAwsPAADUAwuDAAA2AwwFAACaAAAwAw5NAw0PAADOAw2DAAAsAw4FAAEYAAAwAw_FAw8PAABkAw-DAAByAAACAAAkAyyNAxDBAAASAxfPAxGFAABkAxaXAxVVAxOJAxLLAAAUAxNfAADIAAA0AxUdAxRLAABcAxTfAAAeAAA0AAC0AxZdAxYJAAC4AAHAAAF0AxefAxdLAACGAAG4AACKAyHDAxiFAAByAx2fAxtdAxmJAACuAxsVAxpXAAAeAxrLAADAAAG4AAHAAx1VAxwLAADAAx0XAxzJAADGAAC0AAG4AAF0AyGXAx_dAx6JAACuAx-VAx9LAADEAAA0AAHAAyFVAyEJAyDLAAAUAAA0AAC0AAF0AACKAyfXAyUVAyTZAyMdAACmAySJAyPLAAAUAyRfAABGAACSAADkAAG-AyeJAydZAyaLAyZdAAEuAAF0AycfAABGAACSAAG-AAHCAyxLAywfAypJAyoZAylVAAE2AyndAAAaAAF0AAG-AyvVAyudAytZAACmAAG-AADkAAHCAACKAAG6AzUZAzPLAy6PAy3XAAESAy5fAACGAACKAzKJAzBXAy-dAAEuAzAVAAAUAAF0AzJfAzEDAADAAzGVAAE2AzIdAAAaAAF0AACKAzOVAzNdAACmAAAiAAGCAzTXAzSfAABGAAAmAAGEAAF8A1FPAzYDAAAQAz0NAzfFAzchAAEYAzeBAAASAAA2AzzZAzqXAznhAzkLAAEaAzmfAABGAAEUAzpBAAASAAA2AzyLAzxfAzuhAAAmAzwBAAASAAA2AACKAAGIAABuA0sBA0FhAz4FAACaA0EZAz_XAz8LAAEcAz-fAABGAAEUA0DLA0CfAACEAACKAAGIAABuA0rZA0aXA0RdA0OLA0LVAACmA0NJAAEuAAGCA0QfAABGAAAmA0ZJA0WLA0VVAAAUAAF0A0YfAABGAAAmAAAiA0qLA0jVA0edAACmA0iJA0hfAAE2AACKAAAiA0pJA0odA0nfAAAaAACKAAF0AAGCAAGEAAF8A1EZA01XA00FA0xLAAEWA0zfAABGAADyAAAkA1DLA0-JA09fA06VAAE2A08dAAAaAAF0AACKA1CVA1BdAACmAAD-AAGGAAGKAAF6A2NZA1whA1bXA1YLA1LBAAEcA1NNAAEaA1TJA1QVAAAUA1SFAAEWAAAkA1XdA1WVAACmAAF4AAC4A1afAABGAACGA1vLA1ufA1fNAAAmA1hBAACEA1nJA1kVAAE2A1mdAAAaAAF0A1tDA1sVA1rdAACmAAC4AAF4AAACAACKAAF2A2MNA1zBAAASA2LFA16XA13LAAEWA15fAABGAACGA2KLA2DVA1-dAACmA2CJA2BfAAE2AACKAAC4A2JJA2IdA2HfAAAaAACKAAF0AAF4AAF2AAFiAADOAACAA6WRA4XjA2SPAABUA3wVA3DXA2kZA2XdAACmA2ZJAAAgA2fhA2cLAAAoA2efAABGAAAaA2hLAAAoA2jfAABGAAAaA3CFA27BA2oDAAByA2qhAACaA2yJA2tLAAAUA2vNAAAkA2xfAACeAAAmA20NAAAkA26dA23LAADeA25fAAAeAAAmAAAiA29DAAByA3BhA3ANAADaAAACAAG8AAAAA3dZA3GdAACmA3ShA3JNAADaA3RfA3MLAABMA3QBA3PDAAA2AABSAABWAACKA3WLA3VfAABMAACKA3cBA3bNA3aDAADuAABSAAGEAAG8A3nBA3mFA3lfA3iLAABMA3kDAAByAABSAACIAAAAA3rLA3qfAABMAACIA3vNA3uhAADaAAG8AAA6A4IBA4DDA30FAAByA32NAADuA34hAAA2A3-XA39JA38dAACiAAF0AAGCA4CfA4BLAABMAAGEAACKA4HJA4GdAACiAAF0AAFIA4WhA4LNAADaA4VJA4QXA4PdAACiAAF0A4ULA4TfAABMAACKAABWAAFcAAG8A6VDA5ahA4bNAADaA5RXA5IVA4rJA4gfAACeA4idAACiA4kZAAAgA4qFA4nPAAAwA4pLAAAUAACGAAAAA41LA4udAADeA40PA4xFAAAwA4zZAAAoAAAAAAC4A4_dA44ZAACmA4-FA47PAAAwA49fAAAeAACGAAAAA5HPA5CFAAAwA5GZA5FfAABGAAAaAAAAAAC4A5MJA5LdAACiAAF0A5QBA5PPAAEKAAF4AAFcA5VLA5UfAABMAACKA5ZBA5YPAAEKAAF2AABWA6KVA5_XA5oJA5fZAAAgA5hLAAAUA5jfAACeA5nPA5mFAAAwAAAAAACGA50dA5rLAADeA5tfAAAeA5zPA5yBA5xNAAACAAAmAAG8AACGA5-PA53FAAAwA59ZA56LAAAoA58fAABGAAAaAAAAAAC4A6DLA6CfAABMAACKA6JNA6IPA6HBAAACAAG8AAF2AAGEA6UdA6NJAACiA6TNA6SPA6RBAAACAAG8AAF4AAGCAAF0AAB4BAsZBAJFA9SVA7vXA6cdAACmA7CJA6fLAAAUA6xhA6iBAACaA6kNAAFQA6sDA6nPAACwA6pfAABGA6rjAAByAACGA6wjA6vPAAEkAAACAAB4A67jA60PAAEkA66BA63NAACqA65fAABGAAAmAAG8A7BBA6-NAACqA7AfAABGAAAmAAG8A7ahA7RjA7GBAACaA7OLA7JPAAESA7LNAAEaA7NDAAByAAACA7QfAABGAAAaA7TfAABGA7ZLA7YDA7XPAADmAAC4AAB4AAAaA7mjA7jLA7ePAAESA7iBA7hNAAAuAAAiAAG8A7lfAABGAAAaA7uBA7tNA7qLAAAuA7sfAABGAAAaAAAiAAG8A8fDA8KBA7zhAACaA7_NA72PAAACA74jAAByA76JAACqA7-LA79dAACmAAC4AAF2A8BjAAByA8JPA8EJAACwA8ILA8HdAACmAAAiAAGEAADOA8MdAACmA8ehA8VPA8QNAAFoA8ULA8TfAAE4AACKAABWA8XjAAByA8dLA8cJA8bfAAE2AACKAAC4AAF2AAG8A9RjA86BA8tPA8kNAAEIA8mhAACaA8oJAAEkA8sLA8rdAACmAAAiAAGEA8vdAACmA85fA84LA8zNAAFuA81JAAE2A83hAACaAAAiAABSAACKA9GPA89JAAEkA9FhA9EfA9BLAACGA9DNAADOAABWAACKAAG8A9QLA9PfA9KJAAE2A9OhA9NNAAAmAAACAAG8AACKAABSAAB4A-0XA-FBA9uDA9XhAACaA9jNA9aLAAAuA9cPAAACA9ejAAByA9iJA9hdAAEmAAF0AAF4A9tJA9sdA9nLAAEuA9pPAAEwA9rfAABGAAAmAAF0AAGCA-EjA9xhAACaA97NA90LAAAuA96dA93JAAEmA95PAAEIAAFIAAF0A-DJA-CdA9_LAAEuA-BfAABGAAAmAAF0AAGCAAB4A-dDA-chA-RPA-KLAADmA-MNAAFoA-QJA-PdAAEwAAF0AAFcA-TjAAByA-bJA-adA-XLAAEuA-ZfAABGAACGAAF0AAF4AAG8A-zhA-yjA-pPA-iLAAESA-odA-lJAAC4A-nNAADOAAFcAAF0A-xNA-sLAAEaA-wdA-vJAAAiAAFIAAF0AAACAAB4AAG8A_iDA_LhA-4BAACaA_KdA_DJA-8PAAEwA_ALA-_fAAAaAACKA_CjAAByAAF2A_JNA_GPAAFoA_IjAAByAAF4AAFcAAF0A_XNA_WBA_PPAAACA_RjAAByA_VJA_UdAAEmAAF0AAF4AAG8A_hJA_gdA_fLA_cPAAEwA_efAAAaAACKAAGEAAF0AAGCBAIjA_3BA_2dA_vJA_oNAAEmA_sLA_rfAAAaAACKA_uhAACaAAGEA_1PA_yNAAEIA_0hAACaAAGCAAFIAAF0BAHhBAAPA_7NAADOA__JA_-dAAC4AAF0AAFcBAGJBAFdBAENAAAiAAACAAF0AAFIAAG8AAB4BAdXBAUVBANdAACmBATJBAQfAABGBASLAAAUAAGQAAGMBAcJBAbdBAYLAAEuBAafAABGAAGQAAF0AAGOBArLBAmJBAlfBAidAAAaBAkVAAE2AAF0AACKBAqVBApdAACmAAGMAAGOAABOBBQFBBBDBA4BBAxjAAByBA3PBA0hAACaBA2NAAACAAF8AACABBANBA_hBA8PAAFoBA-jAAByAACAAAG8AAFyBBPPBBOjBBJNBBGhAADOBBIBAAEIAAG8BBNhBBMBAACaAAFyAAF8AAB4AAAEAAAABOLZBIMVBE1XBB4RBBXdAACmBBZJAAAgBBzPBBcjAABUBBuDBBtnBBmhBBhBAAEKBBjNAADaBBlHAAAKAAASBBoHAAAKBBqfAABGBBsLAAAoAAAaAAGSBBwfAABGBByLAAAoAAAaBB1fAABGBB3LAAAoAAAaBDcFBB7fAABGBChLBB-dAACmBCAJAAAUBCSjBCDDAAByBCJBBCGhAACaBCINAAAuAAAiBCLPAAESBCRHBCQNBCPhAAEaAADkAAACAAAQBCgPBCVDAADmBCfHBCaBBCZnAAAIAAGSBCeNBCdhAAEaAAA2AAD-AACuAAC4BC9jBCkDAAByBCuBBCnhAACaBCtNBCqJAACqBCsdAACmAAAaAAAmBC0PBCxJAAEkBCzdAACmAAAaBC8hBC7NBC4JAAFQBC6dAACmAAAaAAACAACSBDNhBDAdAACmBDMJBDLnBDEHAAAIBDKDBDHNAAFQBDJBAACaAAASAADAAAGUAAAaBDbPBDUDBDRJAACwBDTdAACmAAAaBDaHBDZNBDYnAAAIAAGUAAAmAADAAACGBDefAABGBEGLBDhdAACmBDjJAAAUBEFHBD0jBDthBDsnBDpBAADQBDrNAAEaAAAkAAGSBDzBBDynBDxNAAEiAAAiAAGSAAC0BD8hBD7nBD4BAADQBD6NAAEaAAAkAAGSBEEDBEDPBECBBEBNAAACAAAiAAC0AAC4AAFSAAAqBE0HBEhjBEUhBETnBEMBAADQBESNBEPJAAFQBERdAACmAAAaAAAkAAGUBEWdAACmBEgJBEZPAAEkBEfBBEeDBEdnAAB4AAGUAAAwAAA0AAAaBEzDBEyPBExnBEsBBEnhAADQBEpJAAFGBErNAAACAAAmBEuJAAFGBEwdAACmAAAaAAGUAACGAAEUAAAqBFjRBFaPBE5jAABUBFRDBE8JAAAgBFKhBE_BAAEKBFBNAADaBFJLBFEfAABMBFInBFHHAAAKAAASAACKAAAcBFQLBFNdAACmBFPfAABMAAD2AAAcBFZLBFUfAABMBFWdAACmBFYJAAAgAAD2AAAcBFiLBFdfAABMBFfdAACmBFhJAAAgAAD2AAAcBG_FBGWjBFnDAAByBF9BBFqhAACaBF8LBF1JBFuPAAEkBFwfAAE2BF0HBFznAAAIAACKAAAQBF3dAACmBF7fBF6NAAFuAAAiAAD2AAAcBGVLBGKJBGBPAAEkBGJNBGEfAAE2BGIHBGHnAAAIAACKAAAQAAACBGMdAACmBGQHBGPnAAAIAAGSBGUPBGTfAACGAAD2AAAQAAAcBG2PBGhDBGaJAACwBGcdAACmBGgfBGfLAAE4AAAcAAD2BGtHBGknAAAIBGsLBGndAACmBGrJBGqfAAE2AACKAAGSAAAcBG1LBGwdAACmBG0JBGzfAAE2AAGkAACuAAAcBG-LBG9fBG6JAAE2BG8dAACmAAC4AAGwAAAcBILHBICnBHPhBHEBAADQBHONBHHJAAFQBHJdAACmBHNfBHMLAAAmAAAcAAD2AAAkBHjjBHWJBHTPAAEkBHVDAAB4AAAwBHYdAACmBHiLBHhBBHcDAAB4BHgPBHffAACGAAD2AAAwAAC0AAAcBH3DBHuPBHnJAAFGBHpdAACmBHtBBHsNAAACAAAiAAC0BH2fBHxdAACmBH1JBH0LAAE2AAAcAAC4AAGwBIBfBIABBH7dAACmBH_JBH-LAAE2AAAcAAFSAAA2AAGyBIKLBIJfBIGJAAE2BIIdAACmAAGSAACKAAAcAAAqBL0XBLrnBJqRBI5PBISjAABUBIkDBIVHAAAKBIbhBIYBAAEKBIaNAADaAAASBIdfAABGBIfLAAAoBIjBBIiNAAACAAAmAACEBImfAABGBI2HBItNBIqhAADaBIsBAADwAAA2BIxdBIwJAACiAACkBI1BBI0hAADQAAEyAAEsBI4LAAAoAADABI7fAABGBJPNBI-hAADaBJALAAAoBJIHBJHjBJEDAAB4BJGBAADwAACSAACGBJODBJNBBJMjAADuAACGAACEAAAQBJdHBJUdBJTJAACiAACkBJchBJXBAADQBJbjBJaDAAB4AAACAAGuAAEyBJpDBJidBJhJAACiAACkBJohBJnjBJmBAAA2AAASAAGuAAEyAAAQBK0FBJtHAAAIBJvfAABGBKJDBJyjAABuBJ6LBJ1PAADmBJ5dBJ4JAAEuAACkAAGuBKIdBKBBBKAPBJ_JAAEwAACkAACGBKHhBKGJBKFNAAAiAAASAACkAACEAABEBKfLBKWBBKVPBKOjAAESBKQNAAAuBKUdBKTJAAEuAACkAAGaAAAQBKeNBKZhAAEaBKddBKcJAAEuAACkAABYAAASBKzjBKqBBKpPBKkNAAEIBKodBKnJAAC4AACkAABEAAAQBKyhBKxPBKwJBKvNAADOAAASAACkAAAQAACEAADABLqHBK3fAABGBLDhBK6BAADQBLCNBK9LAAEaBLBdBLAJAAAiAACkAABEAAAkBLbdBLILBLHJAAEuAACkBLSjBLLDAAB4BLRBBLQJBLPPAAC4AAAwAACkAAA0BLaDBLZPBLYBBLXJAAFEAACkAAA0AACGAAEUBLjjBLiLBLhBBLgNAAEiAAEyAABIAABEBLpBBLoNBLnLAAEiAABEAAEyAABIAAAqBLzdBLyJBLvLAAEuBLxfAABGAAGUAACkAAF0BOKLBNJfBL4RAABMBMgFBMTjBL8DAAByBMSJBL_dAAAaBMJNBMCBAAFuBMEhAAAmBMIHBMHnAAAIAAF0AABYBMNBBMMhAACaAAEyBMRHBMQPAACGAAACAAASAACkBMXdBMWJAAAaAACkBMfPBMaDAAE4BMeHBMdnAAAIAAF0AAGaAAGuBNIJBMjdAAAaBM5jBMwhBMnNAAAmBMvBBMqDAAA2BMuHBMtnAADQAAF0AAAqAAAkBM4BBMzPAACGBM3DBM2NAADyAAEyAAAwAABIBNHDBNGPBNBBBM-hAACSBNANAAACAAEyBNFhBNENAAAmAAAkAABIAAGuAAA4AACkBOJJBOIdBNtjBNORAACiBNeFBNRDAAByBNTPAAC4BNZBBNYHBNXnAAAIAACKAAAQBNdHBNcnAAAIAACKAAAQBNgPAAC4BNsDBNnBBNmHBNlnAAB4AACKAAAqBNrHBNqnAAB4AACKAAAqAAAwBOHPBN-DBNxRAACiBNzFAAEwBN5BBN4HBN3nAAFEAACKAAAqBN9HBN8nAAFEAACKAAAqBOGHBOBRAACiBOFFBOEnAAAIAACKAAGyAAGkAAGwAAAeAACkAAAcBVfRBRuLBQJJBOQdAACiBOSfAABMBPQFBO1jBOehBOXBAACaBOZDAAByBObPAABUBOdNAADaAAACBOwnBOhHAAAIBOpNBOkBAAAkBOmDAAByBOoPAABUAAAQBOvVBOsDAAByBOuPAABUAAAQAADsBO0VBOzXAAAUAACIAAF0BPLnBO4HAAAIBPGDBO7PAAAwBPBhBO-BAACaBPANAADaAAASBPFNBPEBAAAkAADUAADOBPKXBPJVAAAUAAGaAACQBPPXBPOVAAAUAAF0AACIBPiVBPTXAAAUBPhnBPgHBPbBBPYhAADQBPaNAADwAAEGBPfNBPehAADaAAC8AACWAAAAAACIBP4hBPtjBPsnBPrHBPoBAADQBPqNAADaAACWAAAAAAF0BP3DBP2nBPzBBPyHAADQAAAABP1NAADaAACWAAF0AABABQIBBQHNBQCjBQBnBP-DAADuBQAHAADwAAAAAAF0BQGDBQFPAAACAAGuAABAAADsAABCBRtVBQMfAABMBRAXBQPdAADeBQxFBQijBQTDAAByBQVPAABUBQbBBQYhAACaBQaNAAAkAAAiBQhHBQgNBQfhAADaAADkAAACAAAQBQwPBQlDAAAwBQvHBQqBBQpnAAAIAAGSBQuNBQthAADaAAA2AAD-AACuAAC4BQ_HBQ-nBQ5BBQ2hAADQBQ4NAADwAAAiBQ9NBQ8hAADaAACYAACWAAGSAAAABRsnBRZHBRShBRFBAADQBRLPBRIFAAAIBRKNAADaAACWBRRjBRODAAB4BRQFAAAIAABwAAGwBRUFAAAIBRYBBRXNAADwAAEGAAC8BRnDBRmFBRhNBRePAAAwBRgjAAByAAGwBRlhBRkBAACaAAASAAEGAAAABRrjBRqPAABUAAAQAACQAACIAACgBVeXBTrJBRydAACiBSmVBR1fAACeBSXFBSIjBR5DAAByBR7PAABUBSBBBR-hAACaBSANAAAkAAAmBSHHBSGNBSFhAADaAACSAAACAAAQBSWPBSLDAAAwBSVHBSQBBSPnAAAIAAGUBSUNBSThAADaAAA2AADyAADAAACGBSlHBSknBSfBBSchAADQBSeNAADwAAAmBSjNBSihAADaAACcAACWAAGUAAAABTQhBS9jBS0FBSrBAACaBStDAAByBSvPAABUBSzfBSyNAADaAAACAAA-BS2PAABUBS8DBS5BAAA2BS7NAADaAACWAABwBTHDBTGPBTBBAAEKBTDFAAAwBTFNAADaAACWAAGuBTPHBTOnBTLBAADQBTNNAADaAAEsAAF0AAGaBTqNBThBBTajBTVFAAAkBTXDAADuBTZPAABUAABwBTgPBTdDAAACBTfFAAAkAABAAAGuBTpHBTofBTnFBTmnAAAIAAF0AABCAAA-AABYAADsBVdVBU0FBULjBTwDAAByBTyPAABUBT8BBT1hAACaBT3NAAAkBT7dBT6fAAAeAAAmAAAiBUKHBUFdBUAfAAAeBUENBUDhAADaAACSAAACBUJhBUInAAAIAAGSAADkAAAQBUvPBUODAAAwBUkHBUXBBUSnAAAIBUWdBUVfAAAeAAGUAAGSBUfdBUafAAAeBUeNBUdhAADaAAA2AADyBUjNBUinAAAIAAGSAAD-BUqBBUpdBUofAAAeAADAAACuBUuhBUtNAADaAAASAAA2BUzdBUyfAAAeAACGAAC4BVcHBVXnBVGBBU5hAADQBU7NAADwBVBPBVAdBU_fAAAeAAAmAAAiBVFdBVEfAAAeAAAmAAAiBVWNBVJhAADaBVPDBVOdBVNfAAAeAACcAACYBVVPBVUdBVTfAAAeAACcAACYAABwAACWBVbdBVafAAAeAAGUAAGSAAAAAACgAAAWAABgCE2bBpxTBc4ZBVlRAABgBZXLBVoXAAAWBXcJBVrVAACgBWVFBVuHAAAABV0nBVxdAAGSBVzfAAGUAAAeBWGBBV3NAACWBWFhBWADBV7PAABwBV9dAACYBV_fAACcAAAeBWCdAACYBWEfAACcAAAeAADaBWUhBWTNBWOPBWLdAAAiBWNfAAAmAAAeBWQdAAAiBWSfAAAmAAAeAADwAADQBW_jBWcPBWZdAAC4BWbfAACGAAAeBW-DBWpHBWkBBWhhAAA2BWjNAAASAADaBWmdAACuBWofAADAAAAeBW3BBWwdBWtNAAD-BWvnAAGSAAAIBW2fBWzNAADyBW1hAAA2AADaAAAeBW9nBW6dAAGSBW8fAAGUAAAeAAAIAAAwBXbDBXaPBXRBBXEHAAAQBXKdBXHhAADkBXJnAAGSAAAIBXQfBXNNAAACBXPhAACSAADaAAAeBXZhBXYNBXVdAAAiBXXfAAAmAAAeAAAkAACaAABUAAByBZWdBYjVBX6hBXhNAADsBXrBBXkHAABYBXmfAAA-BXoFAABCBXqnAAF0AAAIBXzjBXuPAAGuBXyDBXxFAABAAAAkAAACBX5FBX4DBX3PAABwAABUAADuAAAkBYOjBYFDBX-HAAGaBYAnAAF0BYEBBYDNAAEsAADaAADQBYHPAAGuBYNBBYMFBYLNAACWAADaAAAwAAEKBYYFBYXPBYSDAABwBYWBBYVNAACWAADaAAA2AABUBYiBBYhDBYgPBYdfAAA-BYfNAAACAADaAABUAAByAACaBZVfBY0FBYnHAAAABYpnAAGUBYvBBYsNAACWBYuhAACcAADaBYzhBYyNAAAmAADwAADQBZEjBY3PAACGBZDDBY6HAADABZABBY9NAADyBY_hAAA2AADaBZCnAAGUAAAIAAAwBZUDBZTPBZOBBZJHAAAQBZLNAAACBZNhAACSAADaBZShBZRNAAAmAAAkAACaAABUAAByAACeAACiBa9JBZaVAACgBa8fBaJXBZenAACIBZyHBZlDBZijAACQBZkPAAAQAABUBZnFAAAABZtNBZqhAAEGBZsBAAASAACaBZxPBZwjAAGwAAByAAAwBZ6hBZ5FBZ2BAAC8BZ4NAAEGAADwAAAIBaIBBaDPBZ-jAAGwBaCDBaBFAABwAAAIAAB4BaHFBaGNAACWAADaAAAIAADQBa7dBaaFBaNHAAAABaPnAAGSBaVBBaSNAACWBaUhAACYAADaBaZhBaYNAAAiAADwAADQBaqjBadPAAC4BapDBagHAACuBamBBajNAAD-BalhAAA2AADaBaonAAGSAAAIAAAwBa6DBa5PBa0BBavHAAAQBaxNAAACBazhAADkAADaBa4hBa3NAAAiAAAkAACaAABUAAByAADeAABMBc3dBc2fBb5FBboVBbThBbEBAABCBbGNAADsBbMjBbJDAABABbLPAAGuAAACBbOnAAF0BbSDBbRHAAAAAADwAADuBbfjBbWDAABABbYnAAF0BbcBBbbNAACWAADaBbeHAAAAAADQBbhnAAF0BbjHAAAABbnBBbmNAACWAADaAADQBb4XBbrnAACIBbtHAAAABbzBBbwNAACWBbyhAAC8AADaBb3hBb2NAAEGAADwAADQAAAUBcVjBcAnBb9XAACIBb_VAAF0AAAUBcUHBcHDBcEXAACQBcGVAAGaAAAUBcTPBcOhBcLNAADOBcNBAADUAAAkBcSBBcRNAAASAADaAACaAAAwAAAIBcthBccnBcZVAAF0BcbXAACIAAAUBcsHBclNBcgVAADsBckDBcjPAAAQAABUAAByBcrBBcqDBcpPAAAQAABUAAByAAAkAAAIBc1BBc0DBczPBcyNAAACAADaAABUAAByAACaAABMAACiBi4VBfRXBc8LAAAcBd-fBc_JAACkBdBdAAAeBddjBdEPAAGwBdODBdHHAAGkBdNRBdKFAAGyBdMnAACKAAAIAACiBdcRBdbFBdWBBdTHAAAqBdVnAACKAAFEBdYHAAAqBdanAACKAAFEAAEwAACiBd9RBduFBdtPBdiDAAAwBdoBBdlHAAAqBdnnAACKAAB4BdqHAAAqBdsnAACKAAB4AAC4Bd8DBd7PBd2BBdzHAAAQBd1nAACKAAAIBd4HAAAQBd6nAACKAAAIAAC4AAByAACiBfQRBepFBeCJAACkBeodBeTjBeGDAAA4BeIPAAGuBeOBBeLhAABIBeNNAAAkAAAmBeShBeRNAAEyAAACAACSBedhBeWBAABIBecPBeZDAAAwBebNAAEyAADyAACGBenNBegBAAAkBemDBejHAAAqBelnAAF0AADQAAA2AAAmAAAaBe3jBe0dBetPAAGuBezDBewHAAGaBeynAAF0AAAIAAE4Be2JAACkAAAaBfPDBe6JAACkBfOdBfFNBfCBBe_HAAASBfBPAAACAACGBfEhAAEyAACaBfNBBfMhBfJHAABYBfLnAAF0AAAIAAAmAAFuAAAaAAByAABMBfbnBfUdAAF0BfWJAACkBfaLBfZfAAGUAABGAAEuBhdRBgUFBffHAAAqBgTfBgIhBfxdBfqjBflBAABIBfnNAAEyBfpLAABEAAEiBfsLAABEBfuBAABIBfwNAAEyAAEiBgFLBf8jBf1DAAEUBf3PAACGBf5BAAA0Bf7JAACkAAFEBgEDBf_BAAA0BgBJAACkBgDPAAAwAAC4AAB4BgHJAACkAAEuBgSBBgLNAAAkBgRLBgOdAABEBgQJAACkAAAiAAEaAADQAABGBhcHBhbfBhCDBgtLBgajAADABgkBBgdhAACEBgfPAAAQBghJAACkBgjNAAASAADOBgmPAAAQBgsNBgpdAABEBgrJAACkAAC4AAEIBg3BBgwNAAASBg2hBgzdAABYBg1JAACkAAEuAAEaBg5PAAAQBhBjBhANBg9dAAGaBg_JAACkAAEuAAAuAAESBhajBhTLBhGdAABEBhOBBhJhAACEBhLJAACkBhNNAAASAAAiBhQPAACGBhSJAACkAAEwBhZPBhWdAAGuBhYJAACkAAEuAADmAABuAABGAAAIBiPPBiOfBh7NBhuHBhjDAAAQBhrdBhmhAAEyBhojAAGuBhqBAAASAAA2BhtJAACkAACiBh4dBhxhAAEyBh3BBh0jAAGuBh2DAAACAAB4AADQBh6JAACkAACiBiNhBiMLBiFHBiADAAAQBiCBAACEBiEjAACGAADuBiHjAACGBiLDBiKBAACSAADwAAB4AAAoAADaAABGBi3jBimDBilfBiWHBiVLAADAAAAoBigNBiddBiaBAAEsBichAAEyAADQBifJAACkAACiBikhBijBAAA2AADwAADaAABGBi2HBixhBiwfBivLBisBAACEBiuNAAAmAAACAAAoAABGBi1BBi0NAAASAADaAAEKAAAKAABUBmQXBljRBkIFBi9HAAAqBjHnBjALAAAcBjCfAACKBjGJBjFdAAGSAACmAAE2Bj7hBjojBjVDBjMfAAGyBjOBAAA2BjUdBjRJAAFSBjTLAAAcAAE2AACmBjfPBjYfAAGwBjedBjbJAAC4BjdLAAAcAAE2AACmBjnJBjmdBjjBAAC0BjlNAAAiAAACAACmAAFGBj2JBj1dBjsLAAAcBjuBAAC0Bj0DBjxPAAAwBjzfAAD2AACGAAB4AACmBj6PBj5DAAAwAAB4AAEkBkHBBj-NAAAkBkGJBkFdBkCfAAD2BkELAAAcAAAmAACmAAFQAADQBkyjBkTPBkMLAAAcBkOfAAGwBkSJBkRdAAC4AACmAAE2BkpDBkeHBkXLAAAcBkddBkaJAACuBkcfAAGkAAE2AACmBkonBkhLAAAcBkndBkkJAAGSBkmfAACKAAE2AACmAAAIBkxJBkwdBktfAAD2BkvLAAAcAAE4AACmAACwBliDBlNBBk2LAAAcBlCJBlBdBk-HBk7PAAAQBk9fAAD2AACGBlAnAAGSAAAIAACmBlMPBlFNAAACBlLfBlIHAAAQBlKnAACKAAAIAAE2AAEkBlhhBlQLAAAcBlYJBlXdBlUfAAD2BlWNAAAiAAFuAACmBlgPBlffBlcHAAAQBlenAACKAAAIAAE2AAEkAACaAAByBltPBlmLAAAcBlsfBlrdBlqJAAD2AAAgAACmAABMBmPjBl4DBlxLAAAcBl3fBl2dBl1JAAD2AAAgAACmAABMBmOJBmBhBl8LAAAcBmAdBl_fAAD2AABMAACmBmNBBmMNBmFLAAAcBmLfBmInAACKBmKHAAASAAAKAABMAADaAAEKAAAgAABUBpORBnrFBnqfBnDLBmWHAAAqBmqjBmZDAAEUBmbPAACGBmdnAAGUBmjBBmiJBmhdAAAaAACmAAFGBmphBmoJBmnNAAAmAAACAAFGAADQBm4hBm3dBmuJAAAaBm2PBmxBAAA0BmzDAAAwBm1nAAGUAAB4AAEkAACmBm6nAAGUBnCBBm9NAAAkBnBJBnAdAAAaAACmAAFQAADQBnpdBnoJBnHHAAAqBnZjBnShBnLDAAFSBnNPAAC4BnPBAAC0BnRNAAAiAAACBnUnAAGSBnYBBnXNAAAkAAEaAADQBnhhBncBAAC0BnenAAGSBngNAAAiAAEiBnjnAAGSBnnBBnmNAAAkAAEaAADQAAAUAACmAABGBpNfBooLBoNjBn-hBnxPAACGBn5DBn0HAADABn2NAAAmBn4nAAGUAAAIBn9JBn8dAAAaAACmAACwBoMdBoBJAAAaBoDnAAGUBoLHBoGDAADABoKNBoJBAAASAACaAAFQAAAIAACmBonDBoeBBoZPBoShAACSBoUNAAACBoYJBoXdAAAaAACmAAFQBodJBocdAAAaAACmAAEkBomhBohNAAAmBolJBokdAAAaAACmAACqAACaAAByBpMdBpLJBo6jBotPAAC4Bo5DBowHAACuBo2BBozNAAD-Bo1hAAA2AAEaBo4nAAGSAAAIAADmBpKDBpFBBpEPBo_HAAAQBpBNAAACBpDhAADkAAEaAAESBpJhBpINAAAiAAAuAACaAAByAAAUAACmAABGBpwdBpvJBpWPBpVfBpULAAAaAAAoAABGBpujBpdDBpcfBpbLAAAaAAAoAABGBpfnAAGSBpnhBpmHBplfBpkLAAAaAAAoAABGAAAKBptBBpsNBprHAAASAAAKAADaAAEKAABUAAAgAACmB9dnB02HBwvRBqaZBp3FAAAABqHDBp6PAAAEBp8jAAB4BqCNBp_hAAF8BqBBAAFyAACaBqGhBqFBAAG8AAEIAADOBqRBBqKNAAFyBqMhAAG8BqQPBqPjAACAAAByAAFoBqZjBqUPAACABqYhBqXNAAF8AAACAACaAAByBq-FBqrXBqeLAABOBqkJBqhVAAGOBqjdAAGMAACmBqmfAACKBqqdBqpVAAF0AAE2AAAaBq1VBquJAAGOBqwdAAF0Bq0LBqzfAAGQAABGAAEuBq9dBq4JAAGMBq8fBq7LAAGQAAAUAABGAACmBt2VBsVXBroDBrDjAAB4BrVBBrGhAAG8BrOPBrJJAAFIBrLdAAF0BrNNAAACAAAiBrUNBrRJAAFcBrTdAAF0AAC4AADOBrXdAAF0BrfJBraPAAFIBreNBrdhAAGCAACaAAEIBrnNBrkLBrjhAAGEAACaBrmfAACKAAAaAAEmBsAhBr1NBrsJAAGCBrudAAF0BrwLAAGEBr0PBrzfAACKAAAaAAEwBr3BAAG8Br_PBr-jBr7JAAF4Br9dAAF0AAEmAAByAAACBsUBBsDdAAF0BsLJBsGNAAFcBsKPBsJjAAF4AAByAAFoBsTPBsQLBsPjAAF2AAByBsSfAACKAAAaAAEwAACaBtFBBsuDBsZhAAG8BsbjAAB4BslPBseNAAACBskLBshdAAF0BsjJAAFIAAAiAAEaBstLBsodAAF0BssJBsrNAAFcAADOAAC4AAESBswhAAG8Bs8PBs7jBs0JAAF4Bs2dAAF0Bs6LBs5fAACGAABGAAEuAAByBtELBtDNBtAJAAFcBtCdAAF0AAEwAAFoAADmBtdDBtIjAAB4BtchBtTNBtMJAAGCBtOdAAF0BtSLBtRfAAAmAABGAAEuBtbLBtWdAAF0BtaJBtZPAAFIAAEIAAEmAAAuAACaBt1hBtqNBthJAAGCBtjdAAF0BtpLBtoPBtnfAAAmAABGAAEwAAEuBt0LBtzPBtyjBtvJAAF4BtxdAAF0AAEmAAByAAACAAAuAACaBvaXBurDBt6jAAB4BuSBBuHPBt-LAABSBuAfAACKBuGJBuDhAAG8BuFNAAACAAAmAAE2BuRJBuKhAAG8BuMfAACKBuQLBuPNAABWAADOAACGAAEkBugPBufdBuWfAACKBuYLAABSBueNBudJBuchAAAiAACaAAE2AAFuAACmBuqNBuphBuoJBulLAAGEBundAAAiAACmAAEkAACaAAEIBvBBBvAdBuvhAAG8Bu5PBu4jBuzLAAF2Bu1JAAC4Bu3fAACKAAE2AAByBu_NBu8LAABWBu-fAACKAAE4AAFoAACmBvZhBvONBvNjBvGPAADOBvMJBvJLAAGEBvLdAAAiAACmAACwAAByBvYPBvXjBvWJBvTLAAF2BvVdAAC4AACmAACqAAByAAACAACaBwudBwJJBvyhBvnjBvgBAAG8BviNAAAiBvmLBvlfAAAaAABGAAAuBvrLBvqfAAAaAABGBvxPBvuBAAG8BvwNAAAiAAAuAAESBv8jBv7fBv2LAAAaBv4DAAB4Bv6PAAC4AADmAABGBwIBBwBLBwAfAAAaAABGBwHPBwGNBwFDAAACAAByAAEaAAESAACaBwtLBwchBwTjBwOBAAG8BwSNBwRfAAAmAABGAACqBwbPBwWBAAG8BwaNBwZfAAAmAABGAACqAAEkBwsBBwrNBwkDBwhjAAB4BwjPAAACAAEkBwqPBwpfBwojAACGAAByAABGAACwAAFQAACaAAAUAACmByvjBwyDAAB4BxuhBw_VBw2dAAF0Bw-JBw5NAAGCBw7PAAF4Bw9BAAG8AAACAACiBxLXBxILBxDNAAGEBxFPAAF2BxHBAAG8AAACBxKfAACKAABMBxjJBxYdBxPPAAC4BxXFBxSZAAAABxWLBxVfAAAaAABGAAAoAAAwBxiLBxhfBxcPAACGBxeBAAG8BxgNAAAmAAACAAAeAADeBxtZBxsLBxrfBxoPAACGBxqFAAAAAAAwAACeAAAUAAAgByuNBx5XBx2LBxzBAABWBx1PAAF2AAEKBx4fAACKAABMByDVByAJBx9BAAFcBx_PAAF4AAEKByCdAAF0AACiByhJByYLByPdByIPAAC4ByOFByLZAAAAByNfAAAaAABGAAAwByXZBySFAAAAByWPByVfAACGAAAeAAAwAACmBygdBybPAAC4ByfFByeZAAAAAAAoAAAwAADeBytfBysdByrZBymFAAAAByqPBypLAACGAAAUAAAwAAAgAACiAACeAADaB01PBzYVBzBBBy0hAAG8BzANBy3JAAFcBy9XBy6LAABWBy8fAACKAABMBy_dAAF0AACiAADaBzHDBzEJAAFIBzGdAAF0AACiBzXFBzWNBzVhBzQXBzNfAACKBzPLAAGEAABMBzSJAAGCBzUdAAF0AACiAAA2AADuAAByB0GXBztZBzkBBzhLBzeNAAA6BzghAAG8AADaBzjfAACIAABMBzmFAAAABzofAACIBzsLBzrDAABSAAByAABMB0FdBz6hBz3LBzyBAAG8Bz0NAAGEBz2DAABSAADuBz5fAACKAABMB0ENBz9fAACKB0DLB0ABAABWB0CDAABSAAA2AABMAADaAACmB0mZB0JFAAAAB0RBB0QDB0NhAAG8B0PNAAACAADaAAByB0lDB0khB0dJB0cNB0XdAAAiB0bLB0afAAAmAAAeAADeAAAkB0jLB0iNB0hfAAAmAACeAAAkAAAUAACaAAByB00dB0zJB0uhB0tLB0sfAAAaAABGAAAoB0yLB0xfAAAaAABGAAAoAAAgAACmAABUB6eRB3xjB2CPB07ZAACAB1ZhB0-NAADOB1YBB1BFAAFiB1TXB1ELAAF2B1MVB1HJAAF4B1JdAAF0B1LfAACKAAAaB1SdB1PJAAC4B1RfAACKAAE2AACmB1XLB1WfAACGAABGAAEWAAASB1vXB1cLAAF2B1efAACKB1uNB1tBB1oJB1jDAAACB1lVAAF4B1ndAAC4AACmB1sVB1rdAAF0AAAaAAE2AACEAAAmB1zLB1yfAACGAABGB2BBB2ANB17JB14dAAC4B16VAAF4AACmB1_VB1-FAAAkAAEWAAAUAAEaAAEcB3wDB3VNB2eBB2HZAAF6B2XXB2KLAAGKB2QJB2NVAAGGB2PdAAD-AACmB2SfAACKB2WVB2VdAAF0AAAaAAE2B2ZFAAAkB2dLB2cfAADyAABGAAEWB3GhB2hZAAF8B2zXB2kLAAGEB2sVB2nJAAGCB2pdAAF0B2rfAACKAAAaB2ydB2vJAAAiB2xfAACKAAE2AACmB29dB22JAAAiB26LB25fAAAmAABGB28VAAF0AAAUB3BLB3AfAAAmAABGB3FVB3EJAAGCAAEuAACmB3UFB3JZAABuB3PXB3MLAAGIB3OfAACKAACEB3TLB3SfAAEUAABGAAEcAACaB3rFB3YZAABuB3iXB3bLAAGIB3dfAACKB3hhB3gBAAA2AAASAAAmB3mhB3lBAAA2AAASB3qLB3pfAAEUAABGAAEaB3vhB3uBAAA2AAASAAEYAAAQB6HhB4WNB31ZAAF8B37LB34XAAGEB36fAAAmAABGB4RPB4CJB3_VAAGCB4BdAAAiAACmB4MXB4FfAACKB4LDB4KVB4JdAAF0AAAaAAE2AADAB4QdB4PVAAF0AAAUAAEuB4VXB4UfAACKAACGAAESB6GBB5rPB5EDB4tXB4cLAAG6B4efAACKB4mJB4hVAAHCB4jdAADkB4lZAAG-AACmB4oZAAG-B4sVB4rdAAF0AAAaAAE2B45VB4wJAAHCB4yZAAG-B42LB41fAACSAABGB44dAAF0AAEuB47ZAAG-B5DdB4-JAADkB5CLB5BfAACSAABGAAAUAACmB5qFB5XfB5IXAACKB5QdB5LVAAF0B5NJAAC0B5PLAAA0AAAUB5WJB5TVAAHAB5VLAAA0AADEAACuB5hdB5aVAAF0B5gLB5dXAAG4B5fJAAC0AADGAADAB5pJB5kVAAHAB5oXB5nLAAG4AADAAAAeAACuAAByB6FFB5yXB5vfAACKB5xLAAG4AACGB54VB51dAAF0B53JAAHAAAC4B6AJB57dAAC0B5_LB5-fAAA0AAAeAABcB6ELB6DfAAA0AADIAAAUAABkAAASB6XBB6QNB6LFAAAkB6PPB6ODAAACAAByAABkB6WPB6VDB6UFAAAwAAEYAAAsAADOB6dPB6cDB6bFAAAwAACaAAA2AADUB8mjB7xhB6uXB6jfAACKB6tLB6mPAAF2B6oNAAGEB6sDB6rBAAA2AAASAAAQAABMB7MdB69JB6yPAAC4B60NAAAiB68FB67DB64ZAABuB66BAAA2AAASAAAQAAAqB6_VAAF0B7LLB7KfB7DNAAAmB7JBB7GDAAA2B7IPAACGAAAQAAASAACeAAAUB7kLB7XfB7QPAACGB7WDB7TNAAAmB7VBAAA2AAASAAAQB7jJB7iVB7bPAAF4B7hDB7eBAAA2B7gNAAGCAAASAAAQAAAeAACiB7wVB7vJB7uFB7pPAAF4B7tDB7sZAABuAAAoAAAQAAAqAACiAADeB8lBB8kNB79XB72fAACKB78LB75DAAGKB77PAAF2AAAQAABMB8LVB8EDB8BJAAGGB8DdAAF0AACiB8KPB8HJAAF4B8JdAAF0AACiAAAQB8bLB8SfB8PDAADyB8RPAACGAAAQB8aJB8ZdB8WDAAD-B8YPAAC4AAAQAAAeAACeB8jdB8iJB8fDAAD-B8hPAAC4AAAQAAAUAADeAADaAADcB9cDB9bPB9WhB8zXB8sfAACKB8yLB8vBAAG6B8xNAAGEAAASAABMB89VB86JB83BAAHCB85NAAGCAAASB88dAAF0AACiB9NLB9EfB9BBAACSB9DNAAAmAAASB9MJB9LdB9IBAADkB9KNAAAiAAASAAAeAACeB9VdB9UJB9RBAADkB9TNAAAiAAASAAAUAADeB9aBB9ZNAAACAADaAADcAABUAACCCE1RCBaHB_hZB9iFAAAAB-yLB-LJB9yDB9nPAAAEB9xjB9qXAAAoB9sVAAAgB9udAAGsB9wfAAGqAAAeAABqB9-NB91BAAFyB99hB94dAAAiB98PB97jAADOAAByAACMAACaB-KPB-JjB-CXAAAoB-EdAAC4B-GVAAAgB-IfAACGAAAeAAByAACMB-xdB-YPB-PDAAAEB-XjB-SXAAAoB-UVAAGoB-WfAACGAAC2AAByB-kNB-bXAAAoB-jjB-iDB-ffAAGqB-hVAAGaAAC2AACMAABqB-wjB-vDB-ofAAGqB-uhB-rVAAGaB-tXAAAoAAC2AADKAACMAABqAACoB_gfB_LJB_ADB-3PAAAEB-_jB-6XAACQB-8VAAAgB--dAAGsAADCAABqB_KPB_DVAAAgB_JjB_GdAAC4B_IXAAGmAADCAAByAACMB_fdB_WDB_TjB_QXAACQB_SVAAGaAAAUB_VPAAAEAABqB_ePB_djB_aVAAGoB_cXAAGmAAAUAAByAACMAACoAAC-CAxLCAQJB_tFB_mXAABOB_sfB_pdAAAaB_rVAAGOAACmAABGCADDB_4XB_xVAAAUB_3dB_0jAAGgB_2PAABSAABqAACmCACfB_7dAAAaCABVB_-PAAFICAAjAAGeAABqAACmAABGCAPjCAOPCAHfAACGCANXCAKdAAC4CAMVAAAUAACmAABGAACMAABuCAwdCAvVCAgXCAVFAABOCAbDCAYjAAGaCAaPAABSAABqCAfjCAePAABcAACMAABuCAufCAjFAAFwCApDCAmPAAGcCAojAAGaAABqCAtjCAsPAACGAACMAABuAABGAAGWAACoCBZfCBSJCBRXCA6FCA3VAAGOCA5dAAGYAACmCBIDCBBVCA-PAAFICBAjAAGkAABqCBHdCBEPAAGiCBGjAAGkAABqAACmCBQjCBPPCBMVAADICBOdAAC4AACmAACMAABuAAAYCBYdCBXVCBWXAAAeAAAYAAGWAACoAAC-CE0FCDJBCCQJCB_LCB8hCBhdAAC0CBjfAAA0CBvZCBqPCBnDAAAwCBpjAAFiAAB4CBsVAAAgCBuXAAAoAAAeCB7XCB2DCBzPAAAwCB1jAAA2AABqCB6PCB5jAAFiAAB4AAAQAABGCB-NAAAkAADKCCPfCCKjCCHhCCEPAAFiCCGDAAA2AAAQCCJNAAAkAADKCCOPCCNDAAAwAAB4AABqAAC-CDIdCChLCCcjCCZhCCWPAAFiCCYDAAA2AAAQCCbNAAAkAADKCCgPCCfDAAAwAAB4AABqCDHfCC0PCClNAAAkCCzhCCsZCCpjAAFiCCrDAAAwAAB4CCuDAAAwCCyVCCxXAAAeAAAYAAGWAADKCDGjCC9VCC6hCC5DAAA2AAAQCC8NAAAkAADKCDFZCDEDCDBhAAA2CDDNAAAkAADKAAAQAAGWAABqAAC-AACoCEzhCEAJCDvLCDuNCDPdAAAiCDRfAAAmCDhZCDaDCDVPAAAwCDXVAAAgCDZXAAAoAAAeCDgPCDdVAAAgCDfXAAAoAAAeAAAQCDtXCDoDCDlPAAAwCDnVAAAUAACmCDsPCDrVAAAUAACmAAAQAABGAAASCD_fCD-NCD5jCD0dAAAiCD2PAADOCD4DAAEQAAAQCD9PCD8DAAAwAAB4AABqAAASAAC-CEydCERLCEKPCEHjCEGNAADOAAASCEJDAAAwAAB4CEQDCEPjCEONAAEQAAASAABqAAAQCExfCEiPCEhNCEcVCEXZAAF-CEZDAAAwCEbXAAAeAAAYCEejAADOCEgDAAAwAAB4AAASCEwDCEpVCEoNCEnjAAEQAABqAAASCEvZCEuNCEtjAAEQAABqAAASAAGWAAAQAAC-AACoAADQAAAIAAAOChCTCTnHCPgRCE7FAAAqCJBZCE-nAAAyCHYVCGLXCFCJAAAgCFgdCFFLAAAoCFLPCFIjAAGoCFKDAAAQAAByCFVNCFOfAAAeCFUDCFRhAAF-CFTBAAASAACaAAE4CFXfAAAeCFfBCFeDCFdhCFcjAAA2AACGAAAmAAE4AAFuCF2PCFtBCFkDAAAQCFsjCFnLAAAoCFpNAAASCFrfAAGmAAAaAAByCF1NCFyjCFxhAADOAACaCF0DAAAQAAByAAEmCGKDCGBNCF6LAAAoCGAjCF9BAAASCF_hAAAsAACaAAC4CGJjCGELAAAoCGIBCGHhAAA2AAAiAAEmAAC4AAEwCHXfCGwLCGPdAAFqCGfBCGYDCGThAACECGVNAAASCGXJAAAgAAAiCGahAACECGcJAAAgCGeNAAASAAAiCGpDCGijAADACGkJAAAgCGoNCGnPAAAQAAC4AAEmCGrJAAAgCGvNCGuhAAAmAACaAAEmCHENCG7PCG0BAAASCG6hCG3jAADOCG5DAAAQAAByAACaCHDjCHCDCG_hAAAsCHBBAAASAACaAAFCAAEqCHOPCHNhCHMBCHJjAADUCHLDAAAQAAByAAEoAAEeCHWhCHVjCHUBCHTDAAA2AAFCAAEoAAEqAAEeAACKCJAdCITJCH8XCHljCHePAAC4CHgDAACuCHiLAAAoCHkfAADWAAE4CHxBCHohAAD6CHqNAAASCHsLAAAoCHwPCHvDAAAQAAByAADOCH7DCH0LAAAoCH2PAAAQCH6NCH5fAADWAACGAAEIAAByCISfCH_LAAAaCINNCIGjCIDDAACuCIFPAAC4AAFCCIMPCIJBAAASCILDAAAQAAByAAEqCIRhCIQBAAD6AAEoAAEeAACKCIvPCImNCIXBAAASCIfXCIcjCIbhAADOAACaCIeDAAAQAAByCIlfCIkhCIjLAAAmAAAUAACaAACKCIuhCItBCIqjAADUCIsDAAAQAAByAAFsAAFeCI_jCI4NCI3DCI0BAAASCI2hAAAsAACaAAFACI-hCI9BCI8DAAA2AAFAAAFsAAFeAAE0AADYCNPVCMGXCKlDCJ8jCJfBCJIhAAA2CJSJCJLdAACuCJNfAADGCJPNAAASCJRLAAAUAAAmCJYLCJVNAAASCJXdAADEAAAiCJaNAAASCJedCJdfAAAeAAAmAAAiCJrJCJidAACuCJkfAADGCJqhCJnNAAAsCJpLAAAUAAFuAACaCJzLCJudAADECJyNCJxhAAAsAACaAAEmCJ3NCJ2hAAAsAACaCJ7dCJ6fAAAeAAFuAAEmCKSBCJ_PAAAQCKPhCKGJCKDfAAD4CKFLAAAUAACGCKKLCKJdAAB2AAC4CKOdCKNfAAAeAACGAAC4CKRNAAASAADOCKUPAAAQCKkNCKjhCKcJCKZLAAAUCKbfAAECAACGCKidCKfLAABaCKhfAAAeAACGAAC4AACaAAEICLXBCK6hCK5jCKqPAADUCKwJCKtfAAD4CKvLAAAUAAE4CK0LCKzdAAB2AAEwCK4dCK3fAAAeAAE4AAEwAAByCLWjCLTPCLGJCK_LAAAUCLBdAAC4CLDNAAASCLFfAADIAAAmCLMLCLJdAABcCLLNAAASAAAiCLONAAASCLSdCLRfAAAeAAAmAAAiCLVNAAASAAFoAAByCMFjCL0PCLlJCLcdAAC4CLefAADICLgLAAAUCLkNCLjhAADOAACaAAFuCLvdCLoLAABcCLqfAAAeCLuNCLthAADOAACaAAFuCLzNCLyhAADOAACaAAEmCMENCMDhCL8JCL5LAAAUCL7fAAECAAE4CMCdCL_LAABaCMBfAAAeAAE4AAEwAACaAAACAAByCNOfCMrLCMYjCMLDAADACMNPAACGCMTBCMQhAACECMSNAAASAAFoCMXNCMWhAAAmAACaAAACCMiBCMbhAACECMhDCMeNAAASCMgPAAAQAADOAAByCMqDCMlPAAAQCMpNCMohAAAmAACaAAEIAAByCM_PCM2NCMvDAAAQCM1jCMyhAADOCM0BAAASAACaAAByCM-hCM9BCM6jAADUCM8DAAAQAAByAAAuAAEaCNNjCNMDCNHNCNEBAAASCNGhAAAsAACaCNLhCNKBAAA2AAAuAAEaAADmAAESAABGCPfdCOeJCNzjCNUDAACuCNWPAAC4CNmLCNZfAAAaCNlXCNgBCNdhAAD6CNfNAAASAAFoCNkNCNjhAAAiAACaAAACAABGCNyXCNtBCNqhAAD6CNsNAAASAAFoCNxNCNwhAAAiAACaAAACAADmCOHBCN2hAAD6CN-XCN9DCN6NAAASCN8PAAAQAADOAAByCOCLCOBfAAAaAABGCOGPCOFNAAASAAEaAAESCORXCOQDCOLPAAAQCOPNCOOhAAAiAACaAAEIAAByCOVLCOUfAAAaAABGCOdPCOcNCObfCOaDAAAQAAByAABGAAAuAAESCPGPCO1NCOqfCOnjCOkhAADOCOmBAAASAACaCOpDAAAQAAByCO0XCOtDAAAQCOzjCOwBAAASCOyhAADOAACaAAByAABGCPFhCPEBCO9fCO6jAADUCO8DAAAQAAByCPDXCPAjAADUCPCDAAAQAAByAABGAACqAAFQCPejCPdDCPYNCPRfCPMLAADACPOBAAASCPQhAAAsAACaCPXXCPUBAAASCPWhAAAsAACaAABGCPchCPbBAAA2AACqAAFQAACwAAEkAACmCSOLCQ7JCQUjCP3dCPmDAACuCPoPAAC4CPyhCPrfAAAaCPxXCPuBAAD6CPwNAAAiAAACAACUCP2BCP1NAAASAADaAAEKCQPfCQEhCP7BAACECQDVCP-DAADACQAPAACGCQCNAAAmAAACAADYCQOVCQHDAADACQJPAACGCQNBCQMNAAASAADaAAEKAADYCQTXCQSVAAAUAADYAACUCQyhCQjdCQYBAAD6CQafAAAaCQiXCQdNAAAiCQhDCQgPAAAQAABUAADuAACUCQxVCQmXAAAUCQwfCQpBAACECQvPCQsDAAAQCQuNAAAmAADuAABUAACUAADYCQ6PCQ1DAAAQCQ5NCQ4BAAASAAA2AADaAABUCSNVCRujCRVhCRIfCRBBAACECRDDAADACRFPAACGCRHNAAAmAAACCRUXCRTdCRMBAAB2CRODAADECRQPAABcCRSNAABaAAACAACiAACUCRdDCRYfAADACRcXCRbdAADEAACiAACUCRpPCRgfAACGCRoXCRnNCRkBAAASCRmdAABcAACiAADaAACUCRtBCRsNAAASAADaAAEKCSMPCR7BCR4hCRzfAACECR3XCR2dAAB2AACiAACUCR6NAAASAADaCR9DAAAQCSLNCSKFCSFXCSEdCSDhAABaAAA2AACiCSJfCSIhAAAmAAA2AACUAAByAADuAABUAAEACTmXCTfJCTAjCSphCScdCSVBAAD6CSXDAACuCSZPAAC4CSbNAAAiAAACCSoVCSnfCSgBAAD4CSiDAADGCSkPAADICSmNAAECAAACAABMAADYCSzdCSsDAACuCSuPAAC4CSyBCSxNAAASAADaAAEKCS_VCS-fCS3DAADGCS5PAADICS9BCS8NAAASAADaAAEKAABMAADYCTePCTDDAAAQCTPBCTMhCTHdAAD6CTLVCTKfAAD4AABMAADYCTONAAASAADaCTdNCTcFCTVdCTUhAAAiAAA2CTbVCTafCTZhAAECAAA2AABMAADYAAByAADuAABUCTlVCTkfCTjdAAAeAACiAABMAAEAAABiCc9RCV-nCTrZAAAyCV9FCU2jCTvDAAB0CTxPAABqCUXJCT8LCT1dAAGSCT7VCT4fAAGUCT6XAAAUAABGAACmCUKNCT_dAAGSCUJVCUIfCUDBAAAkCUHXCUGhAAECAAEEAABSAAE6AACmCUWXCUNdAAGSCUVVCUUBCUTfCUShAAFgAAFkAAE6AAACAACmAABSCU1VCUgfCUbLAAGUCUfXCUedAAAeAAE8AABSCU0XCUrBCUqLCUlNAAAkCUpdCUohAABQAAFkAAE8AAE6CUzNCUyLCUxdCUwhAABaAAEEAAE8AAE6AAACAABGAAE-CV8DCU5PAAAwCVZLCVEJCU9dAAGSCVDVCVAfAAGUCVCXAAAUAABGAACmCVYVCVHfAAGUCVXXCVQNCVLBAAAkCVPdCVOhAABaAAEEAAC4CVWBCVVdCVUhAABQAADOAAC4AAEOAABGAAEkCV7XCVuJCVddAAGSCVtVCVmNCVhBAAAkCVlfCVkhAAECAAEEAACGCVsBCVrfCVqhAAFgAADOAACGAAEOAACmCV6VCV1NCV0dCVzfAAAeAACGAAC4CV5dCV4fAAAeAACGAAC4AAEkAAESAAB-AAAACZaBCXpDCXoFCXNVCW4XCWhhCWSdCWHJAAC0CWJLAABQCWLjAAA2CWNNAAAkCWPfAAAeCWRPAAAwAACGCWUPAAAwCWafCWXJAAFgCWZjAAA2AAC4CWcjAAA2CWgJCWfLAAAUAACGAAC4CWjNAAAkCWtJCWmLAAAUCWoPAAAwCWsfCWrjAAEMAADOAAAmCW3dCW0LCWxjAAFUCWzPAAAwAADOCW2fAAAeAAAmAAAiCXMfCXDLCW8hAAA0CW-jAAEUCXANAAAkCXCPAAAwAADOCXFPAAAwCXLjCXINAAAkCXKhAAA2AAEeAAEqAACKCXndCXeJCXRhAAC0CXTNAAAkCXZXCXWPAAAwCXYjAAFSAADOCXdLCXcfAAAaAACKAAEeCXgPAAAwCXmjCXjNAAAkCXlhAAA2AAFeAAE0AADYAAAICZZjCYaPCYZFCXuhAAFiCYSXCYLVCX6ZCXzdAAGoCX1JAAAgCX3LAAAoCX5NAAAkAAAiCYCJCX9LAAAUCX_fAADICYBNAAAkAAAmCYENAAAkCYKdCYHLAABcCYJfAAAeAAAmAAAiCYRdCYOJAAC4CYQNAAAkAAFeAADYCYYfCYVNAAAkCYXLAACGAAEeAACKAAAICY-JCYvXCYuFCYnVCYgLAAAUCYmfCYjhAAFgCYlNAAAkAAFkAAE6CYtdCYqhAAC0CYsNAAAkAAFkAADYAAAICY9fCY8FCY7LCY0dAAAaCY6VCY3NAAAkCY5hAAA0AAFkAADYAABSAAAIAACKCZYVCZXdCZMXCZLFCZILCZFhAABQCZHNAAAkAAFkCZKfAAAeAAE6AAAICZWfCZVFCZULCZRhAAA0CZTNAAAkAAFkAABSAAAIAACKAAE8AAFIAAB4Cc8hCbRNCagjCaBdCZyfCZhJAAAiCZjPAADOCZtVCZmLAAAmCZsFCZpDAAEQCZrXAAAeAABSAAAICZxDCZwFAAEQAAAIAAFICaAXCZ_FCZ2DAAEQCZ4PAADOCZ6JAAAiCZ-VCZ9LAABaAAE6AAFIAAAIAACKCafVCaQfCaFPAADOCaPFCaIDAAEQCaOJCaLLAAAmCaNXAAECAABSAAE8AAAICaeXCadFCaUDAAEQCaaJCaXLAAAUCaZPAADOAAE6CacPAADOAAE8AAAIAACKAADYCbQDCbHVCa-XCavdCamZAAF-CauFCapLAABaCarfAAAeCatPAAAwAACGAAAACa5JCa4FCazLAAAUCa1PAAAwCa3fAAECAACGAAAICa9FCa8PAAAwAAC4AAAICbGfCbBLAAAmCbFPCbEFAAAwAAAIAAEqAACKCbPdCbKJAAAiCbOPCbNFAAAwAAAIAAE0AADYAAB4CcPXCb8VCb7FCbqDCbfJCbYLAAAUCbaPAAAwCbefCbdjAAEMAAEOAAFaCbpdCbmLCbjjAAFUCblPAAAwAAEOCbofAAAeAAFaAAFYCb6jCb5PCbydCbvfAAAeCbxLAABcAAFaCb4JCb1LAAAUCb3fAADIAAFaAAFYAAACAAB4AAAICcOJCcNdCcGjCcFFCcCPAAC4CcEDAAFSAAACAAAICcMDCcLFCcKPAAAwAAEOAAAIAAB4AADYAAFcCc7LCc6fCcpJCcejCcVdAAAaCcdVCccFCcZDAAEUCcbPAACGAAACAAAIAADYCcoDCcnFCcidAAAaCcmVCclPAAAwAAEOAADYAAAIAAB4Cc5VCcyjCcxFCcuDAAEUCcwPAACGAAACAAAICc4DCc3FCc2PAAAwAAEOAAAIAAB4AAFcAACKAABWAADQCfXPCemBCeDLCdoJCdLjCdEdAAC4CdGfAACGCdKXCdJVAAAUAADYAACUCdnDCdcfCdPdAAAaCdbVCdShAACSCdYZCdVnAAGUCdXFAACwAAAICdaNAAACAADaAADYCdmXCdfVAAAUCdldCdiNAAACCdkhAADkAADaAADYAACUAAB-CeCVCdxjCdsfAACGCdwXCdvdAABcAACiAACUCeBDCd4fCd1hAACSCd3NAAACAADaCeAXCd7NAAACCd_dCd-hAABeAADaAACiAACUAAB-AAEACelXCeYVCeXfCeMjCeJJAADICeLdAAAeAACiCeWDCeTJCeQhAAD0CeSNAAACAADaCeVdAAAeAACiAAB-AABMCekdCejJCecjAAC4CeiDCefhAADkCehNAAACAADaAAB-AAEAAADYAABiCfWNCfVhCe8fCerLAAAmCezJCeudAAAiCeyVCexXAAECAABiAADYCe7VCe6XCe3jAADOCe5dAAAeAACiAABiAAEACfUXCfJdCfAjAADOCfCJAAAiCfIDCfHVCfGLAABaAABMAAEAAAB-CfTVCfMjAADOCfSDCfRJCfQLAAAUAABMAACiAAB-AADYAACUAAEEAAA8ChBDCgYBCgXjCgAVCf3XCfsJCffLAAAUCfrfCfiNAAD8CfoZCflnAACICfnhAAA2AADaCfqhAAA2AADaAABMCf2dCfvfAAAeCf1LCfyNAAFOCf0hAAA2AADaAABMAACiCf_LCf-fCf7NAADyCf9hAAA2AADaAACUAABiCgWJCgVdCgOLCgFfAAAaCgHnAAGSCgNXCgKNAAD-CgMhAAA2AADaAACKCgUXCgRhAAA2CgTNAAD-AADaAABiAADYAAEAAABUChANCg_hCguJCglLCgefAAAmCgkXCghdAAAiCgjVAAAUAADYAACUCgtXCgodAAAiCgsVCgrfAAECAABMAADYAABiCg-VCg3LCgyfAAAmCg2XCg1dAABaAACiAACUCg9XCg8fCg7dAAAeAACiAABMAABiAAEAAAEEAAA8AAAGCq-RCnzLCkgJCi9jCiChChndChKfAAAaChSZChNPAAC4ChPNAAAiChRXAAAoAACUChmXChdFChWBAAC0ChYDAAFSChaPAAC4ChcNAAAiAAACChfPAAC4ChlDChiNAAAiChkBAAA2AACWAABwAABGCiBVCh8fChrPAACGChzFChuBAAA0ChwDAAEUChyNAAAmAAACCh1ZAAAgCh7DCh4NAAAmCh6BAAA2AACWAABwCh-ZAAAgCiAXAAAUAABGAADYCicdCiFfAAAaCibXCiQFCiJDAAFSCiLPAAC4CiPBCiONAAAkAADMAADSCiSPAAC4CiaNCiZBCiWDAAD-CiYZAAAoAABwAACaAADMAACUCi8VCifZAAAgCitFCiqfCijDAAEUCilPAACGCipBCioNAAAkAADMAADSCisXAAAUAABGCi7HCiwXAAAUCi6fCi5NCi2DCi1BAADyAACaCi4PAACGAABwAADMAABGAAAAAADYCkfPCjsDCjlhCjMZCjDVAAAgCjLdCjGBAADkCjIfAAAaCjKXAAAoAACUAADYCjYfCjPBAACSCjRdAAAaCjXVCjUFAAAwCjWNAAAmAACWAACmCjkXCjhdCjcBAADkCjeFAAAwCjgNAAAiAACWCjjVAAAUAACmAABGCjnFAAAwCjrBCjqNAAACAADMAACaCkeHCkHhCj6dCjxfAAAaCj5XCj4FCj1BAAC0Cj3NAAAiAAFmAAByAACUCkGVCj9XAAAUCkFfCkEFCkBBAAA0CkDNAAAmAAFmAAByAACUAADYCkdNCkcFCkTXCkMZAAAoCkOVAAAUCkSdCkRBAAAkAAA2AACmCkbfCkWdAAAaCkaVCkZBAAAkAAA2AADYAACUAAByAADMAAB-AABoCnyVCnxdCmqjCljhCk4ZCknPAAGoCkpNAAF-CkxDCksFAABACkuXAAAoCkwfAAFqAACUCk3BCk0fAAFqCk2XAAAoAACUAAACClMfClDFCk8BAAA0Ck-DAAEUClAPAACGClCNAAAmAAACClFPAACGClLDClINAAAmClKBAAA2AACWAABwCliXClXFClQBAABQClSDAAFUClUPAABcClWNAABaAAACClZPAABcClhDClcBAAA2ClgHClfNAABaAACWAAAAAABwAABGCl7ZClmPAAGoClyDClpFAABAClxBClwNCltXAAAoClvfAADyAACUAADMAACaCl6NCl5BCl2XAAAoCl4fAAFqAACUAADSAADMCmTFCmGfCl_DAAEUCmBPAACGCmFBCmENAAAkAADMAADSCmSXCmJDAAFUCmRNCmMBAAAkCmQHCmPPAABcAADSAAEEAADMAABGCmpHCmeXCmXPAABcCmdDCmcNCmbBAAFOAACaAADMAABwCmofCmnNCmkDCmjBAADyAACaCmmPAACGAABwAADMAABGAAAACnYhCnBXCmuZAAAoCm4FCmxBAABQCmzNAABaCm3PCm2DAAAwAAFmAABoCnADCm_PCm8BAABeCm-NAABaAACWAABoAAByCnXfCnMFCnFBAAA0CnHNAAAmCnLPCnKDAAAwAAFmAABoCnWPCnVDCnQZAAFqCnSBAACSCnUNAAAmAACWAAByAABoAACUCnwPCnhDCncFAAAwCngBCnfNAAACAADMAACaCnvHCnuNCntFCnofCnnBAAAkAAA2CnsXCnrBAAAkAAA2AACUAAByAADMAAB-AABoAAFKAACkCq9XCq8fCpXVComPCojJCn6ZAAAgCoMhCn9jAADICoFFCoABAAFgCoCNAAECCoEDAAAwAAFmCoLDCoIBAAD0CoKNAAECAACWAAByCoYFCoPjAADICoRDAAAwCoXHCoWNCoVBAAAkAAA2AADMAAB-CoiHCobjAADICohBCogDCofNAAACAADMAAByAACaAAAAColdAAAeAAFKCpWjCo9hCo6JCoxFCosBAAFgCouDAAEMCowNAAECAAACCozZAAAgCo5DCo2NAAECCo4BAAA2AACWAABwCo8dAAAeAAFKCpJDCpGJCpBFAAEMCpFBCpENAAD8AADMAACaCpIdAAAeAAFKCpVNCpUBCpNFAAAkCpPdAAAeCpTJCpSZAAAgAABwAAEwAADSAADMAABoCq7JCq6dCqJjCpwhCpdPAAC4CplFCpgBAAC0CpiDAAFSCpkNAAAiAAACCpnZAADWCpvDCpqBAAA2CpuHCptNAAAiAACWAAAAAABwCpyPAAC4CqADCp1FAAFSCp7HCp6NCp5BAAD-AACaAADMCp_BCp-NAAD-AADMAACaCqINCqHBCqEFAAAkCqGZAADWAABwAADSAADMCqfhCqUFCqNBAAC0CqTPCqQDAAAwCqSNAAAiAAFmAABoCqePCqdDCqYZAADWCqaBAADkCqcNAAAiAACWAAByAABoCqxHCqwPCqpFCqoNCqlDAAAwCqnBAAAkAAA2AADMCqvDCquNCqtBAAACAACaAADMAAByAABoCq5BCq4DCq3NCq2PAAACAABoAADMAAB-AAEEAADYAACkAAFMAAAcAACy"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00265
