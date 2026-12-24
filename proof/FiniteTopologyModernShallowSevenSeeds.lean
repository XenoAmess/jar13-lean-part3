module

public import FiniteTopologyModernFirstBeatCoverEntry
public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyDeepEightElevenSeedForms
import all FiniteTopologyModernFirstBeatCoverEntry

@[expose] public section

set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology DeepEightSeedForms

private def seedEntry2 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 3, 127, 127],⟨[260, 129, 257, 258, 264, 272, 288, 320, 513],[⟨1,12,true⟩, ⟨2,13,true⟩, ⟨3,14,true⟩, ⟨4,15,true⟩, ⟨5,16,true⟩, ⟨6,17,true⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨12,10,false⟩, ⟨13,10,false⟩, ⟨14,10,false⟩, ⟨15,10,false⟩, ⟨16,10,false⟩, ⟨17,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨0,19,true⟩, ⟨18,19,true⟩]⟩,⟨[516, 130, 514, 520, 528, 544, 576],[⟨2,21,true⟩, ⟨3,22,true⟩, ⟨4,23,true⟩, ⟨5,24,true⟩, ⟨6,25,true⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,20,true⟩, ⟨20,18,false⟩, ⟨21,18,false⟩, ⟨22,18,false⟩, ⟨23,18,false⟩, ⟨24,18,false⟩, ⟨18,25,true⟩]⟩⟩

private theorem smallFirst2 (ord : StrictOrder 10 (rowsForSeed 7 2)) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  let model : StrictOrder 10 seedEntry2.rows := orderCheck_sound (by decide +kernel)
  let witness := checkedLabeling ord model ![8,9,7,0,1,2,3,4,5,6]
    (by decide +kernel) (by decide +kernel)
  exact (seedEntry2.sound (by decide +kernel) model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr witness 1))

private def seedEntry3 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 7, 127, 127],⟨[264, 129, 257, 258, 260, 272, 516, 576],[⟨1,13,true⟩, ⟨3,15,true⟩, ⟨4,16,true⟩, ⟨6,26,true⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨0,12,true⟩, ⟨12,11,false⟩, ⟨13,11,false⟩, ⟨15,11,false⟩, ⟨16,11,false⟩, ⟨11,14,true⟩, ⟨14,2,false⟩, ⟨2,22,true⟩, ⟨22,19,false⟩, ⟨19,26,true⟩]⟩,⟨[520, 130, 132, 288, 320, 513, 514, 528, 544],[⟨0,20,true⟩, ⟨2,10,true⟩, ⟨3,23,true⟩, ⟨4,24,true⟩, ⟨6,18,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,21,true⟩, ⟨18,11,false⟩, ⟨11,17,true⟩, ⟨17,5,false⟩, ⟨5,25,true⟩, ⟨20,19,false⟩, ⟨21,19,false⟩, ⟨23,19,false⟩, ⟨24,19,false⟩, ⟨19,25,true⟩]⟩⟩

private theorem smallFirst3 (ord : StrictOrder 10 (rowsForSeed 7 3)) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  let model : StrictOrder 10 seedEntry3.rows := orderCheck_sound (by decide +kernel)
  let witness := checkedLabeling ord model ![8,9,7,0,1,2,3,4,5,6]
    (by decide +kernel) (by decide +kernel)
  exact (seedEntry3.sound (by decide +kernel) model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr witness 1))

private def seedEntry4 : FirstBeatCoverEntry :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 15, 127, 127],⟨[272, 129, 130, 257, 260, 320, 514, 520, 544],[⟨2,15,true⟩, ⟨3,24,true⟩, ⟨4,17,true⟩, ⟨5,26,true⟩, ⟨6,19,true⟩, ⟨15,12,false⟩, ⟨17,12,false⟩, ⟨19,12,false⟩, ⟨12,13,true⟩, ⟨13,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,22,true⟩, ⟨22,20,false⟩, ⟨24,20,false⟩, ⟨20,26,true⟩]⟩,⟨[528, 132, 136, 258, 264, 288, 513, 516, 576],[⟨0,21,true⟩, ⟨1,14,true⟩, ⟨4,25,true⟩, ⟨5,18,true⟩, ⟨6,27,true⟩, ⟨14,12,false⟩, ⟨18,12,false⟩, ⟨12,16,true⟩, ⟨16,3,false⟩, ⟨3,11,true⟩, ⟨11,7,false⟩, ⟨7,10,true⟩, ⟨10,2,false⟩, ⟨2,23,true⟩, ⟨21,20,false⟩, ⟨23,20,false⟩, ⟨25,20,false⟩, ⟨20,27,true⟩]⟩⟩

private theorem smallFirst4 (ord : StrictOrder 10 (rowsForSeed 7 4)) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  let model : StrictOrder 10 seedEntry4.rows := orderCheck_sound (by decide +kernel)
  let witness := checkedLabeling ord model ![8,9,7,0,1,2,3,4,5,6]
    (by decide +kernel) (by decide +kernel)
  exact (seedEntry4.sound (by decide +kernel) model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr witness 1))

/-- The shallow extremal seeds can never support the depth-two source profile. -/
theorem firstCover_seven_seed_below_five {r : Nat} (atLeast : 2 ≤ r) (atMost : r ≤ 4)
    (ord : StrictOrder 10 (rowsForSeed 7 r)) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  interval_cases r
  · exact smallFirst2 ord
  · exact smallFirst3 ord
  · exact smallFirst4 ord

#print axioms firstCover_seven_seed_below_five

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
