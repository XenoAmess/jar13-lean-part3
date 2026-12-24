module

public import R865MarkedCore153Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial153MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore153Part007
public import R865MarkedCore153Part008
public import R865MarkedCore153Part009

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[7, 15, 21, 38], [1, 3, 7, 8, 10, 11, 12, 27, 29, 31, 35, 38, 39, 40, 59, 61, 63, 67, 68, 75, 76, 77, 78, 79, 87, 88, 90, 91, 99, 101, 105, 108, 126, 129, 133, 135, 142, 144], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 274877907968, 294003980718280044726412317416141319313410, 196002653812186696484274878277427635687426, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 174224582248116995727991448172776554233856, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 261336873372175493591987172259164697133056, 174224582248116995727991448172776554233856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22306870281158017744701139621088884265320448, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 196002653812186696484274878277427098816512, 22350426427044564852310250648606680910151680, 294003980718280044726412317416140648224768, 196002653812186696484274878277427098816512, 0, 0, 0, 0, 0, 0, 0, 261336873372175493591987172259164026044416, 174224582248116995727991448172776017362944, 0, 261336873372175493591987172259164026044416, 174224582248116995727991448172776017362944, 0, 0, 0, 0, 0, 0, 0, 27883502780855791946258093736532397950763008, 0, 22306870281158017744701056610740552572338176, 0, 0, 0, 27937947963173411011562384976570321576413272, 0, 0, 22350426427044564852310333658955012603134024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27883502780855791946258195770085555656720384, 0, 0, 22306870281158017744701139621088884265320448, 0, 0, 0, 27937947963173411011562282943017163870455808, 0, 22350426427044564852310250648606680910151680, 0, 0, 0, 0, 0, 0, 27883502780855791946258093736532397950763008, 0, 22306870281158017744701056610740552572338176]⟩

theorem originalAddress : certificate.witnesses[73]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness073
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 73).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 73).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness073

def originalWitnessWindow073To074 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 73).take 1

theorem originalWitnessesChecked073To074 :
    (originalWitnessWindow073To074).all originalWitnessChecker = true :=
  OriginalBitwiseWitness073.archivedCoordinatePassed

#print axioms originalWitnessesChecked073To074

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[2, 3, 7, 15, 19, 26, 27], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 31, 32, 33, 35, 38, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 99, 101, 102, 104, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 2, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 128, 295147905179352826112, 0, 274877907968, 2048, 39290089137475448194732032, 33562624, 20282410831466955970055006863360, 32768, 0, 43521329506126650306330624, 33816576, 4718592, 5242880, 0, 4194304, 8388608, 38685626227668133607374848, 33554432, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 277025390592, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 340010386766614455388160, 44201350279659879216975872, 22817712183039142224877060112384, 302231454903657293678592, 39290089137475448194732032, 20282410831466955970055006863360, 65281994259189975459299328, 43521329506126650306199552, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 277341668920332941377054728177844276, 0, 188383020398716714897622079608193060, 0, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 275191733502345864312116319541526528, 0, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[74]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness074
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 74).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 74).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness074

def originalWitnessWindow074To075 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 74).take 1

theorem originalWitnessesChecked074To075 :
    (originalWitnessWindow074To075).all originalWitnessChecker = true :=
  OriginalBitwiseWitness074.archivedCoordinatePassed

#print axioms originalWitnessesChecked074To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 7, 17, 27, 31, 38], [2, 3, 4, 5, 7, 9, 10, 27, 30, 31, 32, 33, 35, 37, 38, 59, 62, 63, 64, 65, 67, 70, 75, 77, 99, 101, 105, 107, 108, 109, 110, 112, 114, 116, 117, 126, 128, 129, 130, 131, 133, 135, 142, 144], #[0, 0, 4, 8, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 0, 137438953984, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 277025390592, 275191733502345864312116319407308800, 186922686907253794627097877515599872, 0, 34359738368, 0, 137438953472, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 3062541302288446171211876641051760394240, 9223372036854775808, 4508741361702434640949665466710484844544, 3062541302288446171211876641051760394240, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 27937947963148057998025412464849187640442968, 0, 22350426427024282441478866702984957596270664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27883502780830438934232380532882708189151232, 0, 22306870281137735335078598484733458433179648, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 22350426427021747140127285293358098688245824, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116318333566976, 0, 186922686907253794627097876441858048, 0, 275191733502345864312116318333566976, 186922686907253794627097876441858048, 0, 0, 0, 0, 0, 0, 0, 0, 1446200059413988469737788825658724450304, 0, 3062541302288446171207264955033333006336, 22306870281135200033878132802558428171993088, 4508741361702434640945053780692057456640, 3062541302288446171207264955033333006336, 0, 27937947963144888871335937432197870915682384, 0, 22350426427021747140127285293358098688245824, 0, 0, 0, 0, 0, 0, 27883502780827269807731800159546177272938496, 0, 22306870281135200033878132802558428171993088]⟩

theorem originalAddress : certificate.witnesses[75]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness075
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 75).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 75).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness075

def originalWitnessWindow075To076 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 75).take 1

theorem originalWitnessesChecked075To076 :
    (originalWitnessWindow075To076).all originalWitnessChecker = true :=
  OriginalBitwiseWitness075.archivedCoordinatePassed

#print axioms originalWitnessesChecked075To076

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 7, 8, 17, 25, 26], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 27, 29, 30, 31, 35, 36, 38, 39, 41, 59, 61, 63, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 99, 100, 101, 102, 103, 104], #[0, 2, 686009916286054766750678399382326664525950, 8, 0, 0, 0, 128, 68719476992, 0, 1024, 10889035782034850378141715052325540726784, 11172320812024250596162650684828887692611584, 686009916286054766750678399382292707440640, 22350426427044564852310250648606680910151680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 609786660944032509227285492268707570778112, 277025390592, 0, 0, 0, 34359738368, 68719476736, 0, 274877906944, 609786660944032509227285492268673613692928, 0, 609786660944032509227285492268673613692928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11150542740460180895406369560567245824851968, 0, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 5575271370230090447703183627362118305579008, 11150542740460180895406367254724236611158016, 0, 22306870281158017744701056610740552572338176, 5586160406012125298081325918875196149729280, 11172320812024250596162652990671896906305536, 22350426427044564852310333658955012603133952, 5586160406012125298081325342414443846305792, 11172320812024250596162650684828887692611584, 22350426427044564852310250648606680910151680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5575271370230090447703184203822870609002496, 11150542740460180895406369560567245824851968, 22306870281158017744701139621088884265320448, 5575271370230090447703183627362118305579008, 11150542740460180895406367254724236611158016, 22306870281158017744701056610740552572338176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[76]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness076
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 76).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 76).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness076

def originalWitnessWindow076To077 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 76).take 1

theorem originalWitnessesChecked076To077 :
    (originalWitnessWindow076To077).all originalWitnessChecker = true :=
  OriginalBitwiseWitness076.archivedCoordinatePassed

#print axioms originalWitnessesChecked076To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[2, 7, 15, 18, 19, 27], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 22, 23, 24, 27, 30, 31, 32, 33, 35, 38, 59, 61, 62, 67, 68, 71, 73, 75, 76, 78, 79, 81, 82, 84, 85, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 2, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 128, 295147905179352826112, 0, 274877907968, 2048, 39290089137475448194732032, 9444732965739290435584, 0, 32768, 0, 43521329506126650306330624, 0, 4718592, 5242880, 0, 4194304, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 277025390592, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377054728177844276, 0, 188383020398716714897622079608193060, 0, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 275191733502345864312116319541526528, 0, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[77]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness077
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 77).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 77).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness077

def originalWitnessWindow077To078 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 77).take 1

theorem originalWitnessesChecked077To078 :
    (originalWitnessWindow077To078).all originalWitnessChecker = true :=
  OriginalBitwiseWitness077.archivedCoordinatePassed

#print axioms originalWitnessesChecked077To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[10, 17, 30, 37], [1, 3, 4, 6, 7, 8, 10, 43, 45, 47, 48, 50, 51, 52, 59, 61, 63, 67, 70, 75, 76, 99, 100, 105, 106, 108, 109, 111, 119, 122, 123, 125, 126, 127, 133, 134, 142, 143], #[0, 2, 0, 8, 3538995770234287018339632468715300200663128, 0, 2831197147911079784003897838017528113152072, 128, 4503599627370752, 0, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 2787641002024532676394703800151399775338496, 3484550587916667953035443262230534280970240, 0, 2787641002024532676394703800151399775338496, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11150542740460180895406369560567245824851968, 0, 1189814992754266079232, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 16758481218036375894243978909547093056034818, 11172320812024250596162652990671896906305538, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16725814110690271343109553764390116433854464, 11150542740460180895406369560567245824851968, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 11172320812024250596162650684828887692611584, 0, 2831197147911079784003897836750890717954048, 3538995770234287018339632467158391735732224, 0, 2831197147911079784003897836750890717954048, 0, 0, 0, 0, 0, 0, 0, 3484550587916667953035443260673625816039424, 0, 0, 2787641002024532676394703798884762380140544, 3484550587916667953035443260673625816039424, 0, 2787641002024532676394703798884762380140544, 16725814110690271343109550882086354916737024, 11150542740460180895406367254724236611158016, 0, 0, 0, 0, 0, 16758481218036375894243976027243331538917376, 11172320812024250596162650684828887692611584, 0, 0, 0, 0, 0, 0, 0, 16725814110690271343109550882086354916737024, 11150542740460180895406367254724236611158016, 0]⟩

theorem originalAddress : certificate.witnesses[78]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness078
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 78).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 78).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness078

def originalWitnessWindow078To079 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 78).take 1

theorem originalWitnessesChecked078To079 :
    (originalWitnessWindow078To079).all originalWitnessChecker = true :=
  OriginalBitwiseWitness078.archivedCoordinatePassed

#print axioms originalWitnessesChecked078To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[2, 3, 10, 17, 26, 29, 37], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 45, 46, 48, 49, 51, 52, 59, 61, 63, 67, 70, 71, 74, 75, 76, 77, 78, 80, 99, 100, 101, 102, 104, 105, 106, 107, 109, 110, 119, 121, 123, 124, 126, 127, 133, 134, 142, 143], #[0, 2, 4, 8, 16, 21268946006773287673368608538521239584, 4194368, 128, 4503599627370752, 0, 1180591620717411304448, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11150542740450039690599821358872402553995264, 0, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 633825337893623024457816735744, 11172320811932979752337035197473950042947584, 22817712183048365596913914871808, 25353013536972511721133935951872, 0, 20282410831466955970055006846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 633825300114691161500655026176, 11150542740450039690599821358872402553995264, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 40564819207303340847894502572032, 11172320812012841740075853480199318807773184, 23927564257619948632539051287138795520, 0, 31903419010159931510052068382851727360, 21268946006773287673368045588567818240, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887097429131264, 0, 23926103924128485712268527085046202368, 0, 31901471898837980949691369446728269824, 21267647932558653966460912964485513216, 0, 16725814110673158059999386235441844955643904, 11150542740448772039999590823627896637095936, 0, 0, 0, 0, 0, 16758481217897568152491870197755294703943680, 11172320811931712101661246798503529802629120, 0, 0, 0, 0, 0, 0, 0, 16725814110673158059999386235441844955643904, 11150542740448772039999590823627896637095936, 0]⟩

theorem originalAddress : certificate.witnesses[79]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness079
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 79).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 79).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness079

def originalWitnessWindow079To080 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 79).take 1

theorem originalWitnessesChecked079To080 :
    (originalWitnessWindow079To080).all originalWitnessChecker = true :=
  OriginalBitwiseWitness079.archivedCoordinatePassed

#print axioms originalWitnessesChecked079To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 17, 25, 34], [1, 3, 7, 8, 10, 11, 12, 27, 29, 31, 35, 36, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 79, 87, 89, 99, 100, 102, 103, 105, 108, 112, 115, 133, 135, 136, 138], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 1180591620717411304448, 16758481218036375894243978909547093056034818, 11172320812024250596162652990671896906305538, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 348449517572420371824261636421520772300800, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11150542740460180895406369560567245824851968, 0, 1189814992754266079232, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 16725814110690271343109553764390116433854464, 11150542740460180895406369560567245824851968, 0, 0, 10889035782034850378141715052325540726784, 11172320812024250596162650684828887692611584, 392005663458967479433455674287629782761472, 16758481218036375894243976027243331538917376, 11172320812024250596162650684828887692611584, 0, 0, 0, 0, 0, 0, 0, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16725814110690271343109550882086354916737024, 11150542740460180895406367254724236611158016, 0, 16725814110690271343109550882086354916737024, 11150542740460180895406367254724236611158016, 0, 490007074090847671549688623480620397381720, 0, 0, 392005663458967479433455674287649110114376, 0, 0, 0, 435561891773228606245499416995854477688832, 0, 0, 348449517572420371824261636421520772300800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490007074090847671549688623480596640843776, 0, 392005663458967479433455674287629782761472, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[80]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness080
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 80).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 80).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness080

def originalWitnessWindow080To081 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 80).take 1

theorem originalWitnessesChecked080To081 :
    (originalWitnessWindow080To081).all originalWitnessChecker = true :=
  OriginalBitwiseWitness080.archivedCoordinatePassed

#print axioms originalWitnessesChecked080To081

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[12, 15, 23, 38], [1, 3, 7, 8, 10, 11, 12, 43, 45, 47, 51, 54, 55, 56, 59, 61, 63, 67, 68, 75, 76, 77, 78, 79, 93, 94, 96, 97, 99, 101, 105, 108, 126, 129, 133, 135, 142, 144], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 18014398509483008, 2123363963550611543075693839198100666718210, 1415575975700407695383795892804597839826946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 1393797904136337994627512462699946758373376, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 2090696856204506991941268694041124044537856, 1393797904136337994627512462699946758373376, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22306870281158017744701139621088884265320448, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 22350426427044564852310250648606680910151680, 2123363963550611543075693839154120201607168, 1415575975700407695383795892769413467738112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 27883502780855791946258093736532397950763008, 0, 22306870281158017744701056610740552572338176, 0, 0, 0, 27937947963173411011562384976570321576413272, 0, 0, 22350426427044564852310333658955012603134024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27883502780855791946258195770085555656720384, 0, 0, 22306870281158017744701139621088884265320448, 0, 0, 0, 27937947963173411011562282943017163870455808, 0, 22350426427044564852310250648606680910151680, 0, 0, 0, 0, 0, 0, 27883502780855791946258093736532397950763008, 0, 22306870281158017744701056610740552572338176]⟩

theorem originalAddress : certificate.witnesses[81]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness081
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 81).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 81).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness081

def originalWitnessWindow081To082 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 81).take 1

theorem originalWitnessesChecked081To082 :
    (originalWitnessWindow081To082).all originalWitnessChecker = true :=
  OriginalBitwiseWitness081.archivedCoordinatePassed

#print axioms originalWitnessesChecked081To082

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[11, 15, 18, 23], [1, 2, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 56, 59, 61, 62, 67, 68, 71, 73, 75, 76, 78, 79, 93, 94, 96, 97], #[0, 2, 4, 0, 0, 0, 0, 128, 295147905179352826112, 9007199254741504, 0, 2048, 158456929491510540095713185792, 9444732965739290435584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 267396068516910569593098999810, 178264045677940385592794681346, 0, 237685394237265810143569778688, 158456929491510540095713185792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750269749732835328, 178263365657166852363883905024, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[82]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness082
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 82).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 82).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness082

def originalWitnessWindow082To083 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 82).take 1

theorem originalWitnessesChecked082To083 :
    (originalWitnessWindow082To083).all originalWitnessChecker = true :=
  OriginalBitwiseWitness082.archivedCoordinatePassed

#print axioms originalWitnessesChecked082To083

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 12, 34, 35], [1, 3, 7, 8, 10, 27, 29, 31, 35, 36, 43, 45, 47, 51, 54, 75, 76, 77, 87, 89, 93, 94, 105, 106, 108, 112, 115, 119, 120, 133, 134, 135, 136, 138, 139, 140], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 348449517572420371824261636421520772300800, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 1393797904136337994627512462699946758373376, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 392005663458967479433455674287629782761472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 0, 392005663458967479433455674287629782761472, 0, 0, 0, 435561891773228606245499416995830721150976, 0, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 392005663458967479433455674287629782761472, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[83]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness083
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 83).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 83).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness083

def originalWitnessWindow083To084 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 83).take 1

theorem originalWitnessesChecked083To084 :
    (originalWitnessWindow083To084).all originalWitnessChecker = true :=
  OriginalBitwiseWitness083.archivedCoordinatePassed

#print axioms originalWitnessesChecked083To084

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 12, 23, 34], [1, 3, 7, 8, 10, 11, 12, 27, 29, 31, 35, 36, 43, 45, 47, 51, 54, 55, 56, 75, 76, 77, 78, 79, 87, 89, 93, 94, 96, 97, 105, 108, 112, 115, 133, 135, 136, 138], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 18014398509483008, 2123363963550611543075693839198100666718210, 1415575975700407695383795892804597839826946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 348449517572420371824261636421520772300800, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 1393797904136337994627512462699946758373376, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 2090696856204506991941268694041124044537856, 1393797904136337994627512462699946758373376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 392005663458967479433455674287629782761472, 2123363963550611543075693839154120201607168, 1415575975700407695383795892769413467738112, 0, 0, 0, 0, 0, 0, 0, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 2090696856204506991941268693997143579426816, 1393797904136337994627512462664762386284544, 0, 0, 0, 0, 0, 0, 0, 490007074090847671549688623480620397381720, 0, 0, 392005663458967479433455674287649110114376, 0, 0, 0, 435561891773228606245499416995854477688832, 0, 0, 348449517572420371824261636421520772300800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490007074090847671549688623480596640843776, 0, 392005663458967479433455674287629782761472, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[84]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness084
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 84).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 84).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness084

def originalWitnessWindow084To085 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 84).take 1

theorem originalWitnessesChecked084To085 :
    (originalWitnessWindow084To085).all originalWitnessChecker = true :=
  OriginalBitwiseWitness084.archivedCoordinatePassed

#print axioms originalWitnessesChecked084To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 7, 11, 29, 34, 36], [2, 3, 4, 5, 7, 9, 10, 27, 30, 31, 35, 37, 38, 43, 46, 47, 48, 49, 51, 53, 75, 77, 87, 89, 93, 95, 105, 107, 108, 109, 110, 112, 115, 119, 121, 122, 123, 124, 133, 135, 136, 138, 139, 141], #[0, 0, 4, 8, 35226691823718257709016749095832780852, 23927564257619948632539684605836394532, 0, 128, 0, 512, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2147483648, 0, 0, 0, 34359738368, 0, 137438953472, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 2787641002024215763744646454570649447825408, 35224541888300270631951810687196463104, 23926103924128485712269160403743801344, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54445182317619063793031931966479451291736, 0, 43556145886547106400268218251499163091016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 435561891773222416545302990089532045524992, 0, 348449517572415420064104494896023129292800, 0, 0, 0, 3484550587916271812222871616274597297520640, 0, 2787641002024215763744646454570649447825408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539614237092216864, 43556145886547106249152490799670516252736, 35226691823718257709016669930995580976, 23927564257619948632539614237092216864, 0, 435561891773221642832778436726858086088704, 0, 0, 348449517572414801094084852205883532247040, 0, 0, 0, 11298437964171784919682641487359639552, 0, 23926103924128485712269090034999623680, 2787641002024176149663389322261115187494912, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 0, 0, 0, 0, 0, 0, 0, 54445182317619063604137272651693642743888, 0, 43556145886547106249152490799670516252736, 435561891773221642832778436726858086088704, 0, 348449517572414801094084852205883532247040, 3484550587916222294621300200922863844196352, 0, 2787641002024176149663389322261115187494912, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[85]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness085
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 85).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 85).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness085

def originalWitnessWindow085To086 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 85).take 1

theorem originalWitnessesChecked085To086 :
    (originalWitnessWindow085To086).all originalWitnessChecker = true :=
  OriginalBitwiseWitness085.archivedCoordinatePassed

#print axioms originalWitnessesChecked085To086

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 7, 11, 34, 35, 36], [1, 2, 3, 7, 8, 9, 10, 27, 29, 31, 35, 36, 38, 43, 45, 46, 47, 51, 53, 75, 76, 77, 87, 89, 93, 94, 95, 105, 106, 108, 112, 115, 119, 120, 122, 133, 134, 135, 136, 138, 139, 140, 141], #[0, 2, 34032083902924686, 8, 0, 0, 0, 128, 68719476992, 33776997205280640, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2147483648, 0, 0, 0, 34359738368, 68719476736, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 1393797904136337994627512462699946758373376, 34032083902922752, 2787641002024532676394703800151399775338496, 0, 0, 0, 33776997205278720, 0, 33776997205278720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 43556145886547107609194037866128337813504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 696898952068168997313756231332381193142272, 1393797904136337994627512462664762386284544, 2787641002024532676394703798884762380140544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 0, 43556145886547107609194037866128337813504, 0, 0, 0, 435561891773228606245499416995830721150976, 0, 0, 348449517572420371824261636421501444947968, 0, 0, 0, 696898952068168997313756231332381193142272, 1393797904136337994627512462664762386284544, 0, 2787641002024532676394703798884762380140544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700407695383795892769413467738112, 43556145886547107609194037866128337813504, 435561891773228606245499416995830721150976, 0, 348449517572420371824261636421501444947968, 696898952068168997313756231332381193142272, 1393797904136337994627512462664762386284544, 2787641002024532676394703798884762380140544, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[86]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness086
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 86).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 86).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness086

def originalWitnessWindow086To087 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 86).take 1

theorem originalWitnessesChecked086To087 :
    (originalWitnessWindow086To087).all originalWitnessChecker = true :=
  OriginalBitwiseWitness086.archivedCoordinatePassed

#print axioms originalWitnessesChecked086To087

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[13, 21, 27, 36], [1, 2, 3, 4, 5, 11, 12, 13, 27, 29, 30, 32, 33, 39, 40, 43, 46, 47, 55, 57, 75, 76, 77, 78, 79, 87, 88, 90, 91, 93, 95, 105, 107, 108, 109, 110, 112, 114, 116, 117, 119, 122, 133, 135, 139, 141], #[0, 9751157882079742016150853642, 4, 4954571745934140114470207930514374968475738, 277341668920332941377054728177844276, 188383020398716714897622079608193060, 0, 0, 0, 0, 0, 2048, 8667695895181993572663580672, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 9748777809372375714963128320, 186922686907253794627097877515599872, 0, 275191733502345864312116319541526528, 186922686907253794627097877515599872, 0, 0, 0, 0, 0, 8665580274997667971607822336, 8665580274997667971607822336, 0, 0, 8796093022208, 0, 0, 144185556820033536, 4878348492052451350525355478250559023087616, 0, 0, 0, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 9751157882079741466260819978, 4954560446806574016161131453449884972089418, 8667695895181993022907764736, 8667695895181993022907764736, 0, 0, 0, 0, 0, 0, 0, 9748777809372375165073096704, 9748777809372375165073096704, 0, 8665580274997667421852008448, 8665580274997667421852008448, 0, 4878337193614487178740435795600275570425856, 0, 4878337193614487178740435795600275570425856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622078534451232, 4954571745934070789563555425993562532085840, 277341668920332941377054726969884720, 188383020398716714897622078534451232, 0, 275191733502345864312116318333566976, 0, 186922686907253794627097876441858048, 0, 275191733502345864312116318333566976, 186922686907253794627097876441858048, 0, 4878348492052382025883155496770446718664704, 0, 0, 4878348492052382025883155496770446718664704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4954560446806504691254478948937868628721728, 0, 4954560446806504691254478948937868628721728, 0, 0, 0, 4878337193614417854098235814128959359025152, 0, 4878337193614417854098235814128959359025152, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[87]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness087
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 87).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 87).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness087

def originalWitnessWindow087To088 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 87).take 1

theorem originalWitnessesChecked087To088 :
    (originalWitnessWindow087To088).all originalWitnessChecker = true :=
  OriginalBitwiseWitness087.archivedCoordinatePassed

#print axioms originalWitnessesChecked087To088

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[12, 16, 29, 32], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 54, 59, 62, 63, 64, 66, 67, 69, 105, 107, 108, 109, 110, 111, 119, 121, 123, 124, 126, 129, 130, 132], #[0, 0, 4, 8, 689601926524156794414206543724560, 23927564257619948632539614237092216864, 22350426427021747140127285293358098688245824, 128, 0, 590295810358705652224, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 23926103924128485712269160403743801344, 18155135997837312, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 22306870281137735335078598484733458433179648, 27883502780827269807731800159546177272938496, 0, 22306870281135200033878132802558428171993088, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539614237092216864, 22350426427021747140127285293358098688245824, 689601926524156794414206543724560, 23927564257619948632539614237092216864, 22350426427021747140127285293358098688245824, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631951731522359263232, 0, 23926103924128485712269090034999623680, 0, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 27883502780827269807731800159546177272938496, 0, 0, 22306870281135200033878132802558428171993088, 27883502780827269807731800159546177272938496, 0, 22306870281135200033878132802558428171993088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[88]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness088
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 88).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 88).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness088

def originalWitnessWindow088To089 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 88).take 1

theorem originalWitnessesChecked088To089 :
    (originalWitnessWindow088To089).all originalWitnessChecker = true :=
  OriginalBitwiseWitness088.archivedCoordinatePassed

#print axioms originalWitnessesChecked088To089

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[2, 3, 20, 21, 27, 34], [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 39, 40, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 133, 135, 136, 138], #[0, 9751157882079744216247859214, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 0, 0, 0, 0, 2048, 8667695895181995771686844416, 33562624, 78580178274950896423026688, 32768, 0, 0, 33816576, 524288, 5242880, 0, 4194304, 8388608, 0, 33554432, 77371252455336267248304128, 134217728, 0, 9748777809372377915060125696, 186922686907253794627097877515599872, 348449517572420371824261636421795650207744, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 8665580274997670170631077888, 8665580274997670170631077888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1700051933833072276949000, 9751157882079744214503028744, 1360041547066457821560840, 1511157274518286468401152, 8667695895181995771686844416, 78580178274950896423026688, 108803323765316625799577600, 0, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 6963412720980268996257382400, 9748777809372377913315295232, 348449517572420371824261636421795650207744, 8665580274997670170631077888, 8665580274997670170631077888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432648569651216, 0, 188383020398716714897622079608193056, 392005663458967478073414127221466166460480, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 88269046595092069685018442025926656, 0, 186922686907253794627097877515599872, 348449517572420371824261636421795650207744, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490006985132199148233410210215174428688448, 0, 392005663458967478073414127221466166460480, 435561803504182011153429731977687329669120, 0, 348449517572420371824261636421795650207744, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[89]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness089
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 89).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 89).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness089

def originalWitnessWindow089To090 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 89).take 1

theorem originalWitnessesChecked089To090 :
    (originalWitnessWindow089To090).all originalWitnessChecker = true :=
  OriginalBitwiseWitness089.archivedCoordinatePassed

#print axioms originalWitnessesChecked089To090

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness090
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[2, 3, 7, 10, 23, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 29, 31, 35, 38, 43, 45, 46, 48, 49, 51, 52, 55, 56, 75, 76, 78, 79, 87, 88, 93, 94, 96, 97, 105, 106, 107, 109, 110, 112, 113, 119, 121, 123, 124, 133, 134, 136, 137], #[0, 2, 4, 8, 16, 21268946006773287673368608538521239584, 4194368, 128, 4503599627370752, 0, 274877907968, 2048, 158456929491510540095713185792, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 174224582248114519847912877411127244357632, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 35184372088832, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 6755399441055744, 4503599627370496, 0, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113336795588871485128706, 75557863725914323419138, 0, 237685394237229781346550812672, 158456929491510540095713185792, 0, 0, 0, 0, 0, 0, 0, 261336868179874921237041687586194268880896, 174224582248114519847912877411127244357632, 0, 0, 0, 0, 267395048485714232156620849152, 178263365657166852363883905024, 0, 237684487542865070374669778944, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 196002653812183910439165712637480153382912, 23927564257619948632539051287138795520, 0, 31903419010159931510052068382851727360, 21268946006773287673368045588567818240, 0, 261336873372171315544354584099086974058496, 174224582248114210362903056066057982705664, 0, 0, 0, 0, 0, 35224541888300270631950887097429131264, 0, 23926103924128485712268527085046202368, 0, 31901471898837980949691369446728269824, 21267647932558653966460912964485513216, 0, 0, 0, 0, 0, 0, 0, 0, 294003975485414187916617599577829398282240, 196002653812183910439165712637480153382912, 0, 261336868179874457009526955568590644838400, 174224582248114210362903056066057982705664, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[90]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness090
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness090

open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

theorem verified : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor [entry.support] (by simp)
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorsChecked x member)).imp
      (fun a ⟨listed, h⟩ => ⟨listed, of_decide_eq_true h⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsChecked
  · intro block listed x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    subst block
    exact entry.permittedAt_of_mask_checks order lower upper x lowerExact upperExact
      (List.all_eq_true.mp permissionsChecked x member)

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 90).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 90).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness090

def originalWitnessWindow090To091 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 90).take 1

theorem originalWitnessesChecked090To091 :
    (originalWitnessWindow090To091).all originalWitnessChecker = true :=
  OriginalBitwiseWitness090.archivedCoordinatePassed

#print axioms originalWitnessesChecked090To091

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow091To115 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 91).take 24

theorem originalWitnessesChecked091To115 :
    (originalWitnessWindow091To115).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked091To115

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow115To139 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 115).take 24

theorem originalWitnessesChecked115To139 :
    (originalWitnessWindow115To139).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked115To139

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow139To163 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 139).take 24

theorem originalWitnessesChecked139To163 :
    (originalWitnessWindow139To163).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked139To163

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow163To187 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 163).take 24

theorem originalWitnessesChecked163To187 :
    (originalWitnessWindow163To187).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked163To187

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow187To211 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 187).take 24

theorem originalWitnessesChecked187To211 :
    (originalWitnessWindow187To211).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked187To211

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow211To235 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 211).take 24

theorem originalWitnessesChecked211To235 :
    (originalWitnessWindow211To235).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked211To235

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow235To259 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 235).take 24

theorem originalWitnessesChecked235To259 :
    (originalWitnessWindow235To259).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked235To259

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow259To283 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 259).take 24

theorem originalWitnessesChecked259To283 :
    (originalWitnessWindow259To283).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked259To283

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow283To307 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 283).take 24

theorem originalWitnessesChecked283To307 :
    (originalWitnessWindow283To307).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked283To307

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow307To331 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 307).take 24

theorem originalWitnessesChecked307To331 :
    (originalWitnessWindow307To331).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked307To331

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow331To355 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 331).take 24

theorem originalWitnessesChecked331To355 :
    (originalWitnessWindow331To355).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked331To355

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow355To379 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 355).take 24

theorem originalWitnessesChecked355To379 :
    (originalWitnessWindow355To379).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked355To379

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow379To403 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 379).take 24

theorem originalWitnessesChecked379To403 :
    (originalWitnessWindow379To403).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked379To403

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow403To427 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 403).take 24

theorem originalWitnessesChecked403To427 :
    (originalWitnessWindow403To427).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked403To427

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow427To436 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 427).take 9

theorem originalWitnessesChecked427To436 :
    (originalWitnessWindow427To436).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked427To436

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem all_original_windows :
    certificate.witnesses.toList =
      originalWitnessWindow000To001 ++
      originalWitnessWindow001To002 ++
      originalWitnessWindow002To003 ++
      originalWitnessWindow003To004 ++
      originalWitnessWindow004To005 ++
      originalWitnessWindow005To006 ++
      originalWitnessWindow006To007 ++
      originalWitnessWindow007To008 ++
      originalWitnessWindow008To009 ++
      originalWitnessWindow009To010 ++
      originalWitnessWindow010To011 ++
      originalWitnessWindow011To012 ++
      originalWitnessWindow012To013 ++
      originalWitnessWindow013To014 ++
      originalWitnessWindow014To015 ++
      originalWitnessWindow015To016 ++
      originalWitnessWindow016To017 ++
      originalWitnessWindow017To018 ++
      originalWitnessWindow018To019 ++
      originalWitnessWindow019To020 ++
      originalWitnessWindow020To021 ++
      originalWitnessWindow021To022 ++
      originalWitnessWindow022To023 ++
      originalWitnessWindow023To024 ++
      originalWitnessWindow024To025 ++
      originalWitnessWindow025To026 ++
      originalWitnessWindow026To027 ++
      originalWitnessWindow027To028 ++
      originalWitnessWindow028To029 ++
      originalWitnessWindow029To030 ++
      originalWitnessWindow030To031 ++
      originalWitnessWindow031To032 ++
      originalWitnessWindow032To033 ++
      originalWitnessWindow033To034 ++
      originalWitnessWindow034To035 ++
      originalWitnessWindow035To036 ++
      originalWitnessWindow036To037 ++
      originalWitnessWindow037To038 ++
      originalWitnessWindow038To039 ++
      originalWitnessWindow039To040 ++
      originalWitnessWindow040To041 ++
      originalWitnessWindow041To042 ++
      originalWitnessWindow042To043 ++
      originalWitnessWindow043To044 ++
      originalWitnessWindow044To045 ++
      originalWitnessWindow045To046 ++
      originalWitnessWindow046To047 ++
      originalWitnessWindow047To048 ++
      originalWitnessWindow048To049 ++
      originalWitnessWindow049To050 ++
      originalWitnessWindow050To051 ++
      originalWitnessWindow051To052 ++
      originalWitnessWindow052To053 ++
      originalWitnessWindow053To054 ++
      originalWitnessWindow054To055 ++
      originalWitnessWindow055To056 ++
      originalWitnessWindow056To057 ++
      originalWitnessWindow057To058 ++
      originalWitnessWindow058To059 ++
      originalWitnessWindow059To060 ++
      originalWitnessWindow060To061 ++
      originalWitnessWindow061To062 ++
      originalWitnessWindow062To063 ++
      originalWitnessWindow063To064 ++
      originalWitnessWindow064To065 ++
      originalWitnessWindow065To066 ++
      originalWitnessWindow066To067 ++
      originalWitnessWindow067To068 ++
      originalWitnessWindow068To069 ++
      originalWitnessWindow069To070 ++
      originalWitnessWindow070To071 ++
      originalWitnessWindow071To072 ++
      originalWitnessWindow072To073 ++
      originalWitnessWindow073To074 ++
      originalWitnessWindow074To075 ++
      originalWitnessWindow075To076 ++
      originalWitnessWindow076To077 ++
      originalWitnessWindow077To078 ++
      originalWitnessWindow078To079 ++
      originalWitnessWindow079To080 ++
      originalWitnessWindow080To081 ++
      originalWitnessWindow081To082 ++
      originalWitnessWindow082To083 ++
      originalWitnessWindow083To084 ++
      originalWitnessWindow084To085 ++
      originalWitnessWindow085To086 ++
      originalWitnessWindow086To087 ++
      originalWitnessWindow087To088 ++
      originalWitnessWindow088To089 ++
      originalWitnessWindow089To090 ++
      originalWitnessWindow090To091 ++
      originalWitnessWindow091To115 ++
      originalWitnessWindow115To139 ++
      originalWitnessWindow139To163 ++
      originalWitnessWindow163To187 ++
      originalWitnessWindow187To211 ++
      originalWitnessWindow211To235 ++
      originalWitnessWindow235To259 ++
      originalWitnessWindow259To283 ++
      originalWitnessWindow283To307 ++
      originalWitnessWindow307To331 ++
      originalWitnessWindow331To355 ++
      originalWitnessWindow355To379 ++
      originalWitnessWindow379To403 ++
      originalWitnessWindow403To427 ++
      originalWitnessWindow427To436 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To004,
      originalWitnessesChecked004To005,
      originalWitnessesChecked005To006,
      originalWitnessesChecked006To007,
      originalWitnessesChecked007To008,
      originalWitnessesChecked008To009,
      originalWitnessesChecked009To010,
      originalWitnessesChecked010To011,
      originalWitnessesChecked011To012,
      originalWitnessesChecked012To013,
      originalWitnessesChecked013To014,
      originalWitnessesChecked014To015,
      originalWitnessesChecked015To016,
      originalWitnessesChecked016To017,
      originalWitnessesChecked017To018,
      originalWitnessesChecked018To019,
      originalWitnessesChecked019To020,
      originalWitnessesChecked020To021,
      originalWitnessesChecked021To022,
      originalWitnessesChecked022To023,
      originalWitnessesChecked023To024,
      originalWitnessesChecked024To025,
      originalWitnessesChecked025To026,
      originalWitnessesChecked026To027,
      originalWitnessesChecked027To028,
      originalWitnessesChecked028To029,
      originalWitnessesChecked029To030,
      originalWitnessesChecked030To031,
      originalWitnessesChecked031To032,
      originalWitnessesChecked032To033,
      originalWitnessesChecked033To034,
      originalWitnessesChecked034To035,
      originalWitnessesChecked035To036,
      originalWitnessesChecked036To037,
      originalWitnessesChecked037To038,
      originalWitnessesChecked038To039,
      originalWitnessesChecked039To040,
      originalWitnessesChecked040To041,
      originalWitnessesChecked041To042,
      originalWitnessesChecked042To043,
      originalWitnessesChecked043To044,
      originalWitnessesChecked044To045,
      originalWitnessesChecked045To046,
      originalWitnessesChecked046To047,
      originalWitnessesChecked047To048,
      originalWitnessesChecked048To049,
      originalWitnessesChecked049To050,
      originalWitnessesChecked050To051,
      originalWitnessesChecked051To052,
      originalWitnessesChecked052To053,
      originalWitnessesChecked053To054,
      originalWitnessesChecked054To055,
      originalWitnessesChecked055To056,
      originalWitnessesChecked056To057,
      originalWitnessesChecked057To058,
      originalWitnessesChecked058To059,
      originalWitnessesChecked059To060,
      originalWitnessesChecked060To061,
      originalWitnessesChecked061To062,
      originalWitnessesChecked062To063,
      originalWitnessesChecked063To064,
      originalWitnessesChecked064To065,
      originalWitnessesChecked065To066,
      originalWitnessesChecked066To067,
      originalWitnessesChecked067To068,
      originalWitnessesChecked068To069,
      originalWitnessesChecked069To070,
      originalWitnessesChecked070To071,
      originalWitnessesChecked071To072,
      originalWitnessesChecked072To073,
      originalWitnessesChecked073To074,
      originalWitnessesChecked074To075,
      originalWitnessesChecked075To076,
      originalWitnessesChecked076To077,
      originalWitnessesChecked077To078,
      originalWitnessesChecked078To079,
      originalWitnessesChecked079To080,
      originalWitnessesChecked080To081,
      originalWitnessesChecked081To082,
      originalWitnessesChecked082To083,
      originalWitnessesChecked083To084,
      originalWitnessesChecked084To085,
      originalWitnessesChecked085To086,
      originalWitnessesChecked086To087,
      originalWitnessesChecked087To088,
      originalWitnessesChecked088To089,
      originalWitnessesChecked089To090,
      originalWitnessesChecked090To091,
      originalWitnessesChecked091To115,
      originalWitnessesChecked115To139,
      originalWitnessesChecked139To163,
      originalWitnessesChecked163To187,
      originalWitnessesChecked187To211,
      originalWitnessesChecked211To235,
      originalWitnessesChecked235To259,
      originalWitnessesChecked259To283,
      originalWitnessesChecked283To307,
      originalWitnessesChecked307To331,
      originalWitnessesChecked331To355,
      originalWitnessesChecked355To379,
      originalWitnessesChecked379To403,
      originalWitnessesChecked403To427,
      originalWitnessesChecked427To436, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 39
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial153
