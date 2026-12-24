module

public import R865MarkedCore137Part007
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial137MaskPermissionsTreeWindow010

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[9, 12, 24, 41], [1, 3, 7, 8, 11, 12, 14, 31, 33, 35, 39, 40, 43, 46, 47, 49, 51, 59, 60, 79, 80, 81, 82, 83, 91, 92, 94, 95, 97, 99, 109, 112, 130, 133, 137, 139, 146, 148], #[0, 2, 0, 8, 0, 0, 0, 33973823416805573217197450833390119499596162, 22649215611203715478131633888926747764719874, 0, 0, 2048, 1152921504606851072, 0, 70368744194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 22300766466178600266031099007252330461528064, 0, 70403103916032, 0, 0, 0, 33451149699267900399046648510878493544808448, 22300766466178600266031099007252330461528064, 0, 0, 79164837199872, 0, 0, 70368744177664, 140737488355328, 0, 1153484454560268288, 0, 356909924498168904969749971590117442979889152, 0, 0, 0, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174224572512557606050267440837208651595904, 22649215611203715478131633888926739174785280, 357606822832353658691497076175709298061476864, 33973823416805573217197450833390108762177920, 22649215611203715478131633888926739174785280, 0, 0, 0, 0, 0, 0, 0, 33451149699267900399046648510878482807390208, 22300766466178600266031099007252321871593472, 0, 33451149699267900399046648510878482807390208, 22300766466178600266031099007252321871593472, 0, 446136044493243447458333610927855531729092608, 0, 356909924498168904969749971569851244656721920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447007167410325352503200638256522321882776792, 0, 0, 357606822832353658691497076195975496384644168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 446136044493243447458333610952766067167985664, 0, 0, 356909924498168904969749971590117442979889152, 0, 0, 0, 447007167410325352503200638231611786443883648, 0, 357606822832353658691497076175709298061476864, 0, 0, 0, 0, 0, 0, 446136044493243447458333610927855531729092608, 0, 356909924498168904969749971569851244656721920]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039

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
    ((certificate.witnesses.toList.drop 39).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 39).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness039

def originalWitnessWindow039To040 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[9, 18, 20, 25, 29, 32], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 31, 34, 35, 36, 37, 39, 42, 43, 46, 63, 66, 67, 71, 73, 74, 75, 77, 79, 81, 82, 84, 91, 93, 94, 96, 103, 105, 106, 108, 109, 111, 113, 114, 123, 125, 127, 128], #[0, 0, 4, 8, 563627069179492123344253255051777157812, 382841028121919178120624858132234904100, 0, 128, 0, 9444732965739290427904, 19342813113834066795299840, 2048, 0, 151115727451828646846464, 70368744194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 382817662786055771396296470898753404928, 34359738368, 563592670212804330111214240513596063744, 382817662786055771396296470898753404928, 0, 99035203142830426939732262912, 0, 0, 79228162514264341991590461440, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 73786976294838206464, 365083372884767107515118780416000, 0, 0, 0, 2361183241434822606848, 0, 9444732965739290427392, 324518553677316192714634601431040, 188894659314785808547840, 0, 151115727451828646838272, 0, 27200830941329156430890120, 0, 21760664753063325144712200, 24178516392292583494124672, 0, 19342813113834066795299840, 0, 0, 0, 0, 0, 0, 111414603535684229723083243520, 0, 89131682828547384225143193600, 99035203142830426939732262912, 0, 79228162514264341991590461440, 0, 0, 0, 0, 0, 0, 456354216103560807664316233809920, 0, 365083372884767107515118780416000, 405648192094284057651858429181952, 0, 324518553677316192714634601431040, 563627069179492123344253255051777157812, 0, 382841028121919178120624858132234904100, 0, 563627069179492123344253255051777157812, 382841028121919178120624858132234904100, 0, 0, 0, 0, 0, 0, 0, 0, 563592670212804330111214240513596063744, 0, 382817662786055771396296470898753404928, 0, 563592670212804330111214240513596063744, 382817662786055771396296470898753404928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040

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
    ((certificate.witnesses.toList.drop 40).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 40).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness040

def originalWitnessWindow040To041 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[14, 18, 19, 23, 30, 34, 36], [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 26, 47, 50, 51, 52, 53, 59, 62, 63, 65, 66, 71, 73, 75, 76, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 109, 110, 111, 113, 114, 116, 117, 118, 120, 121, 130, 132, 134, 135, 137, 138, 140, 141], #[0, 2, 4, 8, 34398966687793233039014538181083188, 23365335863406724328387233481490468, 0, 128, 0, 9444732965739290427904, 1257282852399214341761532928, 2048, 75557863725914323423232, 0, 4611686018427404288, 32768, 0, 2787593315969827443177701352393194904616960, 2990762990516060714033565885633134592, 1392682544196052809329147904, 4403067736037533828993860887182049280, 2990762990516060714033565885633134592, 0, 1547425049106725343699402752, 0, 0, 1237940039285380274966233088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 49000660836615138738725953603273784033280, 4613937818241073152, 72139861787238954254235431412233649782784, 49000660836615138738725953603273784033280, 0, 0, 0, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 9223372036854775808, 0, 75594757214061742522368, 9518519942034128633856, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 39290089137475448177983488, 3136042459696868430973122770017954727854080, 1414443208949116134473859072, 1571603565499017927193526272, 0, 1257282852399214341761531904, 38685626227668133590630400, 2787593315969827443177701352393194904616960, 1392682544196052809329147904, 1547425049106725343699402752, 0, 1237940039285380274966233088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 649037107316853453566312041152512, 3136042460994942567026651402199682454126592, 23365335863406724328387233481490432, 0, 34398966687793233039014538181083136, 23365335863406724328387233481490432, 0, 83076749736557242056487941267521536, 2787593315969827365806448897056927723290624, 2990762990516060714033565885630775296, 0, 4403067736037533828993860887178641408, 2990762990516060714033565885630775296, 0, 0, 0, 0, 0, 0, 0, 0, 72139861787238954254235416775534860828672, 0, 49000660836615138738725943470174622449664, 0, 72139861787238954254235416775534860828672, 49000660836615138738725943470174622449664, 0, 4704063689545302528589416742600587557732352, 3136042459696868352392944495067058371821568, 0, 4181389973954741048709673345585391584935936, 2787593315969827365806448897056927723290624, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041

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
    ((certificate.witnesses.toList.drop 41).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 41).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness041

def originalWitnessWindow041To042 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[11, 14, 23, 30, 34, 37], [2, 3, 4, 5, 7, 9, 10, 11, 14, 15, 18, 19, 20, 21, 23, 26, 47, 50, 51, 52, 53, 55, 57, 59, 62, 79, 81, 82, 84, 85, 87, 88, 90, 109, 111, 112, 113, 114, 116, 118, 119, 120, 121, 130, 132, 134, 135, 137, 139, 140, 142], #[0, 0, 4, 4231240368651202111471626, 34398966687793233039014538181083188, 23365335863406724328387233481490468, 0, 128, 0, 144115188075856384, 2200244991698625098049127680, 625764300402533672569145146246085272290745818, 0, 0, 625741161190549417929243127445018720914658634, 32768, 0, 0, 2990762990516060714033565885633134592, 270799383593676935134838784, 4403067736037533828993860887182049280, 2990762990516060714033565885633134592, 0, 2166395068749415481165742080, 0, 0, 2166395068749415481157353472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 1125899906842624, 624521589139476028496662073970215353596248064, 72139861787238954254235431412233649782784, 49000660836615138738725953603273784033280, 0, 180143985094819840, 0, 144115188075855872, 0, 624544728340426652312177584060654600272740352, 0, 0, 624521589139476028496662073970215353596248064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 275030623962328137246343178, 0, 275030623962328137246310410, 2200244991698625098057516288, 0, 2200244991698625098049127680, 270799383593676935134871552, 0, 270799383593676935134838784, 2166395068749415481165742080, 0, 2166395068749415481157353472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 23365335863406724328387233481490464, 10976154223110017524157679081333860274798656, 34398966687793233039014538181083184, 23365335863406724328387233481490464, 0, 1412304745521473114960295001548914688, 0, 2990762990516060714033565885632872448, 9756582172036628129657788924391311959654400, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 0, 0, 0, 0, 0, 0, 0, 72139861787238954254235430286333742940160, 0, 49000660836615138738725952477373877190656, 0, 72139861787238954254235430286333742940160, 49000660836615138738725952477373877190656, 0, 10976155635414763045630794041628861823713344, 0, 10976154223110017524157679081333860274798656, 9756583584341373651130903884686313508569088, 0, 9756582172036628129657788924391311959654400, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042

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
    ((certificate.witnesses.toList.drop 42).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 42).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness042

def originalWitnessWindow042To043 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[4, 13, 30, 41], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 27, 30, 47, 50, 51, 59, 61, 79, 81, 97, 99, 109, 111, 112, 113, 114, 116, 118, 120, 121, 130, 133, 137, 139, 146, 148], #[0, 0, 4, 8, 4437466702725327062032875425363165236, 3014128326379467438361953119114625060, 0, 0, 0, 0, 0, 2048, 0, 2305843009213702144, 1073758208, 32768, 0, 0, 2990762990516060714033565885633134592, 1074266112, 4403067736037533828993860887182082048, 2990762990516060714033565885633134592, 0, 0, 0, 0, 0, 1207959552, 0, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 2306968909120536576, 356909924498163834367349058384281080015355904, 0, 0, 0, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447007167410319014226020980392963081701949528, 0, 357606822832348588069753349876305066624811080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 446136044493237109205332469481499410481283072, 0, 356909924498163834367349058384281080015355904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 3014128326379467438361953119114362912, 357606822832347954242035384120123260110110784, 4437466702725327062032875425362870320, 3014128326379467438361953119114362912, 0, 4403067736037533828993860887181787136, 0, 2990762990516060714033565885632872448, 0, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 0, 0, 0, 0, 0, 0, 0, 446136044493236316923707326835730937739739136, 0, 0, 356909924498163200542048944267328531850067968, 0, 0, 0, 447007167410318221941373523198158036023640144, 0, 357606822832347954242035384120123260110110784, 0, 0, 0, 0, 0, 0, 446136044493236316923707326835730937739739136, 0, 356909924498163200542048944267328531850067968]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043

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
    ((certificate.witnesses.toList.drop 43).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 43).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness043

def originalWitnessWindow043To044 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[4, 12, 36, 41], [1, 3, 11, 12, 14, 15, 17, 19, 27, 30, 47, 49, 51, 59, 60, 79, 80, 81, 85, 86, 97, 99, 109, 110, 112, 116, 117, 130, 133, 137, 138, 139, 140, 141, 146, 148], #[0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2048, 1152921504606851072, 0, 1073758208, 32768, 0, 2787593315969828062147720995083332370956288, 0, 1074266112, 0, 0, 0, 0, 0, 0, 0, 1207959552, 0, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 1153484454560268288, 0, 356909924498168904969749971590117442979889152, 0, 0, 0, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174224572512557606050267440837208651595904, 3136042460994943274248255876757749674017024, 357606822832353658691497076175709298061476864, 0, 0, 0, 4181389973954742093221581492624998556237824, 2787593315969828062147720995083332370825216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 446136044493243447458333610927855531729092608, 0, 356909924498168904969749971569851244656721920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174224572512557606050267440837208651595904, 3136042460994943274248255876757749674017024, 0, 357606822832353658691497076175709298061476864, 0, 0, 0, 4181389973954742093221581492624998556237824, 2787593315969828062147720995083332370825216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 446136044493243447458333610927855531729092608, 0, 0, 356909924498168904969749971569851244656721920, 0, 0, 0, 174224572512557606050267440837208651595904, 3136042460994943274248255876757749674017024, 357606822832353658691497076175709298061476864, 4181389973954742093221581492624998556237824, 2787593315969828062147720995083332370825216, 0, 0, 0, 0, 446136044493243447458333610927855531729092608, 0, 356909924498168904969749971569851244656721920]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044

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
    ((certificate.witnesses.toList.drop 44).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 44).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness044

def originalWitnessWindow044To045 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[9, 18, 19, 23, 30, 38], [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 23, 26, 31, 33, 35, 43, 46, 63, 65, 66, 71, 73, 75, 76, 79, 80, 81, 82, 84, 85, 87, 88, 90, 91, 92, 109, 110, 111, 113, 114, 116, 118, 120, 121, 123, 124, 137, 138, 143, 144], #[0, 2, 4, 8, 4437466702725327062032875425363165236, 3014128326379467438361953119114625060, 0, 128, 0, 9444732965739290427904, 1257282852399214341761532928, 2048, 75557863725914323423232, 0, 70368744194048, 32768, 0, 0, 2990762990516060714033565885633134592, 1392682544196052809329147904, 4403067736037533828993860887182082048, 2990762990516060714033565885633134592, 0, 1547425049106725343699402752, 0, 0, 1237940039285380274966233088, 0, 0, 0, 0, 2147483648, 0, 22300766466178560651949841875082434177925120, 0, 70403103916032, 0, 0, 0, 0, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 75594757214061742522368, 9518519942034128633856, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 604462909807314587353088, 22649194342257669081091296831794220925714432, 1414443208949116134406225920, 1571603565499017927118028800, 0, 1257282852399214341694423040, 1740853180245066011576893440, 0, 1392682544196052809261514752, 1547425049106725343623905280, 0, 1237940039285380274899124224, 33451117797795942139943813121254191653715968, 22300745198530628093295875414169461102477312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 649037107316853453566312041152512, 22649215611203670901409887238704080722329600, 3014128326379467438361953119112265728, 0, 4437466702725327062032875425359724544, 3014128326379467438361953119112265728, 0, 4403067736037533828993860887178641408, 0, 2990762990516060714033565885630775296, 0, 4403067736037533828993860887178641408, 2990762990516060714033565885630775296, 0, 33451149699267833550284527100341988987240448, 22300766466178555700189684733561325991493632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33973791513386496192183320805987738231767040, 22649194342257664128122213870658492154511360, 0, 0, 0, 0, 33451117797795934712303577408972542258970624, 22300745198530623141535718272648361505980416, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045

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
    ((certificate.witnesses.toList.drop 45).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 45).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness045

def originalWitnessWindow045To046 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[11, 23, 30, 40], [1, 2, 3, 4, 5, 7, 9, 10, 15, 18, 19, 20, 21, 23, 26, 47, 49, 50, 55, 57, 79, 80, 81, 82, 84, 85, 87, 88, 90, 97, 98, 109, 110, 111, 113, 114, 116, 118, 120, 121, 130, 131, 137, 138, 146, 147], #[0, 625764300402524798981093618953680135930249306, 4, 2475275615660953235303859594, 4437466702725327062032875425363165236, 3014128326379467438361953119114625060, 0, 128, 0, 144115188075856384, 2200244991698625098057516416, 0, 0, 0, 0, 32768, 0, 0, 2990762990516060714033565885633134592, 2437194452343092416300613632, 4403067736037533828993860887182082048, 2990762990516060714033565885633134592, 0, 2166395068749415481165742080, 0, 0, 2166395068749415481165742080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 624544728340417778757975979717459080804040704, 145241087982698496, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4231240368651202111471626, 625741161190540544341191600765103133876551754, 2475275615660953235295438090, 2200244991698625098049127680, 0, 2200244991698625098049127680, 2437194452343092416292192256, 0, 2437194452343092416292192256, 2166395068749415481157353472, 0, 2166395068749415481157353472, 0, 0, 0, 0, 0, 0, 624521589139467154942460470239509383449935872, 624521589139467154942460470239509383449935872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 625764300402523689782587178881347136948011088, 3014128326379467438361953119114362912, 0, 4437466702725327062032875425362870320, 3014128326379467438361953119114362912, 0, 4403067736037533828993860887181787136, 0, 2990762990516060714033565885632872448, 0, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 0, 0, 0, 0, 0, 0, 0, 624544728340416669563700780013777283933274112, 624544728340416669563700780013777283933274112, 0, 0, 0, 0, 0, 625741161190539435142685160692910872382668864, 625741161190539435142685160692910872382668864, 0, 0, 0, 0, 0, 0, 0, 624521589139466045748185270535968324067524608, 624521589139466045748185270535968324067524608, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046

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
    ((certificate.witnesses.toList.drop 46).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 46).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness046

def originalWitnessWindow046To047 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[18, 22, 24, 30, 32, 39], [1, 2, 3, 4, 5, 7, 8, 9, 15, 17, 18, 20, 21, 23, 24, 31, 33, 34, 35, 36, 37, 39, 40, 63, 66, 71, 73, 79, 80, 81, 82, 83, 85, 86, 88, 89, 91, 92, 93, 94, 95, 109, 111, 112, 113, 114, 116, 118, 120, 121, 123, 125, 126, 127, 128, 137, 139, 143, 145], #[0, 38081163317860819003245962, 4, 79273147934945149968408677157354441770270810, 34398966687793233039014538181083188, 23365335863406724328387233481490468, 0, 128, 33849922949209616891774336, 9444877083126423093760, 0, 0, 0, 0, 0, 32768, 0, 2437194452343092416300580864, 2990762990516060714033565885633134592, 0, 4403067736037533828993860887182049280, 2990762990516060714033565885633134592, 0, 2166395068749415481165742080, 2166395068749415481165742080, 0, 0, 0, 0, 0, 0, 2147483648, 0, 155980444949957920727553277952, 382817662786055771396296433515358060544, 78053575872838129745291037921133386644062208, 563592670212804330111214193782204399616, 382817662786055771396296433515358060544, 0, 138649284399962596836015865856, 138649284399962596836015865856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11889107968896444695172, 0, 0, 9518665185338348274180, 0, 0, 0, 0, 11806096353908028867200, 0, 9444877083126423093760, 0, 0, 0, 0, 0, 4231240368651202111471626, 38081163317860819003245834, 79272967148904092395463453528966868076855370, 33849922949209616891774208, 33849922949209616891774208, 0, 2437194452343092416292192256, 2437194452343092416292192256, 0, 2166395068749415481157353472, 2166395068749415481157353472, 0, 17331160549995323891537412096, 155980444949957920177797464064, 78053395097830702996732323003373117650239488, 138649284399962596286260051968, 138649284399962596286260051968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 23365335863406724328387233481490464, 79273147934945132633016886793379345973903440, 34398966687793233039014538181083184, 23365335863406724328387233481490464, 0, 4403067736037533828993860887181787136, 0, 2990762990516060714033565885632872448, 0, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 180775007426748558714917760266846339072, 0, 382817662786055771396296433498178191360, 78053575872838112414130487925809492959166464, 563592670212804330111214193765024530432, 382817662786055771396296433498178191360, 0, 0, 0, 0, 0, 0, 0, 0, 79272967148904075060071663164991774427971648, 0, 79272967148904075060071663164991774427971648, 0, 0, 0, 78053395097830685665571773008049226112827392, 0, 78053395097830685665571773008049226112827392, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047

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
    ((certificate.witnesses.toList.drop 47).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 47).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness047

def originalWitnessWindow047To048 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[17, 18, 24, 29, 32, 39], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 31, 33, 34, 35, 36, 37, 39, 40, 63, 66, 67, 68, 70, 71, 73, 74, 79, 80, 81, 82, 83, 84, 91, 92, 93, 94, 95, 103, 105, 106, 108, 109, 111, 112, 113, 114, 123, 125, 126, 127, 128, 137, 139, 143, 145], #[0, 156018526113275783764907132814, 4, 8, 16, 340303136108372602773888729554524045344, 1180591620717411303488, 128, 138683134322911808651930896256, 9444732965739290427904, 324518573020129306548701396730880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 155980444949957922945903886336, 382817662786055771396296433515358060544, 44602256032386907526297057685618313255714816, 510423550381407695195061911353810747392, 340282366920938463463374607569207164928, 0, 138649284399962599035039121408, 138649284399962599035039121408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 9518519942034128633856, 147573952589676412928, 1475739525896764129280, 0, 1180591620717411303424, 2361183241434822606848, 0, 9444732965739290427392, 324518553677316192714634601431040, 0, 0, 0, 0, 27200830941329156430890120, 156018526113275783736989845384, 21760664753063325144712200, 24178516392292583494124672, 138683134322911808651930896256, 324518573020129306548701396730880, 0, 0, 0, 0, 0, 0, 111414603535684229723083243520, 155980444949957922917986598912, 44602256032386907526297057685618313255714816, 138649284399962599035039121408, 138649284399962599035039121408, 0, 0, 0, 0, 0, 0, 0, 456354216103560807664316233809920, 0, 365083372884767107515118780416000, 405648192094284057651858429181952, 0, 324518553677316192714634601431040, 180786041057572945223628387573693415440, 0, 382841028121919178120624820748839551008, 45299154366571661226283497538413041515757632, 510454704162558904160833094331786068016, 340303136108372602773888729554524045344, 0, 0, 0, 0, 0, 0, 0, 0, 180775007426748558714917760268993822720, 0, 382817662786055771396296433515358060544, 44602256032386907526297057685618313255714816, 510423550381407695195061911353810747392, 340282366920938463463374607569207164928, 0, 0, 0, 0, 0, 0, 0, 0, 56623751537700515573265311610587785533063232, 0, 45299154366571661226283497538413041515757632, 0, 0, 0, 55752628631652241379985623958787991948754944, 0, 44602256032386907526297057685618313255714816, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048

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
    ((certificate.witnesses.toList.drop 48).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 48).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness048

def originalWitnessWindow048To049 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[2, 14, 26, 37], [1, 3, 7, 8, 11, 12, 14, 15, 17, 19, 27, 28, 47, 49, 51, 55, 56, 59, 62, 79, 80, 81, 82, 83, 85, 87, 97, 98, 100, 101, 109, 112, 116, 119, 137, 139, 140, 142], #[0, 2, 0, 8, 0, 0, 0, 268135699488312480098916752472601275117076866, 178757132992208320065944501648494675070288130, 0, 0, 2048, 268439552, 0, 4611686018427404288, 32768, 0, 268566528, 0, 5575192281158638210187901831346670971387904, 0, 0, 0, 0, 0, 0, 0, 402653184, 268435456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 178408683847183204853843966766820257767096320, 0, 4613937818241073152, 0, 0, 0, 267613025770774807280765950150089649162289152, 178408683847183204853843966766820257767096320, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174224572512557606050267440837208651595904, 178757132992208320065944501647931725116866816, 6272090615343391931935006437204724371424256, 268135699488312480098916752471897587675300224, 178757132992208320065944501647931725116866816, 0, 6968990268371548026177635232695397432426496, 0, 5575192281158638210187901831346670966669312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267613025770774807280765950149385961720512512, 178408683847183204853843966766257307813675008, 0, 267613025770774807280765950149385961720512512, 178408683847183204853843966766257307813675008, 0, 0, 0, 0, 0, 0, 0, 7840113185453453071044662536451652153017560, 0, 0, 6272090615343391931935006437204724376142920, 0, 0, 0, 6968990268371548026177635232695397438226432, 0, 0, 5575192281158638210187901831346670971387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7840113185453453071044662536451652147217536, 0, 6272090615343391931935006437204724371424256, 6968990268371548026177635232695397432426496, 0, 5575192281158638210187901831346670966669312, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049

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
    ((certificate.witnesses.toList.drop 49).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 49).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness049

def originalWitnessWindow049To050 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[7, 18, 20, 24, 28, 32], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 31, 33, 34, 36, 37, 39, 40, 43, 44, 63, 65, 66, 71, 72, 73, 75, 77, 79, 80, 82, 83, 91, 92, 94, 95, 103, 104, 106, 107, 109, 111, 113, 114, 123, 125, 127, 128], #[0, 2, 4, 0, 563627069179492123344253255051777157812, 382841028121919178120624858132234904100, 0, 128, 9671406556917033397649664, 9444732965739290427904, 0, 2048, 17592186048512, 151115727451828646846464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 8589934592, 382817662786055771396296470898753404928, 0, 563592670212804330111214240513596063744, 382817662786055771396296470898753404928, 0, 59421121885698254844425404416, 39614081257132169896283602944, 0, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 182541686437624293786542325891072, 73786976294838206464, 0, 0, 0, 0, 2361183241434822606848, 162259276833935729874447655501824, 9444732965739290427392, 0, 188894659314785808547840, 0, 151115727451828646838272, 0, 16320498564797493858533762, 10880332376531662572355842, 0, 14507109835375550096474496, 9671406556917033397649664, 0, 0, 0, 0, 0, 0, 0, 66848762121410536502410084352, 44565841414273691004470034432, 0, 59421121885698254844425404416, 39614081257132169896283602944, 0, 0, 0, 0, 0, 0, 0, 273812529656417993935739779284992, 182541686437624293786542325891072, 0, 243388915250903594811671483252736, 162259276833935729874447655501824, 0, 563627069179492123344253255051777157812, 0, 382841028121919178120624858132234904100, 0, 563627069179492123344253255051777157812, 382841028121919178120624858132234904100, 0, 0, 0, 0, 0, 0, 0, 0, 563592670212804330111214240513596063744, 0, 382817662786055771396296470898753404928, 0, 563592670212804330111214240513596063744, 382817662786055771396296470898753404928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050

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
    ((certificate.witnesses.toList.drop 50).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 50).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness050

def originalWitnessWindow050To051 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[8, 14, 33, 34], [2, 3, 4, 5, 6, 11, 13, 14, 31, 34, 35, 36, 38, 43, 45, 47, 50, 51, 52, 53, 59, 62, 109, 111, 112, 113, 114, 115, 123, 126, 127, 129, 130, 132, 134, 135], #[0, 0, 4, 8, 11033630824386508710627304699592720, 49000684201951002145450280864607358681120, 45299154366571572094600668990958447628386368, 0, 0, 0, 0, 2048, 0, 35184372097024, 4611686018427404288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 35201551958016, 44602256032386828298134543421205952921075712, 55752809406659556713940803192248166967672832, 0, 44602256032386818394614229138163719368343552, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 140737488355328, 0, 0, 49000660836615138738725953603273784033280, 4613937818241073152, 72139861787238954254235430286333742940160, 49000660836615138738725952477373877190656, 0, 0, 0, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 49000684201951002145450280864607358681120, 45299154366571572094600668990958447628386368, 11033630824386508710627304699592720, 49000684201951002145450280864607358681120, 45299154366571572094600668990958447628386368, 0, 0, 0, 0, 0, 0, 0, 55752809406659556713940803192248166967672832, 0, 0, 44602256032386818394614229138163719368343552, 55752809406659556713940803192248166967672832, 0, 44602256032386818394614229138163719368343552, 72139861787238954254235430286333742940160, 0, 49000660836615138738725952477373877190656, 0, 72139861787238954254235430286333742940160, 49000660836615138738725952477373877190656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051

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
    ((certificate.witnesses.toList.drop 51).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 51).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness051

def originalWitnessWindow051To052 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[8, 12, 34, 38], [1, 2, 4, 5, 11, 12, 13, 31, 33, 34, 43, 45, 47, 49, 50, 52, 53, 59, 60, 79, 80, 91, 92, 109, 110, 111, 113, 114, 123, 124, 130, 132, 134, 135, 137, 138, 143, 144], #[0, 2, 4, 0, 72139896186205642047468470567509319221300, 49000684201951002145450281990507265523748, 0, 0, 0, 0, 0, 2048, 1152921504606851072, 35184372097024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 22300766466178560651949841875082434177925120, 35201551958016, 0, 0, 0, 0, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 140737488355328, 0, 1153484454560268288, 49000660836615138738725953603273784033280, 0, 72139861787238954254235431552971138138112, 49000660836615138738725953603273784033280, 0, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33973823416805513781568455299759724977717250, 22649215611203675854378970199839818083467266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33451149699267840977924762812623649119404032, 22300766466178560651949841875082434177925120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 649037107316853453566312041152512, 22649215611203670901409887238704080722329600, 49000684201951002145450271857408103940096, 0, 72139896186205642047468455790073041911808, 49000684201951002145450271857408103940096, 0, 0, 0, 0, 0, 0, 0, 0, 33451149699267833550284527100341988987240448, 22300766466178555700189684733561325991493632, 0, 0, 0, 0, 0, 72139861787238954254235416775534860828672, 0, 49000660836615138738725943470174622449664, 0, 72139861787238954254235416775534860828672, 49000660836615138738725943470174622449664, 0, 33973823416805506352114830858056121083494400, 22649215611203670901409887238704080722329600, 0, 0, 0, 0, 33451149699267833550284527100341988987240448, 22300766466178555700189684733561325991493632, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052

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
    ((certificate.witnesses.toList.drop 52).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 52).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness052

def originalWitnessWindow052To053 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[8, 13, 14, 32, 33, 35], [2, 3, 4, 5, 6, 11, 13, 14, 31, 34, 35, 36, 37, 38, 43, 45, 47, 50, 51, 52, 54, 59, 61, 62, 109, 111, 112, 113, 114, 115, 123, 125, 126, 127, 128, 129, 130, 133, 134, 136], #[0, 0, 4, 8, 11033630824386508710627304699592720, 382841028121919178120624820731659681824, 696898334184753699986439852794728260042816, 0, 0, 0, 0, 2048, 0, 8192, 4611686018427404288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 17179869184, 44602256032386828298134543421205952921075712, 180775007426748558714917760266846339072, 382817662786055771396296433498178191360, 44602256032386818394614229138163719368343552, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 140737488355328, 0, 0, 2306968909120536576, 2251799813685248, 446136044493236316923707326835730937739739136, 0, 356909924498163200542048944267328531850067968, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 382841028121919178120624820731659681824, 696898334184753699986439852794728260042816, 11033630824386508710627304699592720, 382841028121919178120624820731659681824, 696898334184753699986439852794728260042816, 0, 0, 0, 0, 0, 0, 0, 180775007426748558714917760266846339072, 0, 382817662786055771396296433498178191360, 44602256032386818394614229138163719368343552, 180775007426748558714917760266846339072, 382817662786055771396296433498178191360, 44602256032386818394614229138163719368343552, 446136044493236316923707326835730937739739136, 0, 0, 356909924498163200542048944267328531850067968, 446136044493236316923707326835730937739739136, 0, 356909924498163200542048944267328531850067968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053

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
    ((certificate.witnesses.toList.drop 53).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 53).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness053

def originalWitnessWindow053To054 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[9, 12, 35, 38], [1, 3, 4, 6, 11, 12, 14, 31, 33, 35, 43, 46, 47, 49, 51, 52, 54, 59, 60, 79, 80, 91, 92, 109, 110, 112, 113, 115, 123, 124, 130, 133, 134, 136, 137, 138, 143, 144], #[0, 2, 0, 8, 447007167410325352503200638256522321882776792, 0, 357606822832353658691497076195975496384644168, 0, 0, 0, 0, 2048, 1152921504606851072, 0, 70368744194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 22300766466178600266031099007252330461528064, 0, 70403103916032, 0, 0, 0, 0, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 140737488355328, 0, 1153484454560268288, 0, 356909924498168904969749971590117442979889152, 446136044493243447458333610952766067167985664, 0, 356909924498168904969749971590117442979889152, 0, 0, 0, 0, 1729382256910270464, 1152921504606846976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33973823416805573217197450833390119499596162, 22649215611203715478131633888926747764719874, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33451149699267900399046648510878493544808448, 22300766466178600266031099007252330461528064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174224572512557606050267440837208651595904, 22649215611203715478131633888926739174785280, 0, 357606822832353658691497076175709298061476864, 447007167410325352503200638231611786443883648, 0, 357606822832353658691497076175709298061476864, 0, 0, 0, 0, 0, 0, 0, 33451149699267900399046648510878482807390208, 22300766466178600266031099007252321871593472, 0, 0, 0, 0, 0, 446136044493243447458333610927855531729092608, 0, 0, 356909924498168904969749971569851244656721920, 446136044493243447458333610927855531729092608, 0, 356909924498168904969749971569851244656721920, 33973823416805573217197450833390108762177920, 22649215611203715478131633888926739174785280, 0, 0, 0, 0, 33451149699267900399046648510878482807390208, 22300766466178600266031099007252321871593472, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054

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
    ((certificate.witnesses.toList.drop 54).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 54).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness054

def originalWitnessWindow054To055 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[4, 13, 30, 35], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 27, 30, 47, 50, 51, 52, 54, 59, 61, 109, 111, 112, 113, 114, 115, 116, 118, 120, 121, 130, 133, 134, 136], #[0, 0, 4, 8, 11033630824386508710627304699592720, 3014128326379467438361953119114362912, 357606822832347954242035384120123260110110784, 0, 0, 0, 0, 2048, 0, 2305843009213702144, 1073758208, 32768, 0, 0, 2990762990516060714033565885633134592, 1074266112, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 0, 0, 0, 0, 1207959552, 0, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 2306968909120536576, 356909924498163834367349058384281080015355904, 446136044493236316923707326835730937739739136, 0, 356909924498163200542048944267328531850067968, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 3014128326379467438361953119114362912, 357606822832347954242035384120123260110110784, 11033630824386508710627304699592720, 3014128326379467438361953119114362912, 357606822832347954242035384120123260110110784, 4403067736037533828993860887181787136, 0, 2990762990516060714033565885632872448, 0, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 0, 0, 0, 0, 0, 0, 0, 446136044493236316923707326835730937739739136, 0, 0, 356909924498163200542048944267328531850067968, 446136044493236316923707326835730937739739136, 0, 356909924498163200542048944267328531850067968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055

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
    ((certificate.witnesses.toList.drop 55).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 55).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness055

def originalWitnessWindow055To056 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[4, 13, 14, 30, 34, 39], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 27, 30, 31, 35, 47, 50, 51, 52, 53, 59, 61, 62, 79, 81, 91, 93, 109, 111, 112, 113, 114, 116, 118, 120, 121, 123, 126, 130, 132, 134, 135, 137, 139, 143, 145], #[0, 0, 4, 8, 34398966687793233039014538181083188, 23365335863406724328387233481490468, 0, 0, 0, 0, 0, 2048, 0, 2305843009213702144, 16384, 32768, 0, 0, 2990762990516060714033565885633134592, 1074266112, 4403067736037533828993860887182049280, 2990762990516060714033565885633134592, 0, 0, 0, 0, 0, 1207959552, 0, 0, 1073741824, 509728967085350129798116395101834611202228312, 0, 0, 0, 407784271145894053340137084009050722638757960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 1125899906842624, 4613937818241073152, 72139861787238954254235431412233649782784, 49000660836615138738725953603273784033280, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 509728967085350129798116395101834611202228312, 0, 407784271145894053340137084009050722638757960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 509728967085350129798116395101834611202228312, 0, 407784271145894053340137084009050722638757960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 23365335863406724328387233481490464, 407784271145893409454156151485201558531997760, 34398966687793233039014538181083184, 23365335863406724328387233481490464, 0, 4403067736037533828993860887181787136, 0, 2990762990516060714033565885632872448, 0, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 509728967085349324940640257117561485540720720, 0, 0, 407784271145893409454156151485201558531997760, 0, 0, 0, 72139861787238954254235430286333742940160, 0, 49000660836615138738725952477373877190656, 0, 72139861787238954254235430286333742940160, 49000660836615138738725952477373877190656, 0, 509728967085349324940640257117561485540720720, 0, 407784271145893409454156151485201558531997760, 0, 0, 0, 509728967085349324940640257117561485540720720, 0, 407784271145893409454156151485201558531997760, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056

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
    ((certificate.witnesses.toList.drop 56).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 56).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness056

def originalWitnessWindow056To057 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 149 42 := ⟨[4, 13, 14, 30, 34, 37], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 27, 30, 47, 50, 51, 52, 53, 59, 61, 62, 79, 81, 85, 87, 109, 111, 112, 113, 114, 116, 118, 119, 120, 121, 130, 132, 134, 135, 137, 139, 140, 142], #[0, 0, 4, 8, 34398966687793233039014538181083188, 23365335863406724328387233481490468, 0, 0, 0, 0, 0, 2048, 0, 2305843009213702144, 16384, 32768, 0, 0, 2990762990516060714033565885633134592, 524288, 4403067736037533828993860887182049280, 2990762990516060714033565885633134592, 0, 0, 0, 0, 0, 1207959552, 0, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 1125899906842624, 4613937818241073152, 72139861787238954254235431412233649782784, 49000660836615138738725953603273784033280, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7840113185453451499441097037433724959490136, 0, 6272090615343390674652154037990382614609992, 0, 0, 0, 6968990268371546478752586125970053738823680, 0, 5575192281158636972247862545966396005154816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710627304699592720, 0, 23365335863406724328387233481490464, 6272090615343390517491797488088589902282816, 34398966687793233039014538181083184, 23365335863406724328387233481490464, 0, 1412304745521473114960295001548914688, 0, 2990762990516060714033565885632872448, 5575192281158636817505357635293861642240000, 4403067736037533828993860887181787136, 2990762990516060714033565885632872448, 0, 0, 0, 0, 0, 0, 0, 0, 72139861787238954254235430286333742940160, 0, 49000660836615138738725952477373877190656, 0, 72139861787238954254235430286333742940160, 49000660836615138738725952477373877190656, 0, 7840113185453451302990651350056484069179472, 0, 6272090615343390517491797488088589902282816, 6968990268371546285324454987629385785278464, 0, 5575192281158636817505357635293861642240000, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 149) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 149).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057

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
    ((certificate.witnesses.toList.drop 57).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 57).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness057

def originalWitnessWindow057To058 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow058To082 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 58).take 24

theorem originalWitnessesChecked058To082 :
    (originalWitnessWindow058To082).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked058To082

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow082To106 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 82).take 24

theorem originalWitnessesChecked082To106 :
    (originalWitnessWindow082To106).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked082To106

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow106To130 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 106).take 24

theorem originalWitnessesChecked106To130 :
    (originalWitnessWindow106To130).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked106To130

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow130To154 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 130).take 24

theorem originalWitnessesChecked130To154 :
    (originalWitnessWindow130To154).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked130To154

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow154To178 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 154).take 24

theorem originalWitnessesChecked154To178 :
    (originalWitnessWindow154To178).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked154To178

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow178To202 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 178).take 24

theorem originalWitnessesChecked178To202 :
    (originalWitnessWindow178To202).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked178To202

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow202To226 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 202).take 24

theorem originalWitnessesChecked202To226 :
    (originalWitnessWindow202To226).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked202To226

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow226To250 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 226).take 24

theorem originalWitnessesChecked226To250 :
    (originalWitnessWindow226To250).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked226To250

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow250To274 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 250).take 24

theorem originalWitnessesChecked250To274 :
    (originalWitnessWindow250To274).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked250To274

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow274To298 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 274).take 24

theorem originalWitnessesChecked274To298 :
    (originalWitnessWindow274To298).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked274To298

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow298To322 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 298).take 24

theorem originalWitnessesChecked298To322 :
    (originalWitnessWindow298To322).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked298To322

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow322To346 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 322).take 24

theorem originalWitnessesChecked322To346 :
    (originalWitnessWindow322To346).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked322To346

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow346To370 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 346).take 24

theorem originalWitnessesChecked346To370 :
    (originalWitnessWindow346To370).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked346To370

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow370To394 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 370).take 24

theorem originalWitnessesChecked370To394 :
    (originalWitnessWindow370To394).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked370To394

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow394To418 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 394).take 24

theorem originalWitnessesChecked394To418 :
    (originalWitnessWindow394To418).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked394To418

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow418To442 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 418).take 24

theorem originalWitnessesChecked418To442 :
    (originalWitnessWindow418To442).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked418To442

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow442To466 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 442).take 24

theorem originalWitnessesChecked442To466 :
    (originalWitnessWindow442To466).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked442To466

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow466To490 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 466).take 24

theorem originalWitnessesChecked466To490 :
    (originalWitnessWindow466To490).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked466To490

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow490To514 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 490).take 24

theorem originalWitnessesChecked490To514 :
    (originalWitnessWindow490To514).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked490To514

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow514To538 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 514).take 24

theorem originalWitnessesChecked514To538 :
    (originalWitnessWindow514To538).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked514To538

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow538To562 :
    List (BaseCocycleCoordinateWitness 13 149 42) :=
  (certificate.witnesses.toList.drop 538).take 24

theorem originalWitnessesChecked538To562 :
    (originalWitnessWindow538To562).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked538To562

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial137
