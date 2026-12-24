module

public import R865MarkedCore151Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[8, 26, 31, 34], [2, 3, 4, 5, 11, 13, 14, 27, 30, 31, 39, 41, 43, 46, 47, 48, 49, 55, 58, 75, 77, 78, 80, 87, 89, 93, 95, 96, 98, 105, 107, 108, 109, 110, 112, 115, 119, 121, 123, 124, 126, 128, 129, 131], #[0, 0, 4, 264452523040700131966986, 35226691823718257709016749095832780852, 23927564257619948632539684605836394532, 0, 0, 0, 0, 0, 2048, 0, 2199023263744, 554599253220394976726053048320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 4764337366861753263266130468533518204928, 0, 0, 0, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 0, 23926103924128485712269160403743801344, 623921779800192122441208692736, 35224541888300270631951810687196463104, 23926103924128485712269160403743801344, 0, 0, 0, 0, 0, 554597137600246679922016256000, 0, 0, 554597137600210651124997292032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 554599253220394976726053048320, 0, 554599253220394976726053048320, 0, 0, 0, 0, 0, 0, 4764337366861753263266130468533518204928, 0, 4764337366861753263266130468533518204928, 0, 0, 0, 623921779800192122441208692736, 0, 623921779800192122441208692736, 554597137600210651124997292032, 0, 554597137600210651124997292032, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539614237092216864, 5359834510768933717239884067989081817152, 35226691823718257709016669930995580976, 23927564257619948632539614237092216864, 0, 4764425635907265157801440779232188825600, 0, 0, 4764337366860670065731755760790297116672, 0, 0, 0, 35224541888300270631951731522359263232, 0, 23926103924128485712269090034999623680, 0, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 5359834510768933717239884067989081817152, 0, 5359834510768933717239884067989081817152, 4764337366860670065731755760790297116672, 0, 4764337366860670065731755760790297116672, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[65]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness065
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065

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
    ((certificate.witnesses.toList.drop 65).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 65).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness065

def originalWitnessWindow065To066 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 65).take 1

theorem originalWitnessesChecked065To066 :
    (originalWitnessWindow065To066).all originalWitnessChecker = true :=
  OriginalBitwiseWitness065.archivedCoordinatePassed

#print axioms originalWitnessesChecked065To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 19, 20, 26], [2, 3, 7, 9, 10, 11, 13, 14, 43, 46, 47, 51, 53, 55, 58, 59, 62, 63, 67, 70, 71, 73, 75, 77, 78, 80, 93, 95, 96, 98], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 9007199254741504, 1180591620717411304448, 2048, 0, 9444732965739290435584, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 356526731314477890284587843584, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 576460752303423488, 0, 0, 9449344651757717815296, 1189814992754266079232, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 445660114194995140742713722888, 0, 356528091356024956742409404424, 396142323728920465427358828544, 0, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061307670436773888, 0, 356526731314477890284587843584, 396140812571645947140890427392, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[66]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness066
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066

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
    ((certificate.witnesses.toList.drop 66).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 66).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness066

def originalWitnessWindow066To067 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 66).take 1

theorem originalWitnessesChecked066To067 :
    (originalWitnessWindow066To067).all originalWitnessChecker = true :=
  OriginalBitwiseWitness066.archivedCoordinatePassed

#print axioms originalWitnessesChecked066To067

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[16, 20, 24, 29], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 39, 42, 59, 62, 63, 64, 66, 71, 73, 75, 77, 78, 80, 87, 89, 90, 92, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 0, 4, 8, 16, 167451573687748191020108515207282720, 73786976294838206528, 0, 0, 0, 0, 2048, 0, 9444732965739290435584, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 5570730176784215637240053760, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 6965112772914102068668549128, 0, 5572090218331282095061614600, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996391600128, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377054728177844276, 0, 188383020398716714897622079608193060, 0, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 275191733502345864312116319541526528, 0, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[67]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness067
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067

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
    ((certificate.witnesses.toList.drop 67).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 67).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness067

def originalWitnessWindow067To068 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 67).take 1

theorem originalWitnessesChecked067To068 :
    (originalWitnessWindow067To068).all originalWitnessChecker = true :=
  OriginalBitwiseWitness067.archivedCoordinatePassed

#print axioms originalWitnessesChecked067To068

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 12, 15, 17, 27, 35, 36], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 47, 51, 54, 59, 61, 62, 64, 65, 67, 68, 71, 72, 75, 76, 77, 78, 79, 93, 94, 95, 99, 100, 102, 103, 105, 106, 108, 119, 120, 122, 126, 127, 128, 132, 133, 134], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 128, 295147905179352826112, 0, 18014398509483008, 2048, 10141205411011111502157858213888, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 140737488355328, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 340010386766614455388160, 680020773533228910776320, 22118353850217528216475374299069854793728, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5444517870824147098242577127498047291392, 10889035741648294196485154254996094582784, 21778071483296588392970452625180265021440, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 5530253117117093719358600306191180498944, 11060506234234187438717200629974547042304, 0, 22123671086719221538393716451204485103616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5445182484822039556179029039824280485888, 10890364969644079112358058097240747016192, 0, 21783388395279728056462067994158874755072, 0, 0, 0, 5529588462554382054118807545970444732416, 11059176925108764108237615091940889464832, 22118353850217528216475374299069854793728, 0, 0, 0, 5444517870824147098242577127498047291392, 10889035741648294196485154254996094582784, 21778071483296588392970452625180265021440]⟩

theorem originalAddress : certificate.witnesses[68]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness068
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068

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
    ((certificate.witnesses.toList.drop 68).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 68).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness068

def originalWitnessWindow068To069 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 68).take 1

theorem originalWitnessesChecked068To069 :
    (originalWitnessWindow068To069).all originalWitnessChecker = true :=
  OriginalBitwiseWitness068.archivedCoordinatePassed

#print axioms originalWitnessesChecked068To069

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 12, 18, 27, 28, 36], [1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 43, 45, 47, 51, 52, 54, 59, 61, 62, 63, 67, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 93, 95, 99, 100, 101, 102, 103, 104, 105, 108, 119, 122, 126, 128, 132, 134], #[0, 2, 2230326650661945477006, 8, 0, 0, 0, 128, 4503599627370752, 2213609288845146195840, 18014398509483008, 5704428043399178775536745842688, 11408856086799510472578098532352, 0, 22817712183048365596913914888192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 140737488355328, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 2230326650661945475072, 22817710823006818530456093327360, 0, 0, 0, 2213609288845146193920, 0, 2213609288845146193920, 0, 5704427703388792008922290454528, 11408855406778736939349187756032, 0, 22817710823006818530456093327360, 340010386766614455388160, 11408856086797204629568884838400, 1360041547066457821560832, 5704428043398602314784442419200, 11408856086797204629568884838400, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27222589354120735491213029752678312312832, 0, 21778071483296588392970452625180265021440, 0, 0, 0, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 27653924203836315257752316757395665602568, 0, 0, 22123671086719221538393716451204485103624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27228570880101767612641097033983155240960, 0, 0, 21783388395279728056462067994158874755072, 0, 0, 0, 27647942312771910270594181845040299526144, 0, 22118353850217528216475374299069854793728, 0, 0, 0, 27222589354120735491213029752678312312832, 0, 21778071483296588392970452625180265021440]⟩

theorem originalAddress : certificate.witnesses[69]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness069
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069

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
    ((certificate.witnesses.toList.drop 69).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 69).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness069

def originalWitnessWindow069To070 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 69).take 1

theorem originalWitnessesChecked069To070 :
    (originalWitnessWindow069To070).all originalWitnessChecker = true :=
  OriginalBitwiseWitness069.archivedCoordinatePassed

#print axioms originalWitnessesChecked069To070

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 12, 17, 20, 22, 32, 35], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 45, 47, 48, 50, 51, 54, 59, 61, 62, 67, 68, 71, 73, 75, 76, 77, 78, 80, 81, 83, 84, 86, 93, 94, 105, 106, 108, 109, 111, 119, 120, 122, 123, 125, 126, 127, 132, 133], #[0, 2, 4, 8, 16, 2097184, 42537892013546575346737217077042479168, 128, 295147905179352826112, 0, 18014398509483008, 2048, 0, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 2359296, 87042659012253300646477824, 3145728, 2097152, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 140737488355328, 53169119831396634916153689786097336320, 0, 42535295865117307932922951828877869056, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 340010386766614455388160, 11059176925108764108237615091940889464832, 88402700559319758467514368, 98225222843688620520392704, 0, 78580178274950896423026688, 108803323765316625799053312, 0, 87042659012253300645953536, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664654562711665239792760220735766528, 11060506234234186758696427096745636265984, 0, 47855128515239897265079369211672788992, 53172365016933219183421521346303098880, 0, 42537892013546575346737217077042479104, 0, 0, 0, 0, 0, 0, 0, 664613997892457936451912326233194496, 10890364969644079112358058097240747016192, 0, 47852207848256971424538320807487602688, 53169119831396634916153689786097336320, 0, 42535295865117307932922951828877869056, 16588765387663145142325262338067968032768, 11059176925108763428216841558711978688512, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0]⟩

theorem originalAddress : certificate.witnesses[70]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness070
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070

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
    ((certificate.witnesses.toList.drop 70).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 70).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness070

def originalWitnessWindow070To071 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 70).take 1

theorem originalWitnessesChecked070To071 :
    (originalWitnessWindow070To071).all originalWitnessChecker = true :=
  OriginalBitwiseWitness070.archivedCoordinatePassed

#print axioms originalWitnessesChecked070To071

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 17, 19, 26, 28, 35], [1, 2, 3, 7, 8, 9, 10, 11, 14, 43, 45, 46, 47, 51, 53, 55, 58, 59, 61, 63, 67, 68, 70, 71, 74, 75, 76, 77, 78, 80, 93, 94, 95, 96, 98, 99, 101, 102, 104, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 34032083902924686, 8, 0, 0, 0, 128, 295147905179352826112, 33776997205280640, 1180591620717411304448, 1700051933833072276949000, 0, 0, 1360041547066457821560840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 34032083902922752, 21783388395279728056462067994158874755072, 0, 0, 0, 33776997205278720, 0, 33776997205278720, 0, 27227906266103875154704645121656922046464, 0, 0, 21783388395279728056462067994158874755072, 576460752303423488, 0, 297453748188566519808, 0, 9223372036854775808, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 28522138526395034078626080358400, 0, 0, 22817710823006818530456093327360, 340010386766614455388160, 11059176925108764108237615091940889464832, 1360041547066457821560832, 1700051933833072276948992, 0, 1360041547066457821560832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5444517870824147098242577127498047291392, 10889035741648294196485154254996094582784, 21778071483296588392970452625180265021440, 27222589354120735491213029752678312312832, 0, 21778071483296588392970452625180265021440, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 16590759351351281158075800936165727541250, 11060506234234187438717200629974547042306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537087137065027502080, 10890364969644079112358058097240747016192, 0, 0, 0, 0, 0, 16588765387663146162356422637911334197248, 11059176925108764108237615091940889464832, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0]⟩

theorem originalAddress : certificate.witnesses[71]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness071
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071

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
    ((certificate.witnesses.toList.drop 71).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 71).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness071

def originalWitnessWindow071To072 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 71).take 1

theorem originalWitnessesChecked071To072 :
    (originalWitnessWindow071To072).all originalWitnessChecker = true :=
  OriginalBitwiseWitness071.archivedCoordinatePassed

#print axioms originalWitnessesChecked071To072

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 13, 17, 18, 27, 35], [1, 2, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 57, 59, 61, 62, 67, 68, 69, 71, 72, 75, 76, 78, 79, 93, 94, 99, 100, 102, 103, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 4, 0, 0, 0, 0, 128, 295147905179352826112, 512, 0, 2048, 10141205411011111502157858213888, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358062600840374386688, 70368744177664, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 594907496377133039616, 0, 0, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 1020031160299843366164482, 680020773533228910776322, 0, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16334882840468226210600639728338421678080, 10890364969644079112358062600840374386688, 0, 0, 0, 0, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 16590759351351281158075807691565168597378, 11060506234234187438717205133574174413058, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537093892464468557824, 10890364969644079112358062600840374386688, 0, 0, 0, 0, 0, 16590094696788569492836012679544619145474, 11060506234234187438717205133574174413058, 0, 0, 0, 0, 16334882840468226210600639728338421678080, 10890364969644079112358062600840374386688, 0]⟩

theorem originalAddress : certificate.witnesses[72]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness072
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072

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
    ((certificate.witnesses.toList.drop 72).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 72).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness072

def originalWitnessWindow072To073 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 72).take 1

theorem originalWitnessesChecked072To073 :
    (originalWitnessWindow072To073).all originalWitnessChecker = true :=
  OriginalBitwiseWitness072.archivedCoordinatePassed

#print axioms originalWitnessesChecked072To073

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 13, 15, 17, 27, 35], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 57, 59, 61, 62, 64, 65, 67, 68, 71, 72, 75, 76, 78, 79, 93, 94, 99, 100, 102, 103, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 4, 0, 12604314349114354576052, 10076533950263842578980, 0, 128, 295147905179352826112, 9007199254741504, 0, 2048, 10141205411011111502157858213888, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358062600840374386688, 70368744177664, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 10076533950263842570240, 0, 12604314349114354565120, 10076533950263842570240, 0, 442721857769029238784, 295147905179352825856, 0, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 1020031160299843366164482, 680020773533228910776322, 0, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16334882840468226210600639728338421678080, 10890364969644079112358062600840374386688, 0, 0, 0, 0, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 16590759351351281158075807691565168597378, 11060506234234187438717205133574174413058, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537093892464468557824, 10890364969644079112358062600840374386688, 0, 0, 0, 0, 0, 16590094696788569492836012679544619145474, 11060506234234187438717205133574174413058, 0, 0, 0, 0, 16334882840468226210600639728338421678080, 10890364969644079112358062600840374386688, 0]⟩

theorem originalAddress : certificate.witnesses[73]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness073
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 73).take 1

theorem originalWitnessesChecked073To074 :
    (originalWitnessWindow073To074).all originalWitnessChecker = true :=
  OriginalBitwiseWitness073.archivedCoordinatePassed

#print axioms originalWitnessesChecked073To074

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 16, 18, 19, 31, 36], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 53, 59, 62, 63, 64, 66, 67, 69, 70, 75, 77, 93, 95, 105, 107, 108, 109, 110, 119, 121, 122, 123, 124, 126, 128, 132, 134], #[0, 0, 4, 8, 16, 21268946006773287673368608538521239584, 73786976294838206528, 128, 0, 512, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 21825923691144845364395008960386262106112, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 27707096568853248476935758544940291869912, 0, 22166208978732768113740471682680037065800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27281739999933164247557270989967575744512, 0, 21825923691144845364395008960386262106112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11299127566098309076477064489996386320, 0, 23927564257619948632539684605836394528, 22166208978732766753698924616222215503936, 31903419010159931510052912807781859376, 21268946006773287673368608538521239584, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682650283452661760, 0, 23926103924128485712269160403743801344, 21825923691144845364395008960386262106112, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 27707096568853246776883824711868014919760, 0, 22166208978732766753698924616222215503936, 0, 0, 0, 27281739999933164247557270989967575744512, 0, 21825923691144845364395008960386262106112]⟩

theorem originalAddress : certificate.witnesses[74]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness074
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 74).take 1

theorem originalWitnessesChecked074To075 :
    (originalWitnessWindow074To075).all originalWitnessChecker = true :=
  OriginalBitwiseWitness074.archivedCoordinatePassed

#print axioms originalWitnessesChecked074To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 16, 18, 19, 31, 36], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 43, 45, 46, 47, 48, 49, 51, 52, 59, 62, 63, 64, 66, 67, 69, 70, 75, 77, 93, 95, 105, 107, 108, 109, 110, 119, 121, 122, 123, 124, 126, 128, 132, 134], #[0, 34032083902924686, 4, 8, 16, 21268946006773287673368608538521239584, 73786976294838206528, 128, 33776997205280640, 590295810358705652224, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 34032083902922752, 23926103924128485712269160403743801344, 21825923691144845364395008960386262106112, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 33776997205278720, 33776997205278720, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 27707096568853248476935758544940291869912, 0, 22166208978732768113740471682680037065800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27281739999933164247557270989967575744512, 0, 21825923691144845364395008960386262106112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11299127566098309076477064489996386320, 0, 23927564257619948632539684605836394528, 22166208978732766753698924616222215503936, 31903419010159931510052912807781859376, 21268946006773287673368608538521239584, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682650283452661760, 0, 23926103924128485712269160403743801344, 21825923691144845364395008960386262106112, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 27707096568853246776883824711868014919760, 0, 22166208978732766753698924616222215503936, 0, 0, 0, 27281739999933164247557270989967575744512, 0, 21825923691144845364395008960386262106112]⟩

theorem originalAddress : certificate.witnesses[75]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness075
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 75).take 1

theorem originalWitnessesChecked075To076 :
    (originalWitnessWindow075To076).all originalWitnessChecker = true :=
  OriginalBitwiseWitness075.archivedCoordinatePassed

#print axioms originalWitnessesChecked075To076

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 11, 16, 17, 18, 21, 22, 31, 35], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 22, 23, 24, 26, 43, 45, 46, 48, 49, 51, 53, 59, 61, 62, 63, 64, 66, 67, 68, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 93, 94, 105, 106, 107, 109, 110, 119, 120, 121, 123, 124, 126, 127, 132, 133], #[0, 2, 4, 8, 16, 21268946006773287673368608538521239584, 64, 128, 295147905179352826112, 512, 0, 22100675139829939608520704, 44201350279659879217106944, 0, 88402700559319758468038656, 32768, 0, 43521329506126650306330624, 0, 524288, 5242880, 0, 4194304, 21760664753063325153132544, 43521329506126650306330624, 0, 87042659012253300646477824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 70368744177664, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455388160, 680020773533228910776320, 88402700559319758467514368, 22100675139829939608487936, 44201350279659879216975872, 88402700559319758467514368, 21760664753063325153099776, 43521329506126650306199552, 87042659012253300645953536, 21760664753063325153099776, 43521329506126650306199552, 87042659012253300645953536, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 664654562711665239792760220735766528, 11060506234234186758696427096745636265984, 23927564257619948632539684605836394496, 0, 31903419010159931510052912807781859328, 21268946006773287673368608538521239552, 0, 0, 0, 0, 0, 0, 0, 0, 664613997892457936451912326233194496, 10890364969644079112358058097240747016192, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 16588765387663145142325262338067968032768, 11059176925108763428216841558711978688512, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0]⟩

theorem originalAddress : certificate.witnesses[76]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness076
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 76).take 1

theorem originalWitnessesChecked076To077 :
    (originalWitnessWindow076To077).all originalWitnessChecker = true :=
  OriginalBitwiseWitness076.archivedCoordinatePassed

#print axioms originalWitnessesChecked076To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 11, 15, 17, 21, 26], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 22, 23, 24, 43, 46, 47, 51, 53, 55, 58, 59, 61, 62, 64, 65, 67, 68, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 93, 95, 96, 98], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 128, 295147905179352826112, 9007199254741504, 0, 340010386766614455388160, 44201350279659879216975872, 0, 22118353850217528216475374299069854793728, 32768, 0, 43521329506126650306330624, 0, 4718592, 5242880, 0, 4194304, 65281994259189975459299328, 43521329506126650306199552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 21783388395279728056462067994158874755072, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 27222589354120735491213029752678312312832, 0, 0, 21778071483296588392970452625180265021440, 576460752303423488, 0, 297453748188566519808, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 44201350279659879216975872, 22118353850217528216475374299069854793728, 340010386766614455388160, 44201350279659879216975872, 22118353850217528216475374299069854793728, 65281994259189975459299328, 43521329506126650306199552, 0, 65281994259189975459299328, 43521329506126650306199552, 0, 0, 0, 0, 0, 0, 0, 27222589354120735491213029752678312312832, 0, 21778071483296588392970452625180265021440, 27222589354120735491213029752678312312832, 0, 21778071483296588392970452625180265021440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[77]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness077
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 77).take 1

theorem originalWitnessesChecked077To078 :
    (originalWitnessWindow077To078).all originalWitnessChecker = true :=
  OriginalBitwiseWitness077.archivedCoordinatePassed

#print axioms originalWitnessesChecked077To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 17, 20, 25], [1, 2, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 56, 59, 61, 62, 67, 68, 71, 73, 75, 76, 78, 79, 93, 94, 96, 97], #[0, 2, 4, 0, 0, 0, 0, 128, 295147905179352826112, 9007199254741504, 0, 2048, 158456929491510540095713185792, 9444732965739290435584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 267396068516910569593098999810, 178264045677940385592794681346, 0, 237685394237265810143569778688, 158456929491510540095713185792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750269749732835328, 178263365657166852363883905024, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[78]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness078
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 78).take 1

theorem originalWitnessesChecked078To079 :
    (originalWitnessWindow078To079).all originalWitnessChecker = true :=
  OriginalBitwiseWitness078.archivedCoordinatePassed

#print axioms originalWitnessesChecked078To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 10, 19, 20, 21, 31], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 22, 23, 24, 43, 45, 46, 48, 49, 51, 52, 59, 62, 63, 67, 70, 71, 73, 75, 76, 78, 79, 81, 82, 84, 85, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 2, 4, 8, 16, 21268946006773287673368608538521239584, 4194368, 128, 4503599627370752, 0, 1180591620717411304448, 2048, 39290089137475448194732032, 9444732965739290435584, 0, 32768, 0, 43521329506126650306330624, 0, 4718592, 5242880, 0, 4194304, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 1189814992754266079232, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709016749095832780852, 0, 23927564257619948632539684605836394532, 0, 31903419010159931510052912807781859376, 21268946006773287673368608538521239584, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631951810687196463104, 0, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[79]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness079
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 79).take 1

theorem originalWitnessesChecked079To080 :
    (originalWitnessWindow079To080).all originalWitnessChecker = true :=
  OriginalBitwiseWitness079.archivedCoordinatePassed

#print axioms originalWitnessesChecked079To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 7, 15, 17, 23], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 29, 31, 35, 38, 39, 40, 59, 61, 62, 64, 65, 67, 68, 75, 76, 78, 79, 87, 88, 90, 91], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 128, 295147905179352826112, 0, 274877907968, 2048, 2476484541480568963897233408, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 4179067663748459921089239042, 2786045109165639947482304514, 0, 3714726812220853445845850112, 2476484541480568963897233408, 0, 0, 0, 0, 0, 0, 0, 4178047632588160077723074560, 2785365088392106718571528192, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[80]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness080
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 80).take 1

theorem originalWitnessesChecked080To081 :
    (originalWitnessWindow080To081).all originalWitnessChecker = true :=
  OriginalBitwiseWitness080.archivedCoordinatePassed

#print axioms originalWitnessesChecked080To081

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 13, 17, 18, 25, 27], [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 43, 45, 46, 47, 51, 54, 55, 56, 57, 59, 61, 62, 67, 68, 69, 71, 72, 75, 76, 78, 79, 93, 94, 96, 97, 99, 100, 102, 103], #[0, 2, 4, 34032083902924686, 0, 0, 0, 128, 295147905179352826112, 590295810358705652224, 33776997205280640, 2048, 604462909807314587357184, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 144185556820033536, 34032083902922752, 0, 0, 0, 33776997205278720, 0, 0, 33776997205278720, 36028797018963968, 158456325028600732781125828608, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 594907496377133039616, 0, 0, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 1020031160299843366164482, 680020773533228910776322, 0, 906694364710971881035776, 604462909807314587357184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750260953639813120, 178263365657166852363883905024, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[81]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness081
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 81).take 1

theorem originalWitnessesChecked081To082 :
    (originalWitnessWindow081To082).all originalWitnessChecker = true :=
  OriginalBitwiseWitness081.archivedCoordinatePassed

#print axioms originalWitnessesChecked081To082

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 13, 18, 28], [2, 3, 7, 9, 10, 11, 13, 14, 43, 46, 47, 51, 54, 55, 57, 59, 62, 63, 67, 69, 71, 74, 75, 77, 78, 80, 99, 101, 102, 104], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 18014398509483008, 2048, 0, 144115188075864064, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 0, 594907496377133039616, 22817710823006818530456093327360, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 28522140226447544372450660730888, 0, 22817712183048365596913914888200, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395610539378383781888, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[82]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness082
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 82).take 1

theorem originalWitnessesChecked082To083 :
    (originalWitnessWindow082To083).all originalWitnessChecker = true :=
  OriginalBitwiseWitness082.archivedCoordinatePassed

#print axioms originalWitnessesChecked082To083

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 13, 18, 27], [1, 2, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 52, 55, 57, 59, 61, 62, 67, 69, 71, 72, 75, 76, 78, 79, 99, 100, 102, 103], #[0, 2, 4, 0, 0, 0, 0, 128, 4503599627370752, 590295810358705652224, 0, 2048, 10141205411011111502157858213888, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 144185556820033536, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 11408855406778736939349187756032, 594907496377133039616, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[83]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness083
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 83).take 1

theorem originalWitnessesChecked083To084 :
    (originalWitnessWindow083To084).all originalWitnessChecker = true :=
  OriginalBitwiseWitness083.archivedCoordinatePassed

#print axioms originalWitnessesChecked083To084

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 10, 32, 33], [1, 3, 4, 6, 7, 8, 10, 27, 29, 31, 35, 38, 43, 45, 47, 48, 50, 51, 52, 75, 76, 87, 88, 105, 106, 108, 109, 111, 112, 113, 119, 122, 123, 125, 126, 127, 129, 130], #[0, 2, 0, 8, 27707096568853248476935738278741968701528, 0, 22166208978732768113740453668281527582792, 128, 4503599627370752, 0, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1361139852280256288597147597438302814208, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 21825923691144845364394990945987752624128, 27281739999933164247557250723769252577280, 0, 21825923691144845364394990945987752624128, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2296921675305546922434435195258020042754, 1531281116870364614956290130172102840322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2041709778420384432895721396157320003584, 1361139852280256288597147597438302814208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 1531281116870364614956290130171565969408, 0, 22166208978732768113740452401644132384768, 27707096568853248476935736721833503770624, 0, 22166208978732768113740452401644132384768, 2041709778420384432895721396156648914944, 1361139852280256288597147597437765943296, 0, 0, 0, 0, 0, 27281739999933164247557249166860787646464, 0, 0, 21825923691144845364394989679350357426176, 27281739999933164247557249166860787646464, 0, 21825923691144845364394989679350357426176, 2296921675305546922434435195257348954112, 1531281116870364614956290130171565969408, 0, 2041709778420384432895721396156648914944, 1361139852280256288597147597437765943296, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[84]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness084
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 84).take 1

theorem originalWitnessesChecked084To085 :
    (originalWitnessWindow084To085).all originalWitnessChecker = true :=
  OriginalBitwiseWitness084.archivedCoordinatePassed

#print axioms originalWitnessesChecked084To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 10, 19, 20, 21, 32], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 43, 45, 47, 48, 50, 51, 52, 59, 62, 63, 67, 70, 71, 73, 75, 76, 78, 79, 81, 82, 84, 85, 105, 108, 109, 111, 119, 122, 123, 125], #[0, 2, 4, 8, 16, 2097184, 42537892013546575346737217077042479168, 128, 4503599627370752, 0, 1180591620717411304448, 2048, 39290089137475448194732032, 9444732965739290435584, 0, 32768, 0, 43521329506126650306330624, 2359296, 0, 3145728, 2097152, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 47852207848256971424538320807487602688, 53169119831396634916153689786097336320, 0, 42535295865117307932922951828877869056, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 1189814992754266079232, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59154256081338206341556433701669175384, 0, 0, 47855128515239897265079369211672789064, 53172365016933219183421521346303098960, 0, 42537892013546575346737217077042479168, 0, 0, 0, 0, 0, 0, 0, 59150645812428756344220971090940264448, 0, 0, 47852207848256971424538320807487602688, 53169119831396634916153689786097336320, 0, 42535295865117307932922951828877869056, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[85]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness085
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 85).take 1

theorem originalWitnessesChecked085To086 :
    (originalWitnessWindow085To086).all originalWitnessChecker = true :=
  OriginalBitwiseWitness085.archivedCoordinatePassed

#print axioms originalWitnessesChecked085To086

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 12, 15, 17, 25], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 47, 51, 54, 55, 56, 59, 61, 62, 64, 65, 67, 68, 75, 76, 78, 79, 93, 94, 96, 97], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 128, 295147905179352826112, 0, 18014398509483008, 2048, 158456929491510540095713185792, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 576460752303423488, 0, 297453748188566519808, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 267396068516910569593098999810, 178264045677940385592794681346, 0, 237685394237265810143569778688, 158456929491510540095713185792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750269749732835328, 178263365657166852363883905024, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[86]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness086
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 86).take 1

theorem originalWitnessesChecked086To087 :
    (originalWitnessWindow086To087).all originalWitnessChecker = true :=
  OriginalBitwiseWitness086.archivedCoordinatePassed

#print axioms originalWitnessesChecked086To087

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 7, 12, 29, 35, 36], [1, 2, 3, 4, 5, 7, 8, 10, 27, 29, 30, 31, 32, 33, 35, 36, 38, 43, 45, 47, 51, 54, 75, 76, 77, 93, 94, 95, 105, 106, 107, 108, 109, 110, 112, 114, 116, 117, 119, 120, 122, 126, 127, 128, 132, 133, 134], #[0, 2, 5360111852447605208063340866932299561086, 8, 5360111852447605208063340866932299561086, 5360111852447605208063340866932299561086, 0, 128, 68719476992, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 4764612558603921189405440255023690809344, 277025390592, 4764612558603921189405440255023690809344, 4764612558603921189405440255023690809344, 0, 34359738368, 68719476736, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 140737488355328, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5530253117117093719358600306191180498944, 11060506234234187438717200629974547042304, 22166208978732768113740453668281527582720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5445182484822039556179029039824280485888, 10890364969644079112358058097240747016192, 21825923691144845364394990945987752624128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 5360111852447605208063340866898342475776, 22166208978732768113740452401644132384768, 5360111852447605208063340866898342475776, 5360111852447605208063340866898342475776, 0, 4764612558603921189405440254989733724160, 0, 4764612558603921189405440254989733724160, 0, 4764612558603921189405440254989733724160, 4764612558603921189405440254989733724160, 0, 5445182484822039556179029031028187463680, 10890364969644079112358058062056374927360, 0, 21825923691144845364394989679350357426176, 0, 0, 0, 5530253117117093719358600297395087476736, 11060506234234187438717200594790174953472, 22166208978732768113740452401644132384768, 0, 0, 0, 5445182484822039556179029031028187463680, 10890364969644079112358058062056374927360, 21825923691144845364394989679350357426176]⟩

theorem originalAddress : certificate.witnesses[87]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness087
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 87).take 1

theorem originalWitnessesChecked087To088 :
    (originalWitnessWindow087To088).all originalWitnessChecker = true :=
  OriginalBitwiseWitness087.archivedCoordinatePassed

#print axioms originalWitnessesChecked087To088

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151
