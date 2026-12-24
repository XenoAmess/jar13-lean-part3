module

public import R865MarkedCore150Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 11, 13, 16, 17, 23, 24, 31], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 27, 29, 30, 31, 32, 33, 39, 40, 42, 43, 45, 46, 51, 52, 53, 55, 57, 59, 61, 63, 64, 66, 67, 68, 75, 76, 77, 78, 79, 80, 87, 88, 89, 90, 91, 92, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 2, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 128, 256, 9007199254741504, 0, 2048, 2476484541480568963897233408, 144115188075864064, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 2785365088392106718571528192, 23926103924128485712268527094709878784, 5570730176784215637240053760, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 1237940039285380824654938112, 2475880078570761649309876224, 0, 4951760157141525497643008000, 8796093022208, 0, 4538783999459328, 70368744177664, 0, 0, 0, 0, 2251799813685248, 4503599627370496, 9007199254740992, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 297453748188566519808, 0, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 1393022554582819973606934528, 2786045109165639947482304512, 5572090218331282095061614592, 1238242270740284481948616704, 2476484541480568963897233408, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 1392682544196053359151546368, 2785365088392106718571528192, 5570730176784215637240053760, 1237940039285380824654938112, 2475880078570761649309876224, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709015825520158310452, 0, 23927564257619948632539051296802471972, 0, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887111521992704, 0, 23926103924128485712268527094709878784, 0, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 15, 28, 30], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 59, 62, 63, 64, 65, 71, 74, 75, 77, 78, 80, 99, 101, 102, 104, 105, 108, 109, 111, 112, 115, 116, 118], #[0, 0, 4, 8, 16, 36893488147419103264, 334903147375496382040217013238890560, 0, 0, 0, 0, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 0, 33816576, 373845373814507589254195735708565504, 415383748682786210282439706342850560, 0, 332306998946228968225951765074280448, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 41505174165846491136, 22817710823006818530456093327360, 55340232221128654848, 36893488147419103232, 0, 0, 0, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 28522140226447544372450660730888, 0, 22817712183048365596913914888200, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395610539378383781888, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 465724689319049656274676784035299416, 0, 0, 376766040797433429795244139893751880, 418628934219370477550271266548613200, 0, 334903147375496382040217013238890560, 462114420409599658939214173306388480, 0, 0, 373845373814507589254195735708565504, 415383748682786210282439706342850560, 0, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 13, 17, 18, 20, 23], [1, 2, 7, 8, 9, 11, 12, 13, 27, 29, 39, 40, 43, 45, 46, 51, 52, 55, 57, 59, 61, 62, 67, 68, 69, 71, 73, 75, 76, 78, 79, 87, 88, 90, 91], #[0, 2, 4, 0, 0, 0, 0, 128, 256, 590295810358705652224, 0, 2048, 10302176301744510664721901293568, 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17384922508311286867917759748098, 0, 11589948338874575558310860296194, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15453264452616765997082851940352, 10302176301744510664721901293568, 0, 0, 8796093022208, 0, 4538783999459328, 144185556820033536, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 297453748188566519808, 4611686018427387904, 0, 0, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 17384922508311286867917759748098, 11589948338874575558310860296194, 0, 15453264452616765997082851940352, 10302176301744510664721901293568, 0, 0, 0, 0, 0, 0, 0, 17384922508311286867917759748098, 11589948338874575558310860296194, 0, 15453264452616765997082851940352, 10302176301744510664721901293568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 10, 17, 18, 20, 23, 24, 31], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 27, 29, 30, 31, 32, 33, 39, 40, 42, 43, 45, 47, 48, 50, 51, 52, 59, 61, 62, 67, 68, 69, 71, 73, 75, 76, 77, 78, 79, 80, 87, 88, 89, 90, 91, 92, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 2, 4, 8, 16, 21268946006773287673368045597157752864, 1125899906842688, 128, 256, 590295810358705652224, 0, 2048, 2476484541480568963897233408, 9444732965739290435584, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 2785365088392106718571528192, 23926103924128485712268527094709878784, 5570730176784215637240053760, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 1237940039285380824654938112, 2475880078570761649309876224, 0, 4951760157141525497643008000, 8796093022208, 0, 4538783999459328, 0, 1266637395197952, 1407374883553280, 0, 1125899906842624, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 4611686018427387904, 0, 0, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 1393022554582819973606934528, 2786045109165639947482304512, 5572090218331282095061614592, 1238242270740284481948616704, 2476484541480568963897233408, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 1392682544196053359151546368, 2785365088392106718571528192, 5570730176784215637240053760, 1237940039285380824654938112, 2475880078570761649309876224, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709015825520158310452, 0, 23927564257619948632539051296802471972, 0, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887111521992704, 0, 23926103924128485712268527094709878784, 0, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 15, 17, 20, 25, 29, 30, 34], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 43, 45, 47, 51, 54, 55, 56, 59, 61, 62, 64, 65, 67, 68, 71, 73, 75, 76, 77, 78, 79, 81, 83, 93, 94, 96, 97, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 32, 42870199012492804314962042959389786176, 128, 295147905179352826112, 0, 18014398509483008, 2048, 158456929491510540095713185792, 9444732965739290435584, 0, 669846859570200067421281921106214912, 0, 0, 24114486944527202427166149164656754688, 5358774876561600539370255369923723264, 10717549753123201078740510739847446528, 21435099506246402157481021479694893056, 42870199012492804314962042959389786112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 576460752303423488, 0, 297453748188566519808, 4611686018427387904, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 340010386766614455388160, 178264045677940350408422592512, 24840612785234166965703689877912639520768, 237685394237265810143569778688, 158456929491510540095713185792, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750225769267724288, 178263365657166817179511816192, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 5358774876561600539370255369923723264, 10717549753123201078740510739847446528, 21435099506246402157481021479694893056, 42870199012492804314962042959389786112, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 5358774876561600539370255369923723264, 10717549753123201078740510739847446528, 21435099506246402157481021479694893056, 42870199012492804314962042959389786112, 0, 0, 0, 0, 0, 0, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 15, 18, 26, 27, 29, 30, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 20, 21, 22, 43, 45, 47, 51, 52, 55, 58, 59, 61, 62, 64, 65, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 93, 95, 96, 98, 99, 100, 102, 103, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 32, 42870199012492804314962042959389786176, 128, 4503599627370752, 590295810358705652224, 0, 340010386766614455388160, 11408856086797204629568884838400, 0, 356528091356024816004921049088, 669846859570200067421281921106214912, 0, 0, 24114486944527202427166149164656754688, 5358774876561600539370255369923723264, 10717549753123201078740510739847446528, 21435099506246402157481021479694893056, 42870199012492804314962042959389786112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 356526731314477890284587843584, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 445658414143061158136855396352, 0, 0, 356526731314477749547099488256, 576460752303423488, 0, 11408855406778736939349187756032, 4611686018427387904, 0, 55340232221128654848, 36893488147419103232, 0, 737869762948382064640, 0, 590295810358705651712, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 0, 340010386766614455388160, 11408856086797204629568884838400, 1360041547066457821560832, 340010386766614455388160, 11408856086797204629568884838400, 356528091356024816004921049088, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 445658414143061158136855396352, 0, 356526731314477749547099488256, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 5358774876561600539370255369923723264, 10717549753123201078740510739847446528, 21435099506246402157481021479694893056, 42870199012492804314962042959389786112, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 5358774876561600539370255369923723264, 10717549753123201078740510739847446528, 21435099506246402157481021479694893056, 42870199012492804314962042959389786112, 0, 0, 0, 0, 0, 0, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 11, 17, 20, 27, 29, 33, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 43, 46, 47, 48, 50, 51, 53, 59, 61, 62, 67, 68, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 126, 127, 128, 129, 130, 131], #[0, 2, 4, 8, 16, 21435099506246402157481021479694893088, 1125899906842688, 128, 295147905179352826112, 9007199254741504, 0, 2361759702187126032384, 11408856011241646746663775113216, 10076533950263842578432, 0, 669846859570200067421281921106214912, 0, 12421646086336223202965913968470361505792, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 10076533950263842570240, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 2361759702187126030336, 11408855406778736939349187756032, 10076533950263842570240, 0, 340010386766614455388160, 680020773533228910776320, 24840612785234166965703689877912639520768, 17113284016859011355481842128896, 11408856011239340903654561419264, 0, 6210153196308541401415535702313940287488, 12420306392617082802831071404627880574976, 24840612785234165605662142811454817959936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 669846859570200067421281921106214912, 12421646086336223202965913968470361505792, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 669846859570200067421281921106214912, 12421646086336223202965913968470361505792, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 6210153196308541401415535702313940287488, 12420306392617082802831071404627880574976, 24840612785234165605662142811454817959936, 6210153196308541401415535702313940287488, 12420306392617082802831071404627880574976, 24840612785234165605662142811454817959936, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 13, 18, 19, 20, 22], [2, 3, 7, 9, 10, 11, 13, 14, 15, 19, 23, 26, 43, 46, 47, 51, 54, 55, 57, 59, 62, 63, 67, 69, 70, 71, 73, 75, 77, 78, 80, 81, 83, 84, 86], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 1024, 2048, 0, 8192, 20604352612933898412570225688576, 28974870856635351265743288715272, 0, 0, 0, 23179896687198639956136389263368, 0, 0, 0, 25755440763806153744931176335360, 0, 0, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 0, 4611686018427387904, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 28974870856635351265743288715272, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 28974870856635351265743288715272, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 13, 16, 19, 27, 29, 34], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 21, 43, 45, 46, 51, 52, 55, 57, 59, 61, 63, 64, 66, 67, 70, 71, 72, 75, 76, 77, 78, 79, 81, 83, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 21435099506246402157481021479694893088, 73786976294838206528, 128, 4503599627370752, 0, 1180591620717411304448, 2048, 10141205411011111502157858213888, 144115188075864064, 0, 669846859570200067421281921106214912, 0, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 144185556820033536, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 11408855406778736939349187756032, 0, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 1328165573307087716352, 0, 0, 1180591620717411303424, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 340010386766614455388160, 11408856086797204629568884838400, 24840612785234166965703689877912639520768, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 16, 17, 25, 26, 27], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 54, 55, 56, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 75, 76, 77, 78, 79, 80, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103], #[0, 2, 0, 8, 28522140227867943666126296206552, 0, 22817712184302744193926164399176, 128, 295147905179352826112, 0, 18014398509483008, 340010386766614455388160, 680020773533228910776320, 0, 356528091356024816004921049088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 0, 140737488355328, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 89131682828583408589755908096, 178263365657166817179511816192, 0, 356526731314477749547099488256, 576460752303423488, 0, 2305843009213693952, 0, 22817710824261197127468342837248, 28522138527816009833054019256320, 0, 22817710824261197127468342837248, 442721857769029238784, 295147905179352825856, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 0, 340010386766614455388160, 680020773533228910776320, 356528091356024816004921049088, 340010386766614455388160, 680020773533228910776320, 356528091356024816004921049088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89131682828583408589755908096, 178263365657166817179511816192, 356526731314477749547099488256, 89131682828583408589755908096, 178263365657166817179511816192, 356526731314477749547099488256, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 11, 12, 15, 16, 17], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 43, 46, 47, 48, 50, 51, 53, 54, 59, 61, 62, 63, 64, 65, 66, 67, 68], #[0, 2230326650661945477006, 4, 8, 16, 36893488147419103264, 64, 128, 2213609288845146195840, 9007199254741504, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 140737488355328, 1407374883553280, 0, 1125899906842624, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 2230326650661945475072, 41505174165846491136, 83010348331692982272, 18446744073709551616, 36893488147419103232, 73786976294838206464, 2213609288845146193920, 2213609288845146193920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[3, 18, 20, 23, 27, 31], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 27, 29, 30, 32, 33, 35, 36, 39, 40, 59, 61, 62, 67, 69, 71, 72, 73, 75, 76, 78, 79, 87, 88, 90, 91, 99, 100, 102, 103, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 2, 4, 0, 35226691823718257709015828440736082612, 23927564257619948632539053633264689700, 0, 128, 68719476992, 590295810358705652224, 0, 2048, 604462909807314587357184, 9444732965739290435584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 536870912, 23926103924128485712268529431172087808, 0, 35224541888300270631950890032099753984, 23926103924128485712268529431172087808, 0, 103079215104, 68719476736, 0, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 10141204806548201694843270856704, 9444732965739290427392, 0, 1020031160299843366164482, 680020773533228910776322, 0, 906694364710971881035776, 604462909807314587357184, 0, 0, 0, 0, 0, 0, 0, 4178047632588160077588856832, 2785365088392106718571528192, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 35226691823718257709015828440736082612, 0, 23927564257619948632539053633264689700, 0, 35226691823718257709015828440736082612, 23927564257619948632539053633264689700, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950890032099753984, 0, 23926103924128485712268529431172087808, 0, 35224541888300270631950890032099753984, 23926103924128485712268529431172087808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 23, 31, 34], [1, 2, 3, 4, 5, 11, 12, 13, 15, 18, 19, 23, 25, 27, 29, 30, 32, 33, 39, 40, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 105, 107, 108, 109, 110, 112, 115, 119, 121, 123, 124, 126, 128, 129, 131], #[0, 9751157882079742016150853642, 4, 5359923469417472522880361146124626198618, 35226691823718257709015825520158310452, 23927564257619948632539051296802471972, 0, 0, 0, 0, 0, 2048, 8667695895181993572663580672, 33562624, 0, 32768, 0, 0, 33816576, 4764425635907282082762915384019165806592, 0, 0, 0, 41943040, 0, 33554432, 0, 134217728, 0, 9748777809372375714963128320, 23926103924128485712268527094709878784, 0, 35224541888300270631950887111521992704, 23926103924128485712268527094709878784, 0, 0, 0, 0, 0, 8665580274997667971607822336, 8665580274997667971607822336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 9751157882079741466260819978, 5359834510768950906653881713480484651082, 8667695895181993022907764736, 8667695895181993022907764736, 0, 4764337366860686990693230365581567983616, 0, 4764337366860686990693230365581567983616, 0, 0, 0, 9748777809372375165073096704, 9748777809372375165073096704, 0, 8665580274997667421852008448, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539051295728730144, 5359923469417455333466363500616047657040, 35226691823718257709015825518950350896, 23927564257619948632539051295728730144, 0, 4764425635907265157801440779210719232000, 0, 0, 4764425635907265157801440779210719232000, 0, 0, 0, 35224541888300270631950887110314033152, 0, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 5359834510768933717239884067971906142272, 0, 5359834510768933717239884067971906142272, 4764337366860670065731755760773121441792, 0, 4764337366860670065731755760773121441792, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 5, 16, 17, 18, 23, 29, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 23, 25, 27, 29, 31, 35, 38, 39, 40, 59, 61, 62, 63, 64, 66, 67, 68, 69, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 128, 295147905179352826112, 590295810358705652224, 274877907968, 2048, 2476484541480568963897233408, 33562624, 0, 32768, 0, 0, 262144, 2722300473742463028987037356725425930240, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455388160, 2786045109165639946945433600, 3062541302288534573870930786644381417472, 3714726812220853445845850112, 2476484541480568963897233408, 0, 3402823669209493437957511390943481167872, 0, 2722258935367594750366009112754791645184, 0, 0, 0, 4178047632588160077051985920, 2785365088392106718034657280, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 0, 188383020398716714897622069946875904, 3062583165181955150877138747313214717952, 251177360531622286530162759929167872, 167451573687748191020108506619445248, 0, 5192296858534827628530496329252864, 0, 186922686907253794627097867854282752, 2722300473742463028987037356725425930240, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 3828176627860666517286729650233191432192, 0, 3062541302288533213829383720186559856640, 3402823669209493437957511390943481167872, 0, 2722258935367594750366009112754791645184, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[4, 12, 13, 24], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 37, 39, 42, 43, 46, 47, 51, 54, 55, 57, 75, 77, 78, 80, 87, 89, 90, 92], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 137438953984, 18014398509483008, 2048, 0, 144115188075864064, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 5570730176784215637240053760, 0, 0, 0, 171798691840, 0, 137438953472, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6965112772914102068668549128, 0, 5572090218331282095061614600, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996391600128, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 12, 13, 19, 20, 28], [2, 3, 7, 9, 10, 11, 13, 14, 43, 46, 47, 51, 53, 54, 55, 57, 59, 62, 63, 67, 70, 71, 73, 74, 75, 77, 78, 80, 99, 101, 102, 104], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 9007199254741504, 1024, 2048, 0, 8192, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 18155135997837312, 0, 0, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 0, 9449344651757717815296, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 2361183241434822606848, 0, 9444732965739290427392, 20282409622541136355425832140800, 28522140226447544372450660730888, 0, 22817712183048365596913914888200, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395610539378383781888, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 15, 16, 26, 27, 32], [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 27, 30, 31, 32, 34, 39, 41, 43, 47, 55, 58, 59, 61, 62, 63, 64, 65, 66, 71, 72, 75, 76, 77, 78, 79, 80, 93, 95, 96, 98, 99, 100, 102, 103, 105, 108, 109, 111, 119, 122, 123, 125], #[0, 39930996322696399496786477086734, 4, 8, 16, 36893488147419103264, 64, 0, 0, 0, 0, 2048, 35494218957428356189031084619776, 2199023263744, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 47852207848256971424537054189419757568, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 28974870856635351265743288715272, 0, 0, 0, 23179896687198639956136389263368, 0, 0, 0, 0, 0, 0, 0, 25755440763806153744931176335360, 0, 0, 20604352612933898412570225688576, 576460752303423488, 0, 39930993942623692130485289353216, 41505174165846491136, 83010348331692982272, 18446744073709551616, 36893488147419103232, 73786976294838206464, 0, 0, 0, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 0, 28522140226447544372450660730888, 39930996322696399496786477086728, 23179896687198639956136389263368, 25353013536972511721133935970304, 35494218957428356189031084619776, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28974870856635351256947061442568, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 39930993942623692130485289353216, 39930993942623692130485289353216, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 59154256081338206341554876816960782424, 0, 0, 47855128515239897265078102593604943944, 53172365016933219183420113992894382160, 0, 42537892013546575346736091194315505728, 0, 0, 0, 0, 0, 0, 0, 59150645812428756344219414206231871488, 0, 0, 47852207848256971424537054189419757568, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 8, 26, 32], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 34, 39, 41, 43, 46, 47, 48, 49, 55, 58, 75, 77, 78, 80, 93, 95, 96, 98, 105, 108, 109, 111, 119, 122, 123, 125], #[0, 0, 4, 8, 16, 562949953421344, 42537892013546575346736091194315505728, 0, 0, 0, 0, 2048, 0, 2199023263744, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 47852207848256971424537054189419757568, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 0, 633318697598976, 356526731314477890284587843584, 844424930131968, 562949953421312, 0, 0, 0, 0, 0, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445660114194995140742713722888, 0, 356528091356024956742409404424, 396142323728920465427358828544, 0, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061307670436773888, 0, 356526731314477890284587843584, 396140812571645947140890427392, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 59154256081338206341554876816960782424, 0, 0, 47855128515239897265078102593604943944, 53172365016933219183420113992894382160, 0, 42537892013546575346736091194315505728, 0, 0, 0, 0, 0, 0, 0, 59150645812428756344219414206231871488, 0, 0, 47852207848256971424537054189419757568, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 16, 18, 26, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 18, 20, 21, 43, 45, 47, 51, 52, 55, 58, 59, 62, 63, 64, 66, 67, 69, 75, 76, 77, 78, 80, 81, 82, 93, 95, 96, 98, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 21435099506246402157481021479694893088, 73786976294838206528, 128, 4503599627370752, 590295810358705652224, 0, 445660114194995140742713722888, 0, 0, 356528091356024956742409404424, 669846859570200067421281921106214912, 0, 12421646086336223202965913968470361505792, 24114486944527202427166149164656754688, 0, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 356526731314477890284587843584, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 445658414143061307670436773888, 0, 0, 356526731314477890284587843584, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455388160, 12420306392617083482851844937856791351296, 356528091356024816004921049088, 445660114194994991209132345344, 0, 356528091356024816004921049088, 18630459588925624204246607106941820862464, 12420306392617082802831071404627880574976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 445658414143061158136855396352, 0, 356526731314477749547099488256, 0, 0, 0, 0, 0, 0, 669846859570200067421281921106214912, 12421646086336223202965913968470361505792, 24114486944527202427166149164656754688, 0, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 669846859570200067421281921106214912, 12421646086336223202965913968470361505792, 24114486944527202427166149164656754688, 0, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 18630459588925624204246607106941820862464, 12420306392617082802831071404627880574976, 0, 18630459588925624204246607106941820862464, 12420306392617082802831071404627880574976, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 18, 20, 22, 27, 29, 31, 36], [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 33, 35, 38, 59, 61, 62, 67, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 89, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 114, 116, 117, 119, 121, 122, 123, 124, 126, 128, 132, 134], #[0, 39930996313247054845028759263242, 4, 8, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 0, 590295810358705652224, 274877907968, 2048, 35494218947983623223291794184192, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 23926103924128485712268527094709878784, 2147483648, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 39930993933174347478727571537920, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 35494216832363438897690738425856, 9444732965739290427392, 0, 188894659314785808547848, 39930996306160622816962774319112, 151115727451828646838280, 1511157274518286468399104, 35494218940900073498987326357504, 78580178274950896423026688, 108803323765316625791188992, 0, 87042659012253300646477824, 96714065569170334043602944, 0, 77371252455336267248304128, 27270441561524107761019059011402688626688, 0, 21825923690788937603100154619960034852864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39930993926087915450661586599936, 39930993926087915450661586599936, 0, 35494216825279889173386270605312, 35494216825279889173386270605312, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 22166208978376240022384427585656391204928, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 11298437964171784919682360016677896192, 0, 23926103924128485712268527093636136960, 21825923690788318633080511929820437807104, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 27695797440841490053664264956422624641088, 0, 22166208978376240022384427585656391204928, 0, 0, 0, 27270441561523334048494505648728729190400, 0, 21825923690788318633080511929820437807104]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[3, 12, 13, 22, 29, 33, 36], [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 26, 27, 29, 31, 35, 36, 43, 46, 47, 51, 54, 55, 57, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 89, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 119, 122, 126, 127, 128, 129, 130, 132, 134], #[0, 2, 4, 8, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 128, 68719476992, 0, 18014398509483008, 2048, 0, 144115188075864064, 78580178274950896423026688, 32768, 0, 1361139852277475759212033949236430241792, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 69256347648, 0, 21783388394923820295167232794013883957248, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37778931862957161709568, 1531270651144227996846327917873979195392, 151115727451828646838272, 98225222843688620444876800, 0, 78580178274950896355901440, 2417851639229258349412352, 1361129467683758689556776888243771670528, 87042659012253300578844672, 96714065569170333976494080, 0, 77371252455336267181195264, 27222589353675850789594521957213268869120, 0, 21778071482940680631675617565770615095296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 1531281116867578569847124490224620535808, 188383020398716714897622069944516608, 22123671086362693447037691494462075699200, 277341668920332941377054714084982784, 188383020398716714897622069944516608, 0, 5192296858534827628530496329220096, 1361139852277470923508755490719731286016, 186922686907253794627097867851923456, 0, 275191733502345864312116305448665088, 186922686907253794627097867851923456, 0, 27228570879656109198498035726312718467072, 0, 0, 21783388394923201325147590103874286911488, 0, 0, 0, 85070591730234615865843651857942052864, 1531270651144223085585185733442956951552, 22118353849861000125119349483064933744640, 2041694201525630780780247644590609268736, 1361129467683753853853498429727072845824, 0, 27222589353675077077069968594541456916480, 0, 21778071482940061661655974875633165533184]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 6, 15, 17, 22, 30, 33], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 20, 22, 23, 26, 27, 30, 31, 35, 38, 39, 41, 59, 61, 62, 64, 65, 67, 68, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 105, 106, 108, 109, 111, 112, 113, 115, 116, 118, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 36893488147419103264, 334903147375496382040217013238890560, 128, 295147905179352826112, 0, 274877907968, 2048, 0, 2199023263744, 78580178274950896423026688, 32768, 0, 1361139852277514444838261617370037616640, 0, 524288, 415383748682786210282439706342850560, 0, 332306998946228968225951765074280448, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 22100675139829939608520704, 1531281035737984356590722454314832498688, 88402700559319758468038656, 98225222843688620520392704, 0, 78580178274950896423026688, 21760664753063325153132544, 1361139852277514444838261617370037616640, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 1531281116867622091176630616874926866432, 0, 376766040797433429795244139893751808, 418628934219370477550271266548613120, 0, 334903147375496382040217013238890496, 5192296858534827628530496329252864, 1361139852277514444838261617370037616640, 0, 373845373814507589254195735708565504, 415383748682786210282439706342850560, 0, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 2296921553606975514854923381628882550784, 1531281035737983676569948921085921722368, 0, 2041709778416271667257392426055056392192, 1361139852277514444838261617370037616640, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150
