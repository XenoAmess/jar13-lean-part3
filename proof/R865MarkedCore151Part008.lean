module

public import R865MarkedCore151Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 17, 19, 27, 35, 36], [1, 3, 7, 8, 10, 11, 12, 43, 45, 47, 51, 54, 59, 61, 63, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 93, 94, 95, 99, 100, 102, 103, 105, 106, 108, 119, 120, 122, 126, 127, 128, 132, 133, 134], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 1024, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 140737488355328, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 22118353850217528216475374299069854793728, 17113284130195806944353327257600, 11408856086797204629568884838400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5444517870824147098242577127498047291392, 10889035741648294196485154254996094582784, 21778071483296588392970452625180265021440, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 5530253117117093719358600306191180498944, 11060506234234187438717200629974547042304, 0, 22123671086719221538393716451204485103616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5445182484822039556179029039824280485888, 10890364969644079112358058097240747016192, 0, 21783388395279728056462067994158874755072, 0, 0, 0, 5529588462554382054118807545970444732416, 11059176925108764108237615091940889464832, 22118353850217528216475374299069854793728, 0, 0, 0, 5444517870824147098242577127498047291392, 10889035741648294196485154254996094582784, 21778071483296588392970452625180265021440]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 17, 19, 25, 27, 36], [1, 3, 7, 8, 10, 11, 12, 43, 45, 47, 51, 54, 55, 56, 59, 61, 63, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 93, 94, 95, 96, 97, 99, 100, 102, 103, 105, 108, 119, 122, 126, 128, 132, 134], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 1024, 1020031160299843366164482, 680020773533228910776322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 140737488355328, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 16334882840468226210600635224738794307584, 10890364969644079112358058097240747016192, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 22118353850217528216475374299069854793728, 1020031160299843366164480, 680020773533228910776320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5444517870824147098242577127498047291392, 10889035741648294196485154254996094582784, 21778071483296588392970452625180265021440, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 27653924203836315257752316757395665602568, 0, 0, 22123671086719221538393716451204485103624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27228570880101767612641097033983155240960, 0, 0, 21783388395279728056462067994158874755072, 0, 0, 0, 27647942312771910270594181845040299526144, 0, 22118353850217528216475374299069854793728, 0, 0, 0, 27222589354120735491213029752678312312832, 0, 21778071483296588392970452625180265021440]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[15, 19, 20, 24, 29, 30], [2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 27, 30, 31, 32, 33, 34, 39, 42, 59, 62, 63, 64, 65, 67, 70, 71, 73, 75, 77, 78, 80, 87, 89, 90, 92, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118], #[0, 0, 4, 8, 16, 32, 334903147375496382040217030414565440, 28522140227867943666126296206552, 0, 0, 22817712184302744193926164399176, 2048, 0, 9444732965739290435584, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 2147483648, 83076749736557242056487945562488832, 166153499473114484112975891124977664, 332306998946228968225951782249955328, 0, 0, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 22817710824261197127468342837248, 55340232221128654848, 36893488147419103232, 0, 28522138527816009833054019256320, 0, 0, 22817710824261197127468342837248, 11805916207174113034240, 0, 9444732965739290427392, 0, 6965112772914102068668549128, 0, 5572090218331282095061614600, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996391600128, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432648569651216, 0, 188383020398716714897622079608193056, 376766040797433429795244159216386112, 83725786843874095510054257603641360, 167451573687748191020108515207282720, 334903147375496382040217030414565440, 88269046595092069685018442025926656, 0, 186922686907253794627097877515599872, 373845373814507589254195755031199744, 83076749736557242056487945562488832, 166153499473114484112975891124977664, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 17, 28, 35], [1, 3, 7, 8, 10, 11, 14, 43, 45, 47, 51, 54, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 80, 93, 94, 99, 101, 102, 104, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 18014398509483008, 28522140226447544372450660730888, 0, 0, 22817712183048365596913914888200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 28522138526395610539378383781888, 0, 0, 22817710823006818530456093327360, 340010386766614455388160, 11059176925108764108237615091940889464832, 22817712183039142224877060112384, 28522140226437744539661502531584, 0, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 0, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 16590759351351281158075800936165727541250, 11060506234234187438717200629974547042306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537087137065027502080, 10890364969644079112358058097240747016192, 0, 0, 0, 0, 0, 16588765387663146162356422637911334197248, 11059176925108764108237615091940889464832, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 17, 25, 28], [1, 3, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 54, 55, 56, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 79, 80, 93, 94, 96, 97, 99, 101, 102, 104], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 18014398509483008, 340010386766614455388160, 11059176925108764108237615091940889464832, 0, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 28522138526385810706589225582592, 0, 0, 22817710822997595158419238551552, 340010386766614455388160, 11059176925108764108237615091940889464832, 22817712183039142224877060112384, 340010386766614455388160, 11059176925108764108237615091940889464832, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 12, 19, 27, 28, 35], [1, 3, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 52, 54, 59, 61, 63, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 93, 94, 99, 100, 101, 102, 103, 104, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 1024, 5704428043399178775536745842688, 11408856086799510472578098532352, 0, 22817712183048365596913914888192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 35184372088832, 0, 18155135997837312, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 0, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 5704427703388792008922290454528, 11408855406778736939349187756032, 0, 22817710823006818530456093327360, 340010386766614455388160, 680020773533228910776320, 22817712183039142224877060112384, 5704428043398602314784442419200, 11408856086797204629568884838400, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 0, 0, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 16590759351351281158075800936165727541250, 11060506234234187438717200629974547042306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537087137065027502080, 10890364969644079112358058097240747016192, 0, 0, 0, 0, 0, 16588765387663146162356422637911334197248, 11059176925108764108237615091940889464832, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 12, 19, 25, 27, 28], [1, 3, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 52, 54, 55, 56, 59, 61, 63, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 1024, 340010386766614455388160, 680020773533228910776320, 0, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 35184372088832, 0, 18155135997837312, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 0, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 5704427703388215548169987031040, 11408855406776431096339974062080, 0, 22817710822997595158419238551552, 340010386766614455388160, 680020773533228910776320, 22817712183039142224877060112384, 340010386766614455388160, 680020773533228910776320, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 12, 13, 16, 17, 21], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 43, 46, 47, 51, 54, 55, 57, 59, 61, 63, 64, 66, 67, 68, 75, 76, 78, 79, 81, 82, 84, 85], #[0, 2, 4, 8, 16, 2097184, 73786976294838206528, 128, 295147905179352826112, 0, 18014398509483008, 2048, 39290089137475448194732032, 144115188075864064, 0, 32768, 0, 43521329506126650306330624, 2359296, 0, 3145728, 2097152, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 297453748188566519808, 0, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 26, 31], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 46, 47, 48, 49, 55, 58, 75, 77, 78, 80, 93, 95, 96, 98, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 0, 4, 8, 16, 21268946006773287673368608538521239584, 4194368, 0, 0, 0, 0, 2048, 0, 33562624, 316913858983165195379502235648, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 23926103924128485712269160403743801344, 356526731314477890284587843584, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 0, 0, 0, 0, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445660114194995140742713722888, 0, 356528091356024956742409404424, 396142323728920465427358828544, 0, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061307670436773888, 0, 356526731314477890284587843584, 396140812571645947140890427392, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 35226691823718257709016749095832780852, 0, 23927564257619948632539684605836394532, 0, 31903419010159931510052912807781859376, 21268946006773287673368608538521239584, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631951810687196463104, 0, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[10, 12, 13, 19, 27, 28], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 43, 45, 46, 47, 51, 52, 54, 55, 57, 59, 61, 63, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 99, 100, 101, 102, 103, 104], #[0, 2, 38714430438070502696469661572927032686606, 8, 0, 0, 0, 128, 4503599627370752, 0, 1024, 340010386766614455388160, 11408856086797204629568884838400, 38707119237880674378831941052169264855040, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 38118935849745846724999299316780722290688, 18155135997837312, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 38111625095769029687698328122862482751488, 0, 38111625095769029687698328122862482751488, 0, 576460752303423488, 0, 11408855406778736939349187756032, 0, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 5704427703388215548169987031040, 11408855406776431096339974062080, 0, 22817710822997595158419238551552, 5704428043399178775536745842688, 11408856086799510472578098532352, 22817712183048365596913914888192, 5704428043398602314784442419200, 11408856086797204629568884838400, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427703388792008922290454528, 11408855406778736939349187756032, 22817710823006818530456093327360, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 13, 18, 19, 22, 27], [1, 2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 19, 23, 26, 43, 46, 47, 51, 54, 55, 57, 59, 61, 62, 63, 67, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 99, 100, 102, 103], #[0, 39930996322696399496786477086734, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 1024, 2048, 35494218957428356189031084619776, 144115188075864064, 20604352612933898412570225688576, 28974870856635351265743288715272, 0, 0, 0, 23179896687198639956136389263368, 0, 0, 0, 25755440763806153744931176335360, 0, 0, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 39930993942623692130485289353216, 594907496377133039616, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 0, 28522140226447544372450660730888, 39930996322696399496786477086728, 23179896687198639956136389263368, 25353013536972511721133935970304, 35494218957428356189031084619776, 20604352612933898412570225688576, 28974870856635351256947061442568, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39930993942623692130485289353216, 39930993942623692130485289353216, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 13, 18, 19, 20, 22], [2, 3, 7, 9, 10, 11, 13, 14, 15, 19, 23, 26, 43, 46, 47, 51, 54, 55, 57, 59, 62, 63, 67, 69, 70, 71, 73, 75, 77, 78, 80, 81, 83, 84, 86], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 1024, 2048, 0, 8192, 20604352612933898412570225688576, 28974870856635351265743288715272, 0, 0, 0, 23179896687198639956136389263368, 0, 0, 0, 25755440763806153744931176335360, 0, 0, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 0, 4611686018427387904, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 28974870856635351265743288715272, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 28974870856635351265743288715272, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[3, 6, 18, 19, 24, 28], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 23, 25, 27, 30, 31, 35, 37, 39, 42, 59, 62, 63, 67, 69, 70, 71, 74, 75, 77, 78, 80, 87, 89, 90, 92, 99, 101, 102, 104], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 512, 1180591620717411304448, 2048, 0, 9444877083126423101440, 1208925819614629174722560, 11811284579844805142532, 0, 0, 9449488839514668670980, 0, 0, 0, 0, 11806096353908028876800, 0, 9444877083126423101440, 0, 134217728, 0, 0, 138512695296, 5570730176784215637240053760, 0, 0, 0, 171798691840, 0, 137438953472, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 1700051933833072276949000, 0, 1360041547066457821560840, 1511157274518286468401152, 0, 1208925819614629174722560, 0, 0, 0, 0, 0, 0, 6963412720980268996257382400, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 28522138526395034078626080358400, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 3, 16, 18, 22, 28], [2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 18, 19, 20, 21, 23, 25, 26, 59, 62, 63, 64, 66, 67, 69, 71, 74, 75, 77, 78, 80, 81, 83, 84, 86, 99, 101, 102, 104], #[0, 0, 4, 8, 16, 2097184, 73786976294838206528, 12604314349114354576052, 0, 10076533950263842578980, 0, 2048, 0, 33562624, 1208925819614629174722560, 32768, 0, 0, 262144, 87042659012253300646477824, 3145728, 2097152, 0, 8388608, 0, 33554432, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 10076533950263842570240, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 12604314349114354565120, 0, 10076533950263842570240, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 1700051933833072276949000, 0, 1360041547066457821560840, 1511157274518286468401152, 0, 1208925819614629174722560, 108803323765316625799577600, 0, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395034078626080358400, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 12, 15, 16, 17, 32], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 43, 46, 47, 48, 50, 51, 53, 54, 59, 61, 62, 63, 64, 65, 66, 67, 68, 105, 108, 109, 111, 119, 122, 123, 125], #[0, 2230326650661945477006, 4, 8, 16, 36893488147419103264, 64, 128, 2213609288845146195840, 9007199254741504, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 140737488355328, 53169119831396634916153689786097336320, 0, 42535295865117307932922951828877869056, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 2230326650661945475072, 41505174165846491136, 83010348331692982272, 18446744073709551616, 36893488147419103232, 73786976294838206464, 2213609288845146193920, 2213609288845146193920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59154256081338206341556433701669175384, 0, 0, 47855128515239897265079369211672789064, 53172365016933219183421521346303098960, 0, 42537892013546575346737217077042479168, 0, 0, 0, 0, 0, 0, 0, 59150645812428756344220971090940264448, 0, 0, 47852207848256971424538320807487602688, 53169119831396634916153689786097336320, 0, 42535295865117307932922951828877869056, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 17, 18, 20, 23, 29], [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 27, 29, 30, 31, 32, 33, 35, 38, 39, 40, 59, 61, 62, 67, 68, 69, 71, 73, 75, 76, 78, 79, 87, 88, 90, 91, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 2, 4, 519288391566, 277341668920332941377057648755616436, 188383020398716714897624416070410788, 0, 128, 295147905179352826112, 590295810358705652224, 515396077440, 2048, 2476484541480568963897233408, 9444732965739290435584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 2785365088392106718571528192, 186922686907253794627100213977808896, 519288389632, 275191733502345864312119240119287808, 186922686907253794627100213977808896, 0, 515396075520, 0, 0, 515396075520, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 4611686018427387904, 0, 0, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 4179067663748459921089239042, 2786045109165639947482304514, 0, 3714726812220853445845850112, 2476484541480568963897233408, 0, 0, 0, 0, 0, 0, 0, 4178047632588160077723074560, 2785365088392106718571528192, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377057648755616436, 0, 188383020398716714897624416070410788, 0, 277341668920332941377057648755616436, 188383020398716714897624416070410788, 0, 275191733502345864312119240119287808, 0, 186922686907253794627100213977808896, 0, 275191733502345864312119240119287808, 186922686907253794627100213977808896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 7, 17, 20, 21, 29], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 22, 23, 24, 27, 30, 31, 32, 33, 35, 38, 59, 61, 62, 67, 68, 71, 73, 75, 76, 78, 79, 81, 82, 84, 85, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 2, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 128, 295147905179352826112, 0, 274877907968, 2048, 39290089137475448194732032, 9444732965739290435584, 0, 32768, 0, 43521329506126650306330624, 0, 4718592, 5242880, 0, 4194304, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 277025390592, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377054728177844276, 0, 188383020398716714897622079608193060, 0, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 275191733502345864312116319541526528, 0, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[58]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness058
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058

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
    ((certificate.witnesses.toList.drop 58).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 58).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness058

def originalWitnessWindow058To059 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 58).take 1

theorem originalWitnessesChecked058To059 :
    (originalWitnessWindow058To059).all originalWitnessChecker = true :=
  OriginalBitwiseWitness058.archivedCoordinatePassed

#print axioms originalWitnessesChecked058To059

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 8, 17, 18, 27, 33], [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 27, 29, 30, 31, 35, 38, 39, 41, 59, 61, 62, 67, 68, 69, 71, 72, 75, 76, 78, 79, 87, 88, 99, 100, 102, 103, 105, 106, 112, 113, 126, 127, 129, 130], #[0, 2, 4, 519288391566, 0, 0, 0, 128, 295147905179352826112, 590295810358705652224, 515396077440, 2048, 10141205411011111502157858213888, 2199023263744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1361139852280256288597147597507022290944, 2200096997376, 519288389632, 0, 0, 0, 515396075520, 0, 0, 515396075520, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 594907496377133039616, 0, 0, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 1020031160299843366164482, 680020773533228910776322, 0, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 0, 0, 0, 0, 0, 0, 2041704586123525898068092865729576042496, 1361139852280256288597147597507022290944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 2296921675305546922434435195361099258242, 1531281116870364614956290130240822317314, 0, 0, 0, 0, 0, 2041709778420384432895721396260399218688, 1361139852280256288597147597507022290944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2296916442443869180303465816935773509890, 1531281116870364614956290130240822317314, 0, 2041704586123525898068092865729576042496, 1361139852280256288597147597507022290944, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[59]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness059
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059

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
    ((certificate.witnesses.toList.drop 59).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 59).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness059

def originalWitnessWindow059To060 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 59).take 1

theorem originalWitnessesChecked059To060 :
    (originalWitnessWindow059To060).all originalWitnessChecker = true :=
  OriginalBitwiseWitness059.archivedCoordinatePassed

#print axioms originalWitnessesChecked059To060

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 12, 34, 35], [1, 3, 7, 8, 10, 27, 29, 31, 35, 36, 43, 45, 47, 51, 54, 75, 76, 77, 87, 89, 93, 94, 105, 106, 108, 112, 115, 119, 120, 126, 127, 128, 129, 131, 132, 133], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2722632780746892945473035270844269461504, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 3062918068334815694818497993118717067264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 0, 0, 0, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 0, 3062918068334815694818497993118717067264, 0, 0, 0, 3403285783636757647013665557485092601856, 0, 0, 2722632780746892945473035270824942108672, 0, 0, 0, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 3062918068334815694818497993118717067264, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0]⟩

theorem originalAddress : certificate.witnesses[60]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness060
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060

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
    ((certificate.witnesses.toList.drop 60).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 60).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness060

def originalWitnessWindow060To061 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 60).take 1

theorem originalWitnessesChecked060To061 :
    (originalWitnessWindow060To061).all originalWitnessChecker = true :=
  OriginalBitwiseWitness060.archivedCoordinatePassed

#print axioms originalWitnessesChecked060To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 5, 12, 13, 21, 30], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 27, 29, 31, 32, 34, 35, 36, 43, 46, 47, 51, 54, 55, 57, 75, 76, 78, 79, 81, 82, 84, 85, 105, 108, 109, 111, 112, 115, 116, 118], #[0, 2, 4, 8, 16, 2097184, 334903147375496382040217030414565440, 128, 68719476992, 0, 18014398509483008, 2048, 39290089137475448194732032, 144115188075864064, 0, 32768, 0, 43521329506126650306330624, 2359296, 0, 3145728, 2097152, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 134217728, 0, 69256347648, 0, 373845373814507589254195755031199744, 415383748682786210282439727812444160, 0, 332306998946228968225951782249955328, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 465724689319049656274676807786037336, 0, 0, 376766040797433429795244159216386120, 418628934219370477550271288018206800, 0, 334903147375496382040217030414565440, 462114420409599658939214197057126400, 0, 0, 373845373814507589254195755031199744, 415383748682786210282439727812444160, 0, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[61]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness061
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061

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
    ((certificate.witnesses.toList.drop 61).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 61).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness061

def originalWitnessWindow061To062 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 61).take 1

theorem originalWitnessesChecked061To062 :
    (originalWitnessWindow061To062).all originalWitnessChecker = true :=
  OriginalBitwiseWitness061.archivedCoordinatePassed

#print axioms originalWitnessesChecked061To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 18, 20, 26, 28, 31], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 43, 46, 47, 48, 49, 51, 54, 55, 58, 59, 62, 63, 67, 69, 71, 73, 74, 75, 77, 78, 80, 93, 95, 96, 98, 99, 101, 102, 104, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 0, 4, 8, 35226691823718257709208152079996037812, 23927564257619948632692806993167000100, 0, 128, 0, 590295810358705652224, 18014398509483008, 2048, 0, 9444732965739290435584, 1208925819614629174722560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 23926103924128485712422282791074398208, 140737488355328, 35224541888300270632143213671359709184, 23926103924128485712422282791074398208, 0, 20266198323167232, 0, 0, 18014398509481984, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 576460752303423488, 0, 0, 4611686018427387904, 22817710823006818530456093327360, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 0, 9444732965739290427392, 20282409622541136355425832140800, 1700051933833072276949000, 0, 1360041547066457821560840, 1511157274518286468401152, 0, 1208925819614629174722560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061298874343751680, 0, 356526731314477890284587843584, 396140812571645947140890427392, 0, 316912650057345580750327513088, 28522138526395034078626080358400, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 35226691823718257709208152079996037812, 0, 23927564257619948632692806993167000100, 0, 35226691823718257709208152079996037812, 23927564257619948632692806993167000100, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270632143213671359709184, 0, 23926103924128485712422282791074398208, 0, 35224541888300270632143213671359709184, 23926103924128485712422282791074398208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[62]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness062
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062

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
    ((certificate.witnesses.toList.drop 62).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 62).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness062

def originalWitnessWindow062To063 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 62).take 1

theorem originalWitnessesChecked062To063 :
    (originalWitnessWindow062To063).all originalWitnessChecker = true :=
  OriginalBitwiseWitness062.archivedCoordinatePassed

#print axioms originalWitnessesChecked062To063

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 7, 10, 13, 21, 29], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 22, 23, 24, 27, 30, 31, 32, 33, 35, 38, 43, 45, 46, 51, 52, 55, 57, 75, 76, 78, 79, 81, 82, 84, 85, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 2, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 128, 4503599627370752, 0, 274877907968, 2048, 39290089137475448194732032, 144115188075864064, 0, 32768, 0, 43521329506126650306330624, 0, 4718592, 5242880, 0, 4194304, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 277025390592, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 144185556820033536, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66302025419489818825627650, 44201350279659879217106946, 0, 58935133706213172292098048, 39290089137475448194732032, 0, 65281994259189975459463168, 43521329506126650306330624, 0, 58028439341502200411062272, 38685626227668133607374848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377054728177844276, 0, 188383020398716714897622079608193060, 0, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 275191733502345864312116319541526528, 0, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[63]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness063
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063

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
    ((certificate.witnesses.toList.drop 63).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 63).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness063

def originalWitnessWindow063To064 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 63).take 1

theorem originalWitnessesChecked063To064 :
    (originalWitnessWindow063To064).all originalWitnessChecker = true :=
  OriginalBitwiseWitness063.archivedCoordinatePassed

#print axioms originalWitnessesChecked063To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 6, 17, 28, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 27, 29, 30, 32, 33, 35, 37, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 80, 87, 88, 99, 101, 102, 104, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 128, 295147905179352826112, 137438953984, 0, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 1361139852280256288597147597438302814208, 1073741824, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 340010386766614455388160, 1531270651147009130694351373389902385152, 22817712183039142224877060112384, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 2041694201529808828412835804667661254656, 1361129467686539218941890536445107503104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 5232861677742130969378390966009856, 1531281116870363934935516596943192064000, 188383020398716714897622079608193024, 0, 251177360531622286530162772810924032, 167451573687748191020108515207282688, 0, 5192296858534827628530496463437824, 1361139852280256288597147597438302814208, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 2296905976720512676010366760241487413248, 1531270651147008450673577840160991608832, 0, 2041694201529808828412835804667661254656, 1361129467686539218941890536445107503104, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[64]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness064
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064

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
    ((certificate.witnesses.toList.drop 64).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 64).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness064

def originalWitnessWindow064To065 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 64).take 1

theorem originalWitnessesChecked064To065 :
    (originalWitnessWindow064To065).all originalWitnessChecker = true :=
  OriginalBitwiseWitness064.archivedCoordinatePassed

#print axioms originalWitnessesChecked064To065

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151
