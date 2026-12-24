module

public import R865MarkedCore152Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 5, 9, 31, 32, 36], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 35, 37, 38, 43, 46, 47, 48, 49, 50, 51, 53, 75, 77, 87, 89, 105, 107, 108, 109, 110, 111, 119, 122, 126, 128, 129, 130, 131, 132, 133, 135, 139, 141], #[0, 0, 4, 8, 1446200749015914993876136786062628356112, 3062542762621937634090642624406704095264, 22350426427021786754208468639817238017212480, 128, 0, 512, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2147483648, 0, 0, 0, 34359738368, 0, 137438953472, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 22306870281135239647959316149017567500959744, 1446200059413988469719342371856084631552, 3062541302288446171170372100204611502080, 22306870281135239647959316149017567500959744, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3538995770233842132126856684844663980425304, 0, 2831197147910723875033677182076871220658248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916223068333824752878184529133568, 0, 2787641002024176768633408963825372057567232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 3062542762621937634090642554037959917600, 43556145886547106249152490799670516252736, 1446200749015914993876136777266535333904, 3062542762621937634090642554037959917600, 22350426427021747140127211507507703756881984, 0, 0, 0, 0, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 0, 2787641002024176149663389321135232460521472, 0, 0, 0, 1446200059413988469719342363059991609344, 0, 3062541302288446171170372029835867324416, 22306870281135200033878059016708033240629248, 1446200059413988469719342363059991609344, 3062541302288446171170372029835867324416, 22306870281135200033878059016708033240629248, 3538995770233841358225437472167204078223440, 0, 2831197147910723255912541811934902976774208, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 5, 8, 31, 32, 36], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 30, 31, 35, 37, 38, 43, 45, 46, 47, 48, 49, 50, 51, 52, 75, 77, 87, 89, 105, 107, 108, 109, 110, 111, 119, 122, 126, 128, 129, 130, 131, 132, 133, 135, 139, 141], #[0, 34032083902924686, 4, 8, 1446200749015914993876136786062628356112, 3062542762621937634090642624406704095264, 22350426427021786754208468639817238017212480, 128, 33776997205280640, 137438953984, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2147483648, 0, 0, 0, 34359738368, 0, 137438953472, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 34032083902922752, 3062541302288446171170372100204611502080, 22306870281135239647959316149017567500959744, 1446200059413988469719342371856084631552, 3062541302288446171170372100204611502080, 22306870281135239647959316149017567500959744, 33776997205278720, 33776997205278720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3538995770233842132126856684844663980425304, 0, 2831197147910723875033677182076871220658248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916223068333824752878184529133568, 0, 2787641002024176768633408963825372057567232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 3062542762621937634090642554037959917600, 43556145886547106249152490799670516252736, 1446200749015914993876136777266535333904, 3062542762621937634090642554037959917600, 22350426427021747140127211507507703756881984, 0, 0, 0, 0, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 0, 2787641002024176149663389321135232460521472, 0, 0, 0, 1446200059413988469719342363059991609344, 0, 3062541302288446171170372029835867324416, 22306870281135200033878059016708033240629248, 1446200059413988469719342363059991609344, 3062541302288446171170372029835867324416, 22306870281135200033878059016708033240629248, 3538995770233841358225437472167204078223440, 0, 2831197147910723255912541811934902976774208, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 16, 17, 18, 22], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 38, 39, 41, 42, 59, 62, 63, 67, 69, 70, 71, 73, 75, 77, 78, 80, 87, 89, 90, 92], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 1024, 2048, 0, 8192, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 2147483648, 0, 0, 0, 309237645312, 0, 0, 274877906944, 549755813888, 0, 2199023255552, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 6965112772914102068668549128, 0, 5572090218331282095061614600, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996391600128, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 15, 21, 26], [1, 3, 7, 8, 10, 11, 12, 14, 27, 29, 31, 35, 38, 39, 40, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 79, 80, 87, 88, 90, 91, 99, 101, 102, 104], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 274877907968, 340010386766614455388160, 1415574646391106794052747532556102705090560, 0, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2090694862362250097566606176220860943171584, 1393796574908166731711070784147240628781056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 28522138526385810706589225582592, 0, 0, 22817710822997595158419238551552, 340010386766614455388160, 1415574646391106794052747532556102705090560, 22817712183039142224877060112384, 340010386766614455388160, 1415574646391106794052747532556102705090560, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 2090694862362250097566606176220860943171584, 1393796574908166731711070784147240628781056, 0, 2090694862362250097566606176220860943171584, 1393796574908166731711070784147240628781056, 0, 0, 0, 0, 0, 0, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[10, 16, 18, 20, 25, 27, 31, 38], [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 46, 47, 48, 49, 51, 54, 59, 61, 62, 67, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 93, 95, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 114, 116, 117, 126, 128, 129, 130, 131, 133, 135, 142, 144], #[0, 39930996313247054845028759263242, 4, 8, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 0, 590295810358705652224, 18014398509483008, 2048, 35494218947983623223291794184192, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 3062541302288446171170372100204611502080, 140737488355328, 4508741361702434640889714463264603111424, 3062541302288446171170372100204611502080, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 39930993933174347478727571537920, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 35494216832363438897690738425856, 9444732965739290427392, 0, 188894659314785808547848, 39930996306160622816962774319112, 151115727451828646838280, 1511157274518286468399104, 35494218940900073498987326357504, 78580178274950896423026688, 108803323765316625791188992, 0, 87042659012253300646477824, 96714065569170334043602944, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 27882056580767905336863560000221857070448640, 0, 22306870281135239647959316149017567500959744, 0, 0, 0, 39930993926087915450661586599936, 39930993926087915450661586599936, 0, 35494216825279889173386270605312, 35494216825279889173386270605312, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 22350426427021747140127211507507703756881984, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 1446200059413988469719342363059991609344, 0, 3062541302288446171170372029835867324416, 22306870281135200033878059016708033240629248, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 27936501762395872956341969063107610716143680, 0, 22350426427021747140127211507507703756881984, 0, 0, 0, 0, 0, 0, 27882056580767855819261988584870123617124352, 0, 22306870281135200033878059016708033240629248]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 16, 18, 20, 25, 27, 29, 36], [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 33, 35, 38, 59, 61, 62, 67, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 89, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 114, 116, 117, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 39930996313247054845028759263242, 4, 8, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 0, 590295810358705652224, 274877907968, 2048, 35494218947983623223291794184192, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 23926103924128485712268527094709878784, 2147483648, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 39930993933174347478727571537920, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 35494216832363438897690738425856, 9444732965739290427392, 0, 188894659314785808547848, 39930996306160622816962774319112, 151115727451828646838280, 1511157274518286468399104, 35494218940900073498987326357504, 78580178274950896423026688, 108803323765316625791188992, 0, 87042659012253300646477824, 96714065569170334043602944, 0, 77371252455336267248304128, 3484539289478258896548905070518167717019648, 0, 2787641002024176768633408963825372057567232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39930993926087915450661586599936, 39930993926087915450661586599936, 0, 35494216825279889173386270605312, 35494216825279889173386270605312, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 2831197147910723255912541811934902976774208, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 11298437964171784919682360016677896192, 0, 23926103924128485712268527093636136960, 2787641002024176149663389321135232460521472, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 0, 0, 0, 3538984471106275259916360995392980856602688, 0, 2831197147910723255912541811934902976774208, 0, 0, 0, 3484539289478258122836380517155493757583360, 0, 2787641002024176149663389321135232460521472, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 10, 30, 31], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 34, 35, 37, 43, 46, 47, 48, 49, 51, 54, 105, 107, 108, 109, 110, 111, 119, 122, 123, 125, 126, 128, 130, 131], #[0, 0, 4, 8, 689601926524156794414206543724560, 3062542762621937634090642554037959917600, 2831197147910723255912541811934902976774208, 128, 0, 137438953984, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2787641002024176768633408963825372057567232, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 3062541302288446171170372100204611502080, 18155135997837312, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 3062542762621937634090642554037959917600, 2831197147910723255912541811934902976774208, 689601926524156794414206543724560, 3062542762621937634090642554037959917600, 2831197147910723255912541811934902976774208, 0, 0, 0, 0, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 0, 2787641002024176149663389321135232460521472, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 4508741361702434640889714392895858933760, 0, 3062541302288446171170372029835867324416, 0, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 22, 29, 34], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 23, 25, 27, 30, 31, 32, 33, 39, 42, 75, 77, 78, 80, 81, 83, 87, 89, 90, 92, 105, 107, 108, 109, 110, 112, 115, 119, 121, 123, 124, 133, 135, 136, 138], #[0, 0, 4, 264452523040700131966986, 35226691823718257709015825520158310452, 23927564257619948632539051296802471972, 0, 0, 0, 0, 0, 2048, 0, 33562624, 8667695895181993022907764736, 32768, 0, 0, 33816576, 609786385752289275028573282379265447952384, 0, 0, 0, 41943040, 0, 33554432, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 9748777809372375165073096704, 35224541888300270631950887111521992704, 23926103924128485712268527094709878784, 0, 0, 0, 0, 0, 8665580274997667971607822336, 0, 0, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 8667695895181993022907764736, 0, 8667695895181993022907764736, 609786385752289275028573282379265447952384, 0, 609786385752289275028573282379265447952384, 0, 0, 0, 9748777809372375165073096704, 0, 9748777809372375165073096704, 8665580274997667421852008448, 0, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539051295728730144, 686009638944376095259854942583366271107136, 35226691823718257709015825518950350896, 23927564257619948632539051295728730144, 0, 609786474021335853195681492792894599200768, 0, 0, 609786385752289258103611807774457001410560, 0, 0, 0, 35224541888300270631950887110314033152, 0, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 0, 0, 0, 686009638944376095259854942583366271107136, 0, 686009638944376095259854942583366271107136, 609786385752289258103611807774457001410560, 0, 609786385752289258103611807774457001410560, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 14, 15, 16, 25, 29, 35, 36], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 27, 29, 30, 31, 32, 33, 35, 37, 59, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 87, 88, 89, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 119, 120, 121, 122, 123, 124, 133, 134, 135, 139, 140, 141], #[0, 2, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 128, 295147905179352826112, 512, 0, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 1073741824, 2787598466728316603085633183524923549679616, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 2831149292782213588105495065114404433444864, 17113284130195806944353327257600, 11408856086797204629568884838400, 0, 0, 0, 0, 0, 0, 0, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 664654562711665239792751424776962048, 1415575975700232216703206344525723616673792, 23927564257619948632539051296802471936, 2831154610018715280067371860059345901322240, 31903419010159931510052068395736629248, 21268946006773287673368045597157752832, 0, 0, 0, 0, 0, 0, 0, 0, 664613997892457936451903530274390016, 1393797904136162516626943687954301445996544, 23926103924128485712268527094709878784, 2787598466728316603085633183524923549679616, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 707787323195553396686363379511436897157120, 1415574646391106793372726759022873794314240, 2831149292782213586745453518047946611884032, 0, 0, 0, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 14, 16, 17, 29, 36], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 35, 37, 59, 62, 63, 64, 66, 67, 69, 70, 75, 77, 87, 89, 105, 107, 108, 109, 110, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 128, 0, 512, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 3538995770233848323338210386269581984419032, 0, 2831197147910728828002760143217272916296776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916229258034021179784816064724992, 0, 2787641002024181720393566105351144578482176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11299127566098309076476774223355838480, 0, 23927564257619948632539051296802471968, 2831197147910728826642718596150815094734912, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682360016812113920, 0, 23926103924128485712268527094709878784, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 3538995770233848321638158452436509707468880, 0, 2831197147910728826642718596150815094734912, 0, 0, 0, 3484550587916229258034021179784816064724992, 0, 2787641002024181720393566105351144578482176, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[3, 16, 18, 20, 26, 27, 29, 33], [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 26, 27, 29, 30, 32, 33, 35, 36, 59, 62, 63, 67, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 99, 101, 102, 104, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 119, 121, 123, 124, 133, 134, 136, 137], #[0, 2, 4, 2380072707366301187725322, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 68719476992, 590295810358705652224, 0, 2048, 0, 9444732965739290435584, 2115620184325601055758336, 32768, 0, 174224582248114215198606334524574681661440, 186922686907253794627097867854282752, 152324653271443276105908224, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467659366400, 134217728, 0, 69256347648, 23926103924128485712268527094709878784, 0, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 39930993933173771017975268114432, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 0, 9444732965739290427392, 35494216832363438897690738425856, 113336795588871485128706, 196002653812183915350426854821911175757826, 2380072707366301187706882, 2115620184325601055739904, 0, 2115620184325601055739904, 7253554917687775048368128, 174224582248114215198606334524574681661440, 152324653271443276029886464, 135399691796838467583868928, 0, 135399691796838467583868928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39930993911913898473025009876992, 0, 39930993911913898473025009876992, 35494216811112789724777334964224, 0, 35494216811112789724777334964224, 40564819207303340847894502572032, 196002653812183910439165712637480153382912, 1460333491462920270524202092593152, 0, 2149935417987077064938408636317696, 1460333491462920270524202092593152, 0, 5192296858534827628530496329220096, 174224582248114210362903056066057982705664, 186922686907253794627097867851923456, 0, 275191733502345864312116305448665088, 186922686907253794627097867851923456, 0, 35224541888300270631950887097429131264, 0, 23926103924128485712268527085046202368, 0, 35224541888300270631950887097429131264, 23926103924128485712268527085046202368, 0, 0, 0, 0, 0, 0, 0, 0, 294003975485414187916617599577829398282240, 196002653812183910439165712637480153382912, 0, 261336868179874457009526955568590644838400, 174224582248114210362903056066057982705664, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[9, 14, 16, 17, 31, 38], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 53, 59, 62, 63, 64, 66, 67, 69, 70, 75, 77, 93, 95, 105, 107, 108, 109, 110, 126, 128, 129, 130, 131, 133, 135, 142, 144], #[0, 0, 4, 8, 16, 2722260233441722341413904555028181418016, 73786976294838206528, 128, 0, 512, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 22306870281135556560609373512612716337954816, 4083388403051261561560496133606148669440, 2722258935367507707706997422404099112960, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 27937947963145334531450040215291818288368856, 0, 22350426427022103668218567550478844675769416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27883502780827715466145851008807052368674816, 0, 22306870281135556560609373512612716337954816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1446200749015914993876136786062628356112, 0, 3062542762621937634090642624406704095264, 22350426427022103666858526003412386854207552, 4083390350162583512120856832542272127024, 2722260233441722341413904555028181418016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1446200059413988469719342371856084631552, 0, 3062541302288446171170372100204611502080, 22306870281135556560609373512612716337954816, 4083388403051261561560496133606148669440, 2722258935367507707706997422404099112960, 0, 27937947963145334529749988281458746011418704, 0, 22350426427022103666858526003412386854207552, 0, 0, 0, 0, 0, 0, 27883502780827715466145851008807052368674816, 0, 22306870281135556560609373512612716337954816]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 24, 31, 34], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 23, 25, 43, 46, 47, 48, 49, 55, 58, 75, 77, 78, 80, 81, 83, 93, 95, 96, 98, 105, 107, 108, 109, 110, 112, 115, 126, 128, 130, 131, 133, 135, 136, 138], #[0, 0, 4, 264452523040700131966986, 4508743511637852627966779410469332451380, 3062542762621937634090642624406704095268, 0, 0, 0, 0, 0, 2048, 0, 33562624, 554599253220394976726053048320, 32768, 0, 0, 33816576, 609786385752289275028573282379265447952384, 0, 0, 0, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 3062541302288446171170372100204611502080, 623921779800192122441208692736, 4508741361702434640889714472060696133632, 3062541302288446171170372100204611502080, 0, 0, 0, 0, 0, 554597137600246679922016256000, 0, 0, 554597137600210651124997292032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 554599253220394976726053048320, 0, 554599253220394976726053048320, 609786385752289275028573282379265447952384, 0, 609786385752289275028573282379265447952384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 623921779800192122441208692736, 0, 623921779800192122441208692736, 554597137600210651124997292032, 0, 554597137600210651124997292032, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 3062542762621937634090642554037959917600, 686009638944376095259854942583366271107136, 4508743511637852627966779331304495251504, 3062542762621937634090642554037959917600, 0, 609786474021335853195681492792894599200768, 0, 0, 609786385752289258103611807774457001410560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4508741361702434640889714392895858933760, 0, 3062541302288446171170372029835867324416, 0, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 686009638944376095259854942583366271107136, 0, 686009638944376095259854942583366271107136, 609786385752289258103611807774457001410560, 0, 609786385752289258103611807774457001410560, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[8, 11, 21, 29, 31, 35], [1, 2, 4, 5, 7, 8, 11, 12, 13, 27, 29, 30, 32, 33, 39, 40, 43, 45, 46, 48, 49, 51, 52, 55, 57, 75, 76, 78, 79, 87, 88, 90, 91, 105, 106, 107, 109, 110, 119, 120, 121, 123, 124, 126, 128, 130, 131, 133, 134, 139, 140], #[0, 264452523040700131966986, 4, 0, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 39110268775158354535571571640380329518194138, 39108822574409338620577695465313670057186634, 0, 0, 2048, 8667695895181993022907764736, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1083197534374707743221088256, 23926103924128485712268527094709878784, 0, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 0, 0, 0, 0, 8665580274997667971607822336, 8665580274997667421852008448, 0, 0, 8796093022208, 0, 39032599321217251781041379623138459599765504, 70368744177664, 0, 4508741361702434640889714463264603111424, 3062541302288446171170372100204611502080, 0, 39034045521276665769511099003790912517046272, 39032599321217251781041379623138459599765504, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1083461986897748443487272970, 1083461986897748443353055242, 0, 8667695895181993572663578624, 8667695895181993022907764736, 0, 0, 0, 0, 0, 0, 0, 1083197534374707743355305984, 1083197534374707743221088256, 0, 8665580274997667971607822336, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 4954560446806504691254478947811985901748288, 1460333491462920270524202092593184, 0, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682360016677896192, 4878337193614417854098235813003076632051712, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 4508741361702434640889714392895858933760, 0, 3062541302288446171170372029835867324416, 0, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 4954571745244468863039398630172002579644480, 4954560446806504691254478947811985901748288, 0, 0, 0, 0, 4878348492052382025883155495363093309947904, 4878337193614417854098235813003076632051712, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness090
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[8, 10, 16, 25, 26, 38], [1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 43, 45, 47, 51, 52, 54, 59, 61, 62, 63, 67, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 93, 95, 99, 100, 101, 102, 103, 104, 105, 108, 126, 129, 133, 135, 142, 144], #[0, 2, 2230326650661945477006, 8, 0, 0, 0, 128, 4503599627370752, 2213609288845146195840, 18014398509483008, 5704428043399178775536745842688, 11408856086799510472578098532352, 0, 22817712183048365596913914888192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 140737488355328, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 2230326650661945475072, 22817710823006818530456093327360, 0, 0, 0, 2213609288845146193920, 0, 2213609288845146193920, 0, 5704427703388792008922290454528, 11408855406778736939349187756032, 0, 22817710823006818530456093327360, 340010386766614455388160, 11408856086797204629568884838400, 1360041547066457821560832, 5704428043398602314784442419200, 11408856086797204629568884838400, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27875931498163724585333790901968588737871872, 0, 22300745198530979668267032750397908605468672, 0, 0, 0, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 5704427703388215548169987031040, 11408855406776431096339974062080, 22817710822997595158419238551552, 27931142312561730225596505433638049511655432, 0, 0, 22344981906555220223535739723354389803450376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27876697133489296696876583494984843797725184, 0, 0, 22301425763264821545193959499753509630246912, 0, 0, 0, 27930376676871074741187982772990743928653824, 0, 22344301341496859792950386247215632758095872, 0, 0, 0, 0, 0, 0, 27875931498163724585333790901968588737871872, 0, 22300745198530979668267032750397908605468672]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness091
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 8, 20, 27, 33, 38], [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 26, 27, 30, 31, 35, 38, 39, 41, 43, 45, 47, 51, 52, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 93, 95, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 126, 129, 133, 134, 135, 136, 137, 142, 144], #[0, 2, 4, 8, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 128, 4503599627370752, 0, 274877907968, 2048, 0, 2199023263744, 78580178274950896423026688, 32768, 0, 174224582248114215198606334524574681661440, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 4538783999459328, 0, 22301425763264504632543902154172759302733824, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37778931862957161709568, 196002643346460559866164916065129512042496, 151115727451828646838272, 98225222843688620444876800, 0, 78580178274950896355901440, 2417851639229258349412352, 174224571863520498128951077463582023090176, 87042659012253300578844672, 96714065569170333976494080, 0, 77371252455336267181195264, 0, 0, 0, 0, 0, 0, 27875931498163328444521219256021447847444480, 0, 22300745198530662755616975404817158277955584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 196002653812183910439165712637480153382912, 188383020398716714897622069944516608, 22344981906554863695444383698397647394045952, 277341668920332941377054714084982784, 188383020398716714897622069944516608, 0, 5192296858534827628530496329220096, 174224582248114210362903056066057982705664, 186922686907253794627097867851923456, 0, 275191733502345864312116305448665088, 186922686907253794627097867851923456, 0, 0, 0, 0, 0, 0, 0, 0, 27876697133488851038462440433677173360951296, 0, 0, 22301425763264465018462645021863225042403328, 0, 0, 0, 10889035741470030830827987437816582766592, 196002643346460554954903773880698489798656, 22344301341496503264859030222399627837046784, 261336857795280739939871698507597986398208, 174224571863520493293247799005065324265472, 0, 0, 0, 0, 27875931498163278926919647840810451882475520, 0, 22300745198530623141535718272648361505980416]⟩

theorem originalAddress : certificate.witnesses[91]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness091
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness091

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
    ((certificate.witnesses.toList.drop 91).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 91).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness091

def originalWitnessWindow091To092 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 91).take 1

theorem originalWitnessesChecked091To092 :
    (originalWitnessWindow091To092).all originalWitnessChecker = true :=
  OriginalBitwiseWitness091.archivedCoordinatePassed

#print axioms originalWitnessesChecked091To092

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness092
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 8, 31, 35], [1, 2, 4, 5, 7, 8, 9, 27, 29, 30, 35, 37, 43, 45, 46, 48, 49, 51, 52, 75, 76, 87, 88, 105, 106, 107, 109, 110, 119, 120, 126, 128, 130, 131, 133, 134, 139, 140], #[0, 2, 4, 0, 4508743511637852627966779410469332451380, 3062542762621937634090642624406704095268, 0, 128, 4503599627370752, 137438953984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136160040746865117192652136120320, 138512695296, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 3062541302288446171170372100204611502080, 0, 4508741361702434640889714472060696133632, 3062541302288446171170372100204611502080, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2123363963550344611348028456234982811107330, 1415575975700229740898685637489988630216706, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2090696856204240061120297675788978069962752, 1393797904136160040746865117192652136120320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 1415575975700229431338117952419005045145600, 3062542762621937634090641991088006496256, 0, 4508743511637852627966778486879565119488, 3062542762621937634090641991088006496256, 0, 0, 0, 0, 0, 0, 0, 0, 2090696856204239596892782943771374311702528, 1393797904136159731261855295847582874468352, 0, 0, 0, 0, 0, 4508741361702434640889713548470928801792, 0, 3062541302288446171170371466885913903104, 0, 4508741361702434640889713548470928801792, 3062541302288446171170371466885913903104, 0, 2123363963550344147007176928628507567718400, 1415575975700229431338117952419005045145600, 0, 0, 0, 0, 2090696856204239596892782943771374311702528, 1393797904136159731261855295847582874468352, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[92]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness092
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness092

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
    ((certificate.witnesses.toList.drop 92).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 92).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness092

def originalWitnessWindow092To093 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 92).take 1

theorem originalWitnessesChecked092To093 :
    (originalWitnessWindow092To093).all originalWitnessChecker = true :=
  OriginalBitwiseWitness092.archivedCoordinatePassed

#print axioms originalWitnessesChecked092To093

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness093
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 9, 20, 27, 37], [1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 35, 38, 39, 41, 43, 45, 46, 51, 53, 75, 76, 77, 78, 80, 81, 83, 84, 86, 93, 94, 105, 106, 107, 109, 110, 112, 114, 116, 117, 126, 127, 133, 134, 142, 143], #[0, 39110268775157799936318351184605008495640666, 4, 8, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 128, 0, 9007199254741504, 274877907968, 2048, 0, 2199023263744, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 39034045521276111172373498732341192550252544, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 188894659314785808547848, 39108652433144193913678136678784256605945928, 88402700559319758468038664, 98225222843688620512002048, 0, 78580178274950896423026688, 108803323765316625791188992, 0, 87042659012253300646477824, 96714065569170334043602944, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 39032429180033236714672047702630436209426432, 39032429180033236714672047702630436209426432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 39110268775157730611411698680084196059250768, 188383020398716714897622069946613792, 0, 277341668920332941377054714088128560, 188383020398716714897622069946613792, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 39034045521276041847731298750861080245829632, 39034045521276041847731298750861080245829632, 0, 0, 0, 0, 0, 39108652433144124588771484174307424634667072, 39108652433144124588771484174307424634667072, 0, 0, 0, 0, 0, 0, 0, 39032429180033167390029847721194304370114560, 39032429180033167390029847721194304370114560, 0]⟩

theorem originalAddress : certificate.witnesses[93]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness093
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness093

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
    ((certificate.witnesses.toList.drop 93).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 93).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness093

def originalWitnessWindow093To094 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 93).take 1

theorem originalWitnessesChecked093To094 :
    (originalWitnessWindow093To094).all originalWitnessChecker = true :=
  OriginalBitwiseWitness093.archivedCoordinatePassed

#print axioms originalWitnessesChecked093To094

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 9, 10, 20, 27, 31, 34], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 35, 38, 39, 41, 43, 46, 47, 48, 49, 51, 53, 54, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 130, 131, 133, 135, 136, 138], #[0, 0, 4, 8, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 0, 9007199254741504, 1024, 2048, 0, 2199023263744, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 9671406556917033398173696, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 0, 70368744177664, 18155135997837312, 4508741361702434640889714463264603111424, 3062541302288446171170372100204611502080, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12278152855461077556166664, 0, 9822522284368862045011976, 98225222843688620520390656, 0, 78580178274950896423026688, 12089258196146291747618816, 0, 9671406556917033398173696, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 392005663458961907343237343005536872824896, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 88269046595092069685018437597790208, 0, 186922686907253794627097867854020608, 348449517572414801094084852205866356572160, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 4508741361702434640889714392895858933760, 0, 3062541302288446171170372029835867324416, 0, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 490007073401238779912758914964323715514432, 0, 392005663458961907343237343005536872824896, 435561891773221642832778436726836616495104, 0, 348449517572414801094084852205866356572160, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[94]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness094
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094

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
    ((certificate.witnesses.toList.drop 94).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 94).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness094

def originalWitnessWindow094To095 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 94).take 1

theorem originalWitnessesChecked094To095 :
    (originalWitnessWindow094To095).all originalWitnessChecker = true :=
  OriginalBitwiseWitness094.archivedCoordinatePassed

#print axioms originalWitnessesChecked094To095

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[8, 16, 18, 20, 26, 27, 31, 33], [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 26, 43, 45, 46, 48, 49, 51, 52, 59, 62, 63, 67, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 99, 101, 102, 104, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 126, 128, 130, 131, 133, 134, 136, 137], #[0, 2, 4, 2380072707366301187725322, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 4503599627370752, 590295810358705652224, 0, 2048, 0, 9444732965739290435584, 2115620184325601055758336, 32768, 0, 174224582248114215198606334524574681661440, 186922686907253794627097867854282752, 152324653271443276105908224, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467659366400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 3062541302288446171170372100204611502080, 0, 4508741361702434640889714463264603111424, 3062541302288446171170372100204611502080, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 39930993933173771017975268114432, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 0, 9444732965739290427392, 35494216832363438897690738425856, 113336795588871485128706, 196002653812183915350426854821911175757826, 2380072707366301187706882, 2115620184325601055739904, 0, 2115620184325601055739904, 7253554917687775048368128, 174224582248114215198606334524574681661440, 152324653271443276029886464, 135399691796838467583868928, 0, 135399691796838467583868928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39930993911913898473025009876992, 0, 39930993911913898473025009876992, 35494216811112789724777334964224, 0, 35494216811112789724777334964224, 40564819207303340847894502572032, 196002653812183910439165712637480153382912, 1460333491462920270524202092593152, 0, 2149935417987077064938408636317696, 1460333491462920270524202092593152, 0, 5192296858534827628530496329220096, 174224582248114210362903056066057982705664, 186922686907253794627097867851923456, 0, 275191733502345864312116305448665088, 186922686907253794627097867851923456, 0, 0, 0, 0, 0, 0, 0, 0, 4508741361702434640889713548470928801792, 0, 3062541302288446171170371466885913903104, 0, 4508741361702434640889713548470928801792, 3062541302288446171170371466885913903104, 0, 294003975485414187916617599577829398282240, 196002653812183910439165712637480153382912, 0, 261336868179874457009526955568590644838400, 174224582248114210362903056066057982705664, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[95]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness095
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095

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
    ((certificate.witnesses.toList.drop 95).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 95).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness095

def originalWitnessWindow095To096 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 95).take 1

theorem originalWitnessesChecked095To096 :
    (originalWitnessWindow095To096).all originalWitnessChecker = true :=
  OriginalBitwiseWitness095.archivedCoordinatePassed

#print axioms originalWitnessesChecked095To096

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness096
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 8, 21, 24], [1, 3, 7, 8, 10, 11, 12, 14, 27, 29, 31, 35, 38, 39, 40, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 79, 80, 87, 88, 90, 91, 93, 95, 96, 98], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 274877907968, 10889035782034850378141715052325540726784, 1415575975700232217383227118058951990579200, 0, 22350426427022103668218567531197808771088384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2090696856204243774940415531931451363688448, 1393797904136162516626943687954300909125632, 0, 0, 8796093022208, 0, 4538783999459328, 0, 22306870281135556560609373494598317828472832, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 27883502780827715466145850986983945580576768, 0, 0, 22306870281135556560609373493331680433274880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700232217383227118058951990579200, 22350426427022103668218567531197808771088384, 10889035782034850378141715052325540726784, 1415575975700232217383227118058951990579200, 22350426427022103668218567531197808771088384, 0, 0, 0, 0, 0, 0, 2090696856204243774940415531931451363688448, 1393797904136162516626943687954300909125632, 0, 2090696856204243774940415531931451363688448, 1393797904136162516626943687954300909125632, 0, 27883502780827715466145850986983945580576768, 0, 22306870281135556560609373493331680433274880, 27883502780827715466145850986983945580576768, 0, 22306870281135556560609373493331680433274880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[96]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness096
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness096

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
    ((certificate.witnesses.toList.drop 96).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 96).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness096

def originalWitnessWindow096To097 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 96).take 1

theorem originalWitnessesChecked096To097 :
    (originalWitnessWindow096To097).all originalWitnessChecker = true :=
  OriginalBitwiseWitness096.archivedCoordinatePassed

#print axioms originalWitnessesChecked096To097

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152
