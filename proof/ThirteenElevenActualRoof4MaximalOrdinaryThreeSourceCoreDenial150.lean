module

public import R865MarkedCore150Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial150MaskPermissionsTreeWindow008
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial150MaskPermissionsClauseBinding
public import R865MarkedCore150Part006
public import R865MarkedCore150Part007
public import R865MarkedCore150Part008

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 22, 29, 35], [1, 2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 29, 30, 39, 41, 75, 76, 77, 78, 80, 81, 83, 84, 86, 87, 88, 105, 106, 107, 109, 110, 112, 114, 116, 117, 119, 120, 126, 127, 132, 133], #[0, 38767602802464595217766899723471085895770, 4, 154704725978809577293666314, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 0, 0, 0, 0, 2048, 0, 2199023263744, 137515311981164068715124736, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276105940992, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467659366400, 134217728, 0, 38172104968954404777649453961365625503744, 2200096997376, 0, 0, 0, 0, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 38756303674898496908690422949247730057290, 154704725978809577285242890, 137515311981164068706734080, 0, 137515311981164068706734080, 152324653271443276097519616, 0, 152324653271443276097519616, 135399691796838467650977792, 0, 135399691796838467650977792, 38160806530990232992729771601348813389824, 38160806530990232992729771601348813389824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 38767602802463511755780001975027598622800, 188383020398716714897622069946613792, 0, 277341668920332941377054714088128560, 188383020398716714897622069946613792, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 38172104968953321580115079253622270197760, 38172104968953321580115079253622270197760, 0, 0, 0, 0, 0, 38756303674897413446703525200804377002048, 38756303674897413446703525200804377002048, 0, 0, 0, 0, 38160806530989149795195396893605592301568, 38160806530989149795195396893605592301568, 0]⟩

theorem originalAddress : certificate.witnesses[88]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness088
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 88).take 1

theorem originalWitnessesChecked088To089 :
    (originalWitnessWindow088To089).all originalWitnessChecker = true :=
  OriginalBitwiseWitness088.archivedCoordinatePassed

#print axioms originalWitnessesChecked088To089

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 10, 11, 19, 27, 29, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 19, 20, 21, 43, 45, 46, 47, 48, 50, 51, 52, 53, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 79, 81, 83, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 21435099506246402157481021479694893088, 1125899906842688, 128, 4503599627370752, 9007199254741504, 1180591620717411304448, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 0, 669846859570200067421281921106214912, 0, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 0, 1189814992754266079232, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 11408856086797204629568884838400, 24840612785234166965703689877912639520768, 17113284130195806944353327257600, 11408856086797204629568884838400, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[89]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness089
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 89).take 1

theorem originalWitnessesChecked089To090 :
    (originalWitnessWindow089To090).all originalWitnessChecker = true :=
  OriginalBitwiseWitness089.archivedCoordinatePassed

#print axioms originalWitnessesChecked089To090

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow090To114 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 90).take 24

theorem originalWitnessesChecked090To114 :
    (originalWitnessWindow090To114).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked090To114

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow114To138 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 114).take 24

theorem originalWitnessesChecked114To138 :
    (originalWitnessWindow114To138).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked114To138

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow138To162 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 138).take 24

theorem originalWitnessesChecked138To162 :
    (originalWitnessWindow138To162).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked138To162

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow162To186 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 162).take 24

theorem originalWitnessesChecked162To186 :
    (originalWitnessWindow162To186).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked162To186

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow186To210 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 186).take 24

theorem originalWitnessesChecked186To210 :
    (originalWitnessWindow186To210).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked186To210

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow210To234 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 210).take 24

theorem originalWitnessesChecked210To234 :
    (originalWitnessWindow210To234).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked210To234

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow234To258 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 234).take 24

theorem originalWitnessesChecked234To258 :
    (originalWitnessWindow234To258).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked234To258

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow258To282 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 258).take 24

theorem originalWitnessesChecked258To282 :
    (originalWitnessWindow258To282).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked258To282

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow282To306 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 282).take 24

theorem originalWitnessesChecked282To306 :
    (originalWitnessWindow282To306).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked282To306

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow306To330 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 306).take 24

theorem originalWitnessesChecked306To330 :
    (originalWitnessWindow306To330).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked306To330

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow330To354 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 330).take 24

theorem originalWitnessesChecked330To354 :
    (originalWitnessWindow330To354).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked330To354

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow354To378 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 354).take 24

theorem originalWitnessesChecked354To378 :
    (originalWitnessWindow354To378).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked354To378

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow378To402 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 378).take 24

theorem originalWitnessesChecked378To402 :
    (originalWitnessWindow378To402).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked378To402

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow402To426 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 402).take 24

theorem originalWitnessesChecked402To426 :
    (originalWitnessWindow402To426).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked402To426

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow426To450 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 426).take 24

theorem originalWitnessesChecked426To450 :
    (originalWitnessWindow426To450).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked426To450

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow450To464 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 450).take 14

theorem originalWitnessesChecked450To464 :
    (originalWitnessWindow450To464).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked450To464

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
      originalWitnessWindow090To114 ++
      originalWitnessWindow114To138 ++
      originalWitnessWindow138To162 ++
      originalWitnessWindow162To186 ++
      originalWitnessWindow186To210 ++
      originalWitnessWindow210To234 ++
      originalWitnessWindow234To258 ++
      originalWitnessWindow258To282 ++
      originalWitnessWindow282To306 ++
      originalWitnessWindow306To330 ++
      originalWitnessWindow330To354 ++
      originalWitnessWindow354To378 ++
      originalWitnessWindow378To402 ++
      originalWitnessWindow402To426 ++
      originalWitnessWindow426To450 ++
      originalWitnessWindow450To464 := by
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
      originalWitnessesChecked090To114,
      originalWitnessesChecked114To138,
      originalWitnessesChecked138To162,
      originalWitnessesChecked162To186,
      originalWitnessesChecked186To210,
      originalWitnessesChecked210To234,
      originalWitnessesChecked234To258,
      originalWitnessesChecked258To282,
      originalWitnessesChecked282To306,
      originalWitnessesChecked306To330,
      originalWitnessesChecked330To354,
      originalWitnessesChecked354To378,
      originalWitnessesChecked378To402,
      originalWitnessesChecked402To426,
      originalWitnessesChecked426To450,
      originalWitnessesChecked450To464, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 37
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150
