module

public import R865MarkedCore148Part004
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial148MaskPermissionsTreeWindow012
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore148Part005
public import R865MarkedCore148Part006
public import R865MarkedCore148Part007

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[3, 10, 21, 27, 28, 33], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 15, 17, 23, 24, 27, 29, 31, 39, 42, 59, 61, 62, 63, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 93, 94, 95, 96, 97, 98, 99, 100, 106, 107, 120, 121, 123, 124], #[0, 2, 35434465983339138414606, 8, 0, 0, 0, 89132022987084559749172166784, 178264045975322041002951180544, 0, 356528092545551578383035401216, 2048, 4722438541563211550720, 35417748621522339133440, 4398046527488, 7086540160087470807042, 0, 4724744419757334335490, 0, 0, 0, 0, 0, 7083657812344817326080, 4722438541563211550720, 0, 0, 134217728, 0, 21267810191879004509330431262041571328, 0, 4400193994752, 0, 0, 0, 0, 0, 0, 0, 4947802324992, 0, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 35434465983339138383872, 356526732504004511925213855744, 0, 0, 0, 89131682976697793134716780544, 178263365954548507774040408064, 0, 356526732504004511925213855744, 35417748621522339102720, 0, 35417748621522339102720, 0, 340010386766614455386240, 680020773533228910772480, 356528092536328206346180625408, 89132022986508098996868743296, 178264045973016197993737486592, 356528092536328206346180625408, 31901471898903262943950559525241618432, 21267647932602175295967039683494412288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89131682976121332382413357056, 178263365952242664764826714112, 356526732494781139888359079936, 89131682976121332382413357056, 178263365952242664764826714112, 356526732494781139888359079936, 35889401176650174756211470162190139778, 23926267451100116504140980108216238338, 0, 0, 0, 0, 0, 31901715287818506763995646892928139264, 21267810191879004509330431262041571328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886259030593822280549448810880, 23926103924172687062548187032965873920, 0, 31901471898903262943950559525241618432, 21267647932602175295967039683494412288, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[75]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness075
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 75).take 1

theorem originalWitnessesChecked075To076 :
    (originalWitnessWindow075To076).all originalWitnessChecker = true :=
  OriginalBitwiseWitness075.archivedCoordinatePassed

#print axioms originalWitnessesChecked075To076

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 4, 15, 31], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 46, 47, 48, 49, 55, 58, 99, 101, 103, 104, 113, 115, 117, 118], #[0, 0, 4, 8, 16, 332327281355832619896938662274793504, 4194368, 0, 0, 0, 0, 2048, 0, 33562624, 288230376151728128, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589254829054401445888, 288371113640067072, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550417059745597776704295863299604532, 0, 373868191525311697384055995059142692, 0, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625156200664662016, 0, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[76]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness076
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 76).take 1

theorem originalWitnessesChecked076To077 :
    (originalWitnessWindow076To077).all originalWitnessChecker = true :=
  OriginalBitwiseWitness076.archivedCoordinatePassed

#print axioms originalWitnessesChecked076To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[12, 23, 29, 35], [1, 2, 4, 5, 7, 8, 9, 27, 29, 30, 32, 33, 35, 36, 43, 45, 46, 51, 53, 75, 76, 78, 79, 81, 82, 84, 85, 87, 88, 99, 100, 101, 103, 104, 106, 108, 110, 111, 113, 114, 120, 121, 126, 127], #[0, 264452523040700131966986, 4, 0, 4333463576880202209016494000439348, 2943484693729948670275354506559524, 0, 128, 137515311981164412220212480, 9007199254741504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 152324653271443622294716416, 2920666982925840541048413848862720, 0, 4299870835974154129876831365496832, 2920666982925840541048413848862720, 0, 135399691796838845524213760, 135399691796838811164475392, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 596262602047788663084304086024622964736, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 264452523040700131966986, 0, 137515311981164412220212480, 137515311981164412220212480, 0, 152324653271443622294716416, 152324653271443622294716416, 0, 135399691796838811164475392, 135399691796838811164475392, 0, 596262602047788663084304086024622964736, 596262602047788663084304086024622964736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10775030101939949912721977245712, 605567244920272085104743707162206797888, 2943484693729948670275353432817696, 0, 4333463576880202209016492792479792, 2943484693729948670275353432817696, 0, 4299870835974154129876830157537280, 0, 2920666982925840541048412775120896, 0, 4299870835974154129876830157537280, 2920666982925840541048412775120896, 0, 596439140139895649689299520712395980800, 596262602046705465549929202362225786880, 0, 0, 0, 0, 0, 605567244920272085104743707162206797888, 605567244920272085104743707162206797888, 0, 0, 0, 0, 596262602046705465549929202362225786880, 596262602046705465549929202362225786880, 0]⟩

theorem originalAddress : certificate.witnesses[77]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness077
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 77).take 1

theorem originalWitnessesChecked077To078 :
    (originalWitnessWindow077To078).all originalWitnessChecker = true :=
  OriginalBitwiseWitness077.archivedCoordinatePassed

#print axioms originalWitnessesChecked077To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 4, 8, 12, 24, 31, 35], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 29, 31, 35, 38, 39, 40, 43, 45, 46, 48, 49, 51, 53, 75, 76, 77, 78, 80, 81, 83, 84, 86, 87, 88, 99, 100, 101, 103, 104, 113, 114, 115, 117, 118, 120, 121, 126, 127], #[0, 2, 4, 8, 16, 332327281355832619896938662274793504, 4194368, 128, 0, 9007199254741504, 78580178274951171233809408, 2048, 1099511631872, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 1100048498688, 0, 87042659012253577604235264, 0, 0, 0, 96714065569170643214139392, 0, 0, 77371252455336542059102208, 1649267441664, 1099511627776, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 70368744177664, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455386240, 172799639454825108586665060283505967360, 88402700559320033278297088, 98225222843688929682523264, 0, 78580178274951171233809408, 108803323765316934961201152, 0, 87042659012253575456751616, 96714065569170643214139392, 0, 77371252455336542059102208, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10385227542369769371770537103065088, 172820409909909168104635085720987369472, 373868191525311697384055995059142656, 0, 498490922033748929845407993412190208, 332327281355832619896938662274793472, 0, 0, 0, 0, 0, 0, 0, 0, 10384593717069655257069788751462400, 170161952650688736130598070103723474944, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 259199459182236642848837290581892792320, 172799639454824428565891527054595194880, 0, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0]⟩

theorem originalAddress : certificate.witnesses[78]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness078
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 78).take 1

theorem originalWitnessesChecked078To079 :
    (originalWitnessWindow078To079).all originalWitnessChecker = true :=
  OriginalBitwiseWitness078.archivedCoordinatePassed

#print axioms originalWitnessesChecked078To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[8, 13, 15, 26, 33, 34], [1, 3, 7, 10, 11, 12, 14, 27, 29, 31, 39, 40, 43, 45, 47, 51, 54, 55, 56, 58, 75, 76, 77, 78, 80, 81, 82, 83, 87, 89, 90, 92, 99, 100, 102, 106, 107, 109, 120, 121, 122, 123, 124, 125], #[0, 2, 0, 8, 0, 0, 0, 432923383888333680940760009766378407128, 0, 0, 346347015292700840568107239756384961608, 2048, 4096, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 536870912, 0, 42541137199170202273016176332125503488, 0, 0, 0, 0, 0, 0, 0, 1649267441664, 1099511627776, 0, 0, 8796093022208, 0, 72092778410016768, 0, 140737488355328, 0, 0, 0, 426277187498955691368098774789407113216, 0, 0, 341030057674138208818686491176126644224, 36028797018963968, 72057594037927936, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329228629610555997405274423087333504, 23926267451100116504140980107679367424, 5316957618562631749420748580258317312, 432923383888333680940758452857913476224, 0, 346347015292700840568105973118989763584, 10633905095939502254665215630752350208, 21267810191879004509330431261504700416, 42541137199170202273016176312798150656, 0, 0, 0, 426277187498955691368097217880942182400, 0, 341030057674138208818685224538731446272, 426277187498955691368097217880942182400, 0, 341030057674138208818685224538731446272, 0, 0, 0, 0, 0, 0, 11963133725550058252070490053973901440, 23926267451100116504140980108216238336, 0, 47858094817732834022436924912383820800, 0, 0, 0, 10633905095939502254665215630886567936, 21267810191879004509330431262041571328, 0, 42541137199170202273016176332125503488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11963133725550058252070490053839683712, 23926267451100116504140980107679367424, 47858094817732834022436924893056467968, 10633905095939502254665215630752350208, 21267810191879004509330431261504700416, 42541137199170202273016176312798150656, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[79]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness079
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 79).take 1

theorem originalWitnessesChecked079To080 :
    (originalWitnessWindow079To080).all originalWitnessChecker = true :=
  OriginalBitwiseWitness079.archivedCoordinatePassed

#print axioms originalWitnessesChecked079To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[1, 3, 12, 24, 30, 33, 36], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 18, 20, 21, 23, 24, 27, 29, 31, 32, 34, 35, 38, 43, 46, 47, 51, 53, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 89, 99, 100, 102, 103, 105, 106, 107, 109, 110, 112, 113, 116, 120, 121, 122, 123, 124, 126, 128], #[0, 2, 4, 8, 16, 2097184, 5232861677742130969378408011661376, 128, 0, 9007199254741504, 78580178274951171233809408, 25335810, 16912386, 0, 0, 32768, 0, 16908288, 2359296, 0, 3145728, 2097152, 0, 25329664, 16908288, 0, 0, 134217728, 0, 21267810191840318883102763059731496960, 0, 2147483648, 6490371073168534535663141886361600, 0, 5192296858534827628530513509089280, 96714065569170643214139392, 0, 0, 77371252455336542059102208, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 340365443671293990725073926247973650432, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37778931862957161709568, 23926103924133396973410711516068446208, 151115727451828646838272, 98225222843688620444876800, 0, 78580178274950896355901440, 2417851639229258349412352, 21267647932563489669739371481184337920, 87042659012253300578844672, 96714065569170333976494080, 0, 77371252455336267181195264, 425352958651946791853771621961522216960, 0, 340282366921557433483017297569217773568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 633825300114114700748351602688, 23926267451055915153861320159759695872, 0, 5070602400912917605986812821504, 6541077097177663711722988539740160, 0, 5232861677742130969378390831792128, 81129638414606681695789005144064, 21267810191835483179824304542495801344, 0, 5841333965851681082096808370372608, 6490371073168534535663120411525120, 0, 5192296858534827628530496329220096, 425446419994626706226531808223636226048, 0, 0, 340365443670675020705431095373035732992, 0, 0, 0, 1329227995784915872903807060280344576, 23926103924128485712268527085046202368, 345599278904078126954989835672889589760, 31901471898837980949691369446728269824, 21267647932558653966460912964485513216, 0, 425352958651173079329218259289710264320, 0, 340282366920938463463374607431768211456]⟩

theorem originalAddress : certificate.witnesses[80]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness080
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 80).take 1

theorem originalWitnessesChecked080To081 :
    (originalWitnessWindow080To081).all originalWitnessChecker = true :=
  OriginalBitwiseWitness080.archivedCoordinatePassed

#print axioms originalWitnessesChecked080To081

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[8, 15, 25, 26, 30, 33], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 27, 29, 31, 32, 34, 39, 40, 43, 45, 47, 51, 52, 54, 55, 58, 75, 76, 77, 78, 79, 80, 81, 82, 87, 88, 89, 90, 91, 92, 99, 100, 102, 103, 105, 106, 107, 109, 110, 112, 120, 121, 123, 124], #[0, 2, 0, 8, 59822536758702327807249764516162981080, 0, 47858094817732834022436929310430348360, 86410204954954924062704300678856048768, 172820409909909848125408618949898141952, 0, 346347015292700840568107239756384961536, 2048, 1099511631872, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 536870912, 0, 42541137199170202273016180730172014592, 53176340369324338234588529539191668736, 0, 42541137199170202273016180730172014592, 0, 0, 0, 0, 1649267441664, 1099511627776, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 0, 140737488355328, 0, 0, 0, 85080976325344368065299026255768715264, 170161952650688736130598070103723474944, 0, 341030057674138208818686491176126644224, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329228629610555997405274423087333504, 2658457259221111994810548846174667008, 346347015292700840568105973118989763584, 86410204954954924062704291882763026560, 172820409909909848125408583765526053120, 346347015292700840568105973118989763584, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 0, 0, 0, 85080976325344368065299017459675693056, 170161952650688736130598034919351386112, 341030057674138208818685224538731446272, 85080976325344368065299017459675693056, 170161952650688736130598034919351386112, 341030057674138208818685224538731446272, 0, 0, 0, 0, 0, 0, 11963133725550058252070490053973901440, 23926267451100116504140980108216238336, 0, 47858094817732834022436929310430331904, 59822536758702327807249764516162962560, 0, 47858094817732834022436929310430331904, 10633905095939502254665215630886567936, 21267810191879004509330431262041571328, 0, 42541137199170202273016180730172014592, 53176340369324338234588529539191668736, 0, 42541137199170202273016180730172014592, 0, 0, 0, 0, 0, 0, 0, 35889401176650174756211470161519051136, 23926267451100116504140980107679367424, 0, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[81]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness081
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 81).take 1

theorem originalWitnessesChecked081To082 :
    (originalWitnessWindow081To082).all originalWitnessChecker = true :=
  OriginalBitwiseWitness081.archivedCoordinatePassed

#print axioms originalWitnessesChecked081To082

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[10, 13, 32, 33], [1, 3, 4, 6, 11, 12, 14, 27, 29, 31, 39, 42, 43, 45, 47, 48, 50, 55, 56, 75, 76, 81, 82, 99, 100, 102, 103, 105, 106, 107, 113, 116, 117, 119, 120, 121, 123, 124], #[0, 2, 0, 8, 432923383888333680940760009766378407128, 0, 346347015292700840568107239756384961608, 0, 0, 0, 0, 2048, 72057594037932032, 0, 4398046527488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 21267810191879004509330431262041571328, 0, 4400193994752, 0, 0, 0, 0, 0, 0, 0, 4947802324992, 0, 0, 4398046511104, 8796093022208, 0, 72092778410016768, 0, 341030057674138208818686491176126644224, 426277187498955691368098774789407113216, 0, 341030057674138208818686491176126644224, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889401176650174756211470162190139778, 23926267451100116504140980108216238338, 0, 0, 0, 0, 31901715287818506763995646892928139264, 21267810191879004509330431262041571328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329228629610555997405274423087333504, 23926267451100116504140980107679367424, 0, 346347015292700840568105973118989763584, 432923383888333680940758452857913476224, 0, 346347015292700840568105973118989763584, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 0, 0, 0, 0, 426277187498955691368097217880942182400, 0, 0, 341030057674138208818685224538731446272, 426277187498955691368097217880942182400, 0, 341030057674138208818685224538731446272, 35889401176650174756211470161519051136, 23926267451100116504140980107679367424, 0, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[82]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness082
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 82).take 1

theorem originalWitnessesChecked082To083 :
    (originalWitnessWindow082To083).all originalWitnessChecker = true :=
  OriginalBitwiseWitness082.archivedCoordinatePassed

#print axioms originalWitnessesChecked082To083

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[12, 17, 18, 28, 31, 36], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 53, 59, 62, 63, 64, 65, 66, 67, 70, 75, 77, 78, 80, 87, 89, 93, 95, 96, 98, 99, 101, 102, 103, 104, 113, 115, 116, 117, 118, 120, 122, 126, 128], #[0, 0, 4, 8, 16, 32, 73786976294838206528, 128, 0, 9007199254741504, 316913860163468585720761811968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 341030057674138208818974721552278355968, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 41505174165846491136, 9223372036854775808, 18446744073709551616, 36893488147419103232, 73786976294838206464, 396140813899487261274807468032, 0, 0, 316912651237648971091587104768, 0, 0, 0, 0, 1700051933833072276931720, 0, 1360041547066457821545480, 396142325056761779561275851904, 0, 316913860163468585720761811968, 0, 0, 0, 0, 0, 0, 426100649405765507229016678019295608832, 0, 341030057674138208818974721552278355968, 0, 0, 0, 445658415480125844307627212800, 0, 356526732504004511925213855744, 396140813899487261274807468032, 0, 316912651237648971091587104768, 176548868220286079320239868240461840, 0, 373868191525311697384055995059142688, 346347015292699480526848403674715127872, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 176538093190184139370327146263216128, 0, 373845373814507589254829054401445888, 341030057674138208818974721552278355968, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 432746835020111694809794167202012725312, 0, 346347015292699480526848403674715127872, 0, 0, 0, 426100649405765507229016678019295608832, 0, 341030057674138208818974721552278355968]⟩

theorem originalAddress : certificate.witnesses[83]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness083
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 83).take 1

theorem originalWitnessesChecked083To084 :
    (originalWitnessWindow083To084).all originalWitnessChecker = true :=
  OriginalBitwiseWitness083.archivedCoordinatePassed

#print axioms originalWitnessesChecked083To084

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 4, 20, 28, 31, 35], [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 46, 48, 49, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 99, 100, 101, 103, 104, 113, 114, 115, 117, 118, 120, 121, 126, 127], #[0, 2, 4, 8, 16, 334923429785100033711203919029338144, 4194368, 445660115532636138132207568008, 0, 0, 356528092545551578383035401224, 2048, 4722366482869645217792, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10466357180784376053466326242426880, 0, 194088220101788172613965516983028940800, 376788858508237537925104408908005376, 0, 502385144677650050566805878544007168, 334923429785100033711203919029338112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 4724672325878858907648, 0, 356526732504004511925213855744, 0, 0, 0, 445658415480702305059930636288, 0, 0, 356526732504004511925213855744, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 194067287387427283882632099967000379648, 356528092536328206346180625408, 445660115522836305343049368704, 0, 356528092536328206346180625408, 0, 0, 0, 0, 0, 0, 291100931081139905792787850107134410752, 194067287387426603861858566738089607168, 0, 0, 0, 0, 445658415470902472270772436992, 0, 356526732494781139888359079936, 445658415470902472270772436992, 0, 356526732494781139888359079936, 10466357180784376053466326242426880, 194088220101788172613965516983028940800, 376788858508237537925104408908005376, 0, 502385144677650050566805878544007168, 334923429785100033711203919029338112, 0, 0, 0, 0, 0, 0, 0, 0, 10466357180784376053466326242426880, 194088220101788172613965516983028940800, 376788858508237537925104408908005376, 0, 502385144677650050566805878544007168, 334923429785100033711203919029338112, 0, 291100931081139905792787850107134410752, 194067287387426603861858566738089607168, 0, 0, 0, 0, 291100931081139905792787850107134410752, 194067287387426603861858566738089607168, 0]⟩

theorem originalAddress : certificate.witnesses[84]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness084
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 84).take 1

theorem originalWitnessesChecked084To085 :
    (originalWitnessWindow084To085).all originalWitnessChecker = true :=
  OriginalBitwiseWitness084.archivedCoordinatePassed

#print axioms originalWitnessesChecked084To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[9, 12, 15, 24], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 38, 39, 41, 43, 46, 47, 51, 53, 55, 58, 75, 77, 78, 80, 81, 83, 84, 86], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 9007199254741504, 78580178274951171233809408, 2048, 0, 2199023263744, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 87042659012253577604235264, 0, 0, 0, 96714065569170643214139392, 0, 0, 77371252455336542059102208, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 0, 9077567998918656, 288371113640067072, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110503375699150009519834248, 0, 88402700559320035425780744, 98225222843688929682523264, 0, 78580178274951171233809408, 108803323765316937242902528, 0, 87042659012253577604235264, 96714065569170643214139392, 0, 77371252455336542059102208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[85]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness085
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 85).take 1

theorem originalWitnessesChecked085To086 :
    (originalWitnessWindow085To086).all originalWitnessChecker = true :=
  OriginalBitwiseWitness085.archivedCoordinatePassed

#print axioms originalWitnessesChecked085To086

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[15, 18, 20, 25, 27, 36], [1, 3, 4, 6, 7, 8, 11, 12, 14, 43, 45, 47, 51, 52, 55, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 75, 76, 77, 78, 79, 87, 88, 89, 90, 91, 93, 94, 96, 97, 99, 102, 113, 116, 120, 122, 126, 128], #[0, 2, 0, 8, 445660136875519031414158806232, 0, 356528111508804486156454478920, 1020031160299843366158722, 680020773533228910772482, 0, 0, 2048, 4722366482869645217792, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 0, 140737488355328, 0, 0, 0, 255232544382316034540640026570740727808, 170161952650688736130598070103723474944, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 2305843009213693952, 0, 356526751467257419698632916992, 445658436823585198341881856000, 0, 356526751467257419698632916992, 267395048930669840156453765120, 178263365954548507774040408064, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 680020773533228910772480, 345599278909650217173339127766266676224, 1020031160299843366158720, 680020773533228910772480, 0, 0, 0, 0, 0, 0, 0, 85070591731627298410041956467017252864, 170141183463254596820083912934034505728, 340282366926509193640176833067323752448, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 432092565684944099391017663110691423368, 0, 0, 345682360729989175328313362431835374600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425446420001590118947532488001848344576, 0, 0, 340365443676245750882233461746079629312, 0, 0, 0, 431999098637062771466671657908019659904, 0, 345599278909650217173339127766266676224, 0, 0, 0, 425352958658136492050218789534341005312, 0, 340282366926509193640176833067323752448]⟩

theorem originalAddress : certificate.witnesses[86]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness086
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 86).take 1

theorem originalWitnessesChecked086To087 :
    (originalWitnessWindow086To087).all originalWitnessChecker = true :=
  OriginalBitwiseWitness086.archivedCoordinatePassed

#print axioms originalWitnessesChecked086To087

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 4, 13, 17, 27, 36], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 47, 55, 56, 59, 61, 62, 64, 65, 67, 68, 75, 76, 77, 78, 79, 87, 89, 93, 94, 96, 97, 99, 102, 113, 116, 120, 122, 126, 128], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 267396068962406600752123347330, 178264045975322041002951180546, 0, 0, 2048, 72057594037932032, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 340365443676245750882233461746079629312, 0, 0, 0, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 0, 0, 0, 0, 0, 340010386766614455386240, 178264045973016197993737486592, 345599278909650217173339127766266676224, 267396068959524296990606229888, 178264045973016197993737486592, 0, 0, 0, 0, 0, 0, 0, 425352958658136492050218789534341005312, 0, 340282366926509193640176833067323752448, 0, 0, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 432092565684944099391017663110691423368, 0, 0, 345682360729989175328313362431835374600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425446420001590118947532488001848344576, 0, 0, 340365443676245750882233461746079629312, 0, 0, 0, 431999098637062771466671657908019659904, 0, 345599278909650217173339127766266676224, 0, 0, 0, 425352958658136492050218789534341005312, 0, 340282366926509193640176833067323752448]⟩

theorem originalAddress : certificate.witnesses[87]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness087
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 87).take 1

theorem originalWitnessesChecked087To088 :
    (originalWitnessWindow087To088).all originalWitnessChecker = true :=
  OriginalBitwiseWitness087.archivedCoordinatePassed

#print axioms originalWitnessesChecked087To088

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[1, 5, 13, 18, 19, 26, 27], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 23, 26, 43, 45, 47, 51, 54, 55, 56, 59, 61, 62, 63, 64, 66, 67, 68, 69, 75, 76, 77, 78, 79, 80, 87, 89, 90, 92, 93, 94, 96, 97], #[0, 2, 4, 8, 16, 2097184, 73786976294838206528, 128, 158456929786586387681028079872, 590295810358705652224, 4952969082979150127280686080, 2048, 72057594037932032, 0, 67125248, 32768, 0, 0, 2359296, 67633152, 3145728, 2097152, 0, 75497472, 0, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 5570730176802366373043896320, 0, 0, 0, 6189700196447167572818788352, 0, 0, 4951760157159535498105978880, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 158456325323676580366440726528, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455386240, 178264045973016197993737486592, 5572090218349292093377086464, 302231454903657293676672, 158456929786586387681028079872, 4952969082979150127280686080, 0, 0, 0, 0, 0, 0, 6963412721000530244630740992, 0, 5570730176802225635555540992, 6189700196447167572818788352, 0, 4951760157159535498105978880, 267395048928363997147240071168, 178263365952242664764826714112, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[88]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness088
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 88).take 1

theorem originalWitnessesChecked088To089 :
    (originalWitnessWindow088To089).all originalWitnessChecker = true :=
  OriginalBitwiseWitness088.archivedCoordinatePassed

#print axioms originalWitnessesChecked088To089

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[15, 20, 25, 28], [1, 3, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 52, 55, 58, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 79, 80, 87, 88, 90, 91, 93, 95, 96, 98], #[0, 2, 0, 8, 0, 0, 0, 340010386766614455386240, 172799639454825108586665060283505967360, 0, 356528092536328206346180625408, 2048, 4722366482869645217792, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 0, 288371113640067072, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 4724672325878858907648, 0, 356526732504004511925213855744, 0, 0, 0, 445658415470902472270772436992, 0, 0, 356526732494781139888359079936, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 172799639454825108586665060283505967360, 356528092536328206346180625408, 340010386766614455386240, 172799639454825108586665060283505967360, 356528092536328206346180625408, 0, 0, 0, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 445658415470902472270772436992, 0, 356526732494781139888359079936, 445658415470902472270772436992, 0, 356526732494781139888359079936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[89]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness089
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 89).take 1

theorem originalWitnessesChecked089To090 :
    (originalWitnessWindow089To090).all originalWitnessChecker = true :=
  OriginalBitwiseWitness089.archivedCoordinatePassed

#print axioms originalWitnessesChecked089To090

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow090To114 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 90).take 24

theorem originalWitnessesChecked090To114 :
    (originalWitnessWindow090To114).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked090To114

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow114To138 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 114).take 24

theorem originalWitnessesChecked114To138 :
    (originalWitnessWindow114To138).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked114To138

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow138To162 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 138).take 24

theorem originalWitnessesChecked138To162 :
    (originalWitnessWindow138To162).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked138To162

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow162To186 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 162).take 24

theorem originalWitnessesChecked162To186 :
    (originalWitnessWindow162To186).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked162To186

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow186To210 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 186).take 24

theorem originalWitnessesChecked186To210 :
    (originalWitnessWindow186To210).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked186To210

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow210To234 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 210).take 24

theorem originalWitnessesChecked210To234 :
    (originalWitnessWindow210To234).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked210To234

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow234To258 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 234).take 24

theorem originalWitnessesChecked234To258 :
    (originalWitnessWindow234To258).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked234To258

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow258To282 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 258).take 24

theorem originalWitnessesChecked258To282 :
    (originalWitnessWindow258To282).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked258To282

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow282To306 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 282).take 24

theorem originalWitnessesChecked282To306 :
    (originalWitnessWindow282To306).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked282To306

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow306To330 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 306).take 24

theorem originalWitnessesChecked306To330 :
    (originalWitnessWindow306To330).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked306To330

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow330To354 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 330).take 24

theorem originalWitnessesChecked330To354 :
    (originalWitnessWindow330To354).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked330To354

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow354To378 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 354).take 24

theorem originalWitnessesChecked354To378 :
    (originalWitnessWindow354To378).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked354To378

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow378To402 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 378).take 24

theorem originalWitnessesChecked378To402 :
    (originalWitnessWindow378To402).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked378To402

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow402To426 :
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 402).take 24

theorem originalWitnessesChecked402To426 :
    (originalWitnessWindow402To426).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked402To426

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
      originalWitnessWindow402To426 := by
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
      originalWitnessesChecked402To426, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 37
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148
