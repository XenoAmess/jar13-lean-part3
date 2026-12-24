module

public import R865MarkedCore161Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial161MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore161Part004

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[12, 17, 18, 23], [1, 2, 7, 8, 9, 11, 12, 13, 39, 41, 42, 47, 48, 51, 53, 55, 57, 58, 63, 65, 67, 68, 71, 72, 74, 75, 83, 84, 86, 87], #[0, 2, 4, 0, 0, 0, 0, 128, 154780283842816966500811008, 36893488147419103744, 0, 2048, 295147905179352829952, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 174085318024790275157655552, 9011597301252096, 0, 0, 0, 0, 232113757366431014008651776, 154742504910954009339101184, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 295292020367428681728, 37181718523570814976, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 261191728984703603191054722, 174127819323136101964579074, 0, 232170425764225449751216512, 154780283842816966500811008, 0, 0, 0, 0, 0, 0, 0, 261127977037184862980669440, 174085318024790275157655552, 0, 232113757366431014008651776, 154742504910954009339101184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 125) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 125).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034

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
    ((certificate.witnesses.toList.drop 34).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 34).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness034

def originalWitnessWindow034To035 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 21, 27, 34], [1, 2, 3, 4, 5, 7, 8, 9, 23, 25, 26, 28, 29, 31, 32, 39, 42, 43, 47, 49, 71, 72, 73, 74, 75, 77, 78, 80, 81, 83, 85, 95, 97, 98, 99, 100, 102, 104, 106, 107, 109, 112, 116, 118, 122, 124], #[0, 9669045373675622373524874, 4, 37858987111848489573185116962061025370, 270841473555012638063530875027508, 183967793358121791892209656660004, 0, 128, 8594706998822777911248256, 562949953421824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 9520290829465228549292032, 182541686432865033815525865553920, 0, 268741927248384633117301960343552, 182541686432865033815525865553920, 0, 8462480737302427845263360, 8462480737302427845263360, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 567347999932416, 37277446258811177951479650823180386304, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16528282690043758247946, 9669045373675620217652490, 37847952807584721693227601970295996490, 8594706998822775763764480, 8594706998822775763764480, 0, 9520290829465226393419776, 9520290829465226393419776, 0, 8462480737302425697779712, 8462480737302425697779712, 0, 37266412627986791442769005376538935296, 0, 37266412627986791442769005376538935296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 0, 183967793358121791892209589551136, 37858987111780773199003996139647139920, 270841473555012638063530799530032, 183967793358121791892209589551136, 0, 268741927248384633117301884846080, 0, 182541686432865033815525798445056, 0, 268741927248384633117301884846080, 182541686432865033815525798445056, 0, 37277446258743478105581220044524748800, 0, 0, 37277446258743478105581220044524748800, 0, 0, 0, 37847952807517005319046481697637924928, 0, 37847952807517005319046481697637924928, 0, 0, 0, 37266412627919091596870575147639111680, 0, 37266412627919091596870575147639111680]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 125) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 125).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035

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
    ((certificate.witnesses.toList.drop 35).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 35).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness035

def originalWitnessWindow035To036 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[16, 17, 21, 26, 27, 28], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 25, 26, 27, 28, 29, 30, 31, 32, 55, 58, 59, 60, 62, 63, 65, 66, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 89, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108], #[0, 9669045373675631030568846, 4, 8, 16, 163526927429441592793075250364448, 64, 128, 8594706998822786501183360, 36893488147419103744, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 9520290829465237206335488, 182541686432865033815525865553920, 365083372865730067631051731107840, 81129638414606681695789273579520, 162259276829213363391578547159040, 324518553658426726783157094318080, 8462480737302436435197952, 8462480737302436435197952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 37181718523570814976, 576460752303423488, 5764607523034234880, 0, 4611686018427387904, 9223372036854775808, 0, 36893488147419103232, 19807040702353060693224194048, 0, 0, 0, 0, 106253245864567017309320, 9669045373675630921516936, 22283005784096973648939713544, 94447329657392904275072, 8594706998822786501183360, 19807116260216786607547614208, 9520290829465237097283584, 9520290829465237097283584, 0, 8462480737302436435197952, 8462480737302436435197952, 0, 0, 0, 0, 0, 0, 0, 27853650967507865269226700800, 0, 22282920781500281995325865984, 24758800868717953829675466752, 0, 19807040702353060693224194048, 86873680196890846171321218367504, 0, 183967793358121791892209656660000, 367935586716243583784419313320000, 81763463714720796396537625182224, 163526927429441592793075250364448, 327053854858883185586150500728896, 86200240815519599301776094789632, 0, 182541686432865033815525865553920, 365083372865730067631051731107840, 81129638414606681695789273579520, 162259276829213363391578547159040, 324518553658426726783157094318080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 125) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 125).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036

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
    ((certificate.witnesses.toList.drop 36).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 36).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness036

def originalWitnessWindow036To037 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow037To061 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 37).take 24

theorem originalWitnessesChecked037To061 :
    (originalWitnessWindow037To061).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked037To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow061To085 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 61).take 24

theorem originalWitnessesChecked061To085 :
    (originalWitnessWindow061To085).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked061To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow085To109 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 85).take 24

theorem originalWitnessesChecked085To109 :
    (originalWitnessWindow085To109).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked085To109

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow109To133 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 109).take 24

theorem originalWitnessesChecked109To133 :
    (originalWitnessWindow109To133).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked109To133

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow133To157 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 133).take 24

theorem originalWitnessesChecked133To157 :
    (originalWitnessWindow133To157).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked133To157

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow157To181 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 157).take 24

theorem originalWitnessesChecked157To181 :
    (originalWitnessWindow157To181).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked157To181

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow181To205 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 181).take 24

theorem originalWitnessesChecked181To205 :
    (originalWitnessWindow181To205).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked181To205

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow205To229 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 205).take 24

theorem originalWitnessesChecked205To229 :
    (originalWitnessWindow205To229).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked205To229

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow229To253 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 229).take 24

theorem originalWitnessesChecked229To253 :
    (originalWitnessWindow229To253).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked229To253

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow253To277 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 253).take 24

theorem originalWitnessesChecked253To277 :
    (originalWitnessWindow253To277).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked253To277

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow277To301 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 277).take 24

theorem originalWitnessesChecked277To301 :
    (originalWitnessWindow277To301).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked277To301

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow301To325 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 301).take 24

theorem originalWitnessesChecked301To325 :
    (originalWitnessWindow301To325).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked301To325

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow325To349 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 325).take 24

theorem originalWitnessesChecked325To349 :
    (originalWitnessWindow325To349).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked325To349

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow349To373 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 349).take 24

theorem originalWitnessesChecked349To373 :
    (originalWitnessWindow349To373).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked349To373

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow373To397 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 373).take 24

theorem originalWitnessesChecked373To397 :
    (originalWitnessWindow373To397).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked373To397

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow397To404 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 397).take 7

theorem originalWitnessesChecked397To404 :
    (originalWitnessWindow397To404).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked397To404

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
      originalWitnessWindow037To061 ++
      originalWitnessWindow061To085 ++
      originalWitnessWindow085To109 ++
      originalWitnessWindow109To133 ++
      originalWitnessWindow133To157 ++
      originalWitnessWindow157To181 ++
      originalWitnessWindow181To205 ++
      originalWitnessWindow205To229 ++
      originalWitnessWindow229To253 ++
      originalWitnessWindow253To277 ++
      originalWitnessWindow277To301 ++
      originalWitnessWindow301To325 ++
      originalWitnessWindow325To349 ++
      originalWitnessWindow349To373 ++
      originalWitnessWindow373To397 ++
      originalWitnessWindow397To404 := by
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
      originalWitnessesChecked037To061,
      originalWitnessesChecked061To085,
      originalWitnessesChecked085To109,
      originalWitnessesChecked109To133,
      originalWitnessesChecked133To157,
      originalWitnessesChecked157To181,
      originalWitnessesChecked181To205,
      originalWitnessesChecked205To229,
      originalWitnessesChecked229To253,
      originalWitnessesChecked253To277,
      originalWitnessesChecked277To301,
      originalWitnessesChecked301To325,
      originalWitnessesChecked325To349,
      originalWitnessesChecked349To373,
      originalWitnessesChecked373To397,
      originalWitnessesChecked397To404, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 35
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161
