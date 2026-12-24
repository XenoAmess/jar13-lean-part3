module

public import R865MarkedCore204Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial204MaskPermissionsTreeWindow010
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore204Part006

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[18, 23, 30, 32], [2, 3, 4, 6, 7, 12, 14, 15, 29, 32, 33, 34, 36, 42, 45, 63, 66, 67, 68, 71, 76, 78, 80, 83, 84, 87, 96, 99, 100, 103, 104, 106, 107, 109, 113, 115, 116, 118], #[0, 0, 4, 8, 16, 0, 332956036053545821679518145830715456, 2361183241434822606976, 0, 0, 0, 0, 4096, 0, 302231454903657293692928, 10141359544330745919692360155136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 373845373814507589254195808718290944, 10775030101939949947914939269120, 415383748682786210282439792236953600, 0, 332306998946228968225951833789562880, 0, 0, 0, 0, 0, 11408855402054064653052747448320, 0, 0, 10141204801825835247157997731840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 302305241879952131883008, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 0, 0, 0, 0, 377789318629571617095680, 0, 302231454903657293676544, 0, 12122093830332844729667499888648, 0, 0, 10775194515851417537482699341832, 11409029487372089159653905174528, 0, 0, 10141359544330745919692360155136, 0, 0, 0, 0, 0, 0, 0, 0, 12121908864682443691403769806848, 0, 0, 10775030101939949947914939269120, 11408855402054064653052747448320, 0, 0, 10141204801825835247157997731840, 468219425700298811736822386668863572, 0, 374575540560239049389457909764587588, 416195045066932277099397682288394320, 0, 332956036053545821679518145830715456, 0, 0, 0, 467306717268134486567744760360992768, 0, 373845373814507589254195808718290944, 415383748682786210282439792236953600, 0, 332306998946228968225951833789562880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032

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
    ((certificate.witnesses.toList.drop 32).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 32).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness032

def originalWitnessWindow032To033 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[8, 10, 12, 32], [2, 3, 4, 6, 7, 8, 10, 11, 29, 32, 33, 34, 36, 38, 41, 46, 49, 50, 51, 54, 55, 57, 104, 106, 107, 109, 113, 115, 116, 118], #[0, 0, 4, 8, 16, 0, 332956036053545821679518145830715456, 18014398509482112, 256, 0, 144115188075856896, 2199023257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 373845373814507589254195808718290944, 2207613190144, 415383748682786210282439792236953600, 0, 332306998946228968225951833789562880, 0, 2473901162496, 0, 0, 2199023255552, 0, 0, 0, 0, 70368744177664, 0, 0, 144678138029277184, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 468219425700298811736822386668863572, 0, 374575540560239049389457909764587588, 416195045066932277099397682288394320, 0, 332956036053545821679518145830715456, 0, 0, 0, 467306717268134486567744760360992768, 0, 373845373814507589254195808718290944, 415383748682786210282439792236953600, 0, 332306998946228968225951833789562880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[33]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness033
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033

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
    ((certificate.witnesses.toList.drop 33).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 33).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness033

def originalWitnessWindow033To034 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[3, 12, 16, 26], [2, 3, 8, 10, 11, 12, 14, 15, 16, 19, 20, 21, 24, 25, 27, 46, 49, 50, 55, 57, 59, 62, 80, 82, 84, 86, 88, 90, 92, 94], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 144115188075856896, 16779264, 4096, 0, 19884411881021420665701416960, 4611686018427420672, 65536, 0, 0, 21044980667851464673419853824, 17825792, 18874368, 0, 0, 16777216, 24758800785707605498150256640, 0, 19807040628566084398520205312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 0, 144678138029277184, 4612811918334230528, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26408984529481574321624797188, 0, 21127187623585259457299890180, 0, 24855514851276775832126771200, 0, 19884411881021420665701416960, 0, 26306225834814330841774751744, 0, 21044980667851464673419853824, 0, 24758800785707605498150256640, 0, 19807040628566084398520205312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[18, 20, 22, 29, 31, 32], [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 29, 31, 32, 34, 35, 36, 42, 44, 63, 65, 66, 67, 68, 71, 72, 74, 76, 77, 80, 82, 84, 86, 96, 98, 100, 102, 104, 105, 106, 107, 108, 109, 113, 114, 115, 116, 117, 118], #[0, 2, 4, 2679724917294195434524008108961086570750, 182541686432865033815525261574160, 397449994447574834712160050474506170400800, 794899988895149669424320100949012340801600, 2679724917294195434256530319892298072304, 1914089226638711424266552162578304357716, 0, 1531271381310969139420620427692127306820, 0, 4096, 151115727451828646846464, 5090486812793939044244700282880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79538856449905297291980374016, 0, 397449994082650539559329793438040681873408, 318155425799621189170069241856, 0, 198724997041245730923214991421727823626240, 397449994082491461846429982843455647252480, 794899988164982923692859965686911294504960, 0, 0, 0, 0, 0, 6363108515992423805305875333120, 0, 5090486812793939044244700266496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 151152620939976065941504, 1531270651144223407960485165591080992768, 2679723639502390404468771400284255551488, 2679723639502390404201293611215467053056, 0, 0, 2679723639502390404201293611215467053056, 1914088313930279259941383084951996465152, 0, 1531270651144223407960485165591080992768, 0, 226673591177742970257408, 151115727451828646838272, 0, 0, 6760802798241950291767924969476, 0, 5408642238593560233414769524740, 0, 6363108515992423805305875353600, 0, 5090486812793939044244700282880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6760802798241950291767924948992, 0, 5408642238593560233414769508352, 0, 6363108515992423805305875333120, 0, 5090486812793939044244700266496, 0, 198724997223866956212529930534545065574416, 397449994447733912425059861069091205021728, 794899988895467824850119722138182410043456, 198724997223787417356080025237253085200400, 397449994447574834712160050474506170400800, 794899988895149669424320100949012340801600, 0, 0, 0, 198724997041325269779664896719019804000256, 397449994082650539559329793438040681873408, 794899988165301079118659586876081363746816, 198724997041245730923214991421727823626240, 397449994082491461846429982843455647252480, 794899988164982923692859965686911294504960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[10, 15, 24, 25, 35, 38], [1, 2, 3, 4, 5, 7, 12, 13, 14, 15, 16, 18, 19, 25, 26, 46, 49, 50, 51, 54, 59, 61, 63, 65, 67, 68, 69, 76, 79, 80, 81, 82, 84, 85, 88, 89, 90, 92, 93, 104, 105, 106, 107, 108, 110, 112, 125, 126, 128, 129, 131, 133, 134, 136], #[0, 2, 4, 8, 16, 680565058360430585943771808378262650912, 0, 18014398509482112, 0, 0, 0, 0, 4096, 2545243406396969522122350141440, 2305843009213710336, 604462909807314587385856, 79538856449905297291980374016, 0, 2704321119296780116707384754176, 794899988165301079118659586876081363746816, 0, 0, 0, 0, 0, 3817865109595454283183525199872, 2545243406396969522122350133248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 0, 2306405959167115264, 19140298416324608, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 9223372036854775808, 0, 765635325572111543419782165227603230720, 0, 604610483759904263766016, 1020847100762815391275567537833363111936, 680564733841876927517045025222242074624, 0, 0, 0, 0, 0, 0, 680020773533228910772224, 0, 0, 604462909807314587353088, 79538856449905297291980374016, 2704321119296780116707384754176, 794899988165301079118659586876081363746816, 0, 3817865109595454283183525199872, 2545243406396969522122350133248, 0, 0, 79538856449905297291980374016, 2704321119296780116707384754176, 794899988165301079118659586876081363746816, 0, 3817865109595454283183525199872, 2545243406396969522122350133248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182541686432865033815525261574160, 765635690655484409112956308130707275808, 794899988895149669424320100949012340801600, 1020847587540645878915657712567393976368, 680565058360430585943771808378262650912, 0, 993624985206228654616074957108639118131200, 0, 794899988164982923692859965686911294504960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1148452988358167315074333015620276191232, 765635325572111543382888677080184127488, 0, 1020847100762815391275567537833363111936, 680564733841876927517045025222242074624, 0, 993624985206228654616074957108639118131200, 0, 794899988164982923692859965686911294504960, 993624985206228654616074957108639118131200, 0, 794899988164982923692859965686911294504960, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[3, 19, 24, 25], [1, 3, 8, 9, 11, 12, 13, 15, 16, 18, 20, 21, 24, 25, 26, 63, 65, 67, 72, 73, 76, 79, 80, 81, 84, 85, 88, 89, 92, 93], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 9444732965739290427904, 0, 16779264, 4096, 9942205940510710332850708480, 0, 604462909807314587385856, 65536, 0, 10522490333925732336709926912, 0, 17825792, 18874368, 0, 0, 16777216, 14855280471424563298890153984, 9903520314283042199260102656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 0, 604610483759904263766016, 0, 0, 0, 0, 14167099448608935641088, 9444732965739290427392, 0, 0, 680020773533228910772224, 0, 0, 604462909807314587353088, 15845390717688944592974852098, 10563593811792629728649945090, 0, 0, 14913308910766065499276062720, 9942205940510710332850708480, 0, 0, 15783735500888598505064824832, 10522490333925732336709926912, 0, 0, 14855280471424563298890153984, 9903520314283042199260102656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037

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
    ((certificate.witnesses.toList.drop 37).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 37).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness037

def originalWitnessWindow037To038 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[10, 16, 25, 30, 31, 33], [1, 3, 4, 5, 7, 12, 13, 15, 16, 18, 25, 26, 29, 31, 33, 34, 35, 42, 45, 46, 48, 50, 51, 52, 54, 59, 62, 80, 81, 83, 84, 85, 87, 88, 89, 92, 93, 96, 99, 100, 103, 104, 105, 107, 108, 113, 114, 116, 117, 119, 120, 122, 123], #[0, 2, 0, 8, 16, 324518553658426726783156020576288, 0, 18014398509482112, 0, 0, 0, 0, 4096, 2545243557513849895455603826688, 0, 32768, 4056481905666607947088415502338, 0, 2704321270450554259663034261506, 0, 0, 0, 0, 0, 0, 3817865336270774843183405740032, 2545243557513849895455603826688, 0, 0, 536870912, 0, 186922686907253794627097904359145472, 0, 10775030101939949947914939269120, 249230249209671726169463875342172160, 166153499473114484112975916894781440, 0, 0, 0, 0, 0, 0, 11408855402054064653052747448320, 0, 0, 10141204801825835247157997731840, 70368744177664, 0, 11963051962064242856139048617127182336, 0, 1125899906842624, 2251799813685248, 10633823966279326983234960081870127104, 0, 18014398509481984, 0, 0, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1346899314481427192184800546816, 2704321270413660490040638185472, 0, 10775194515851417537482699341824, 1267669943041343239961545019392, 2545243557513849895455603826688, 0, 10141359544330745919692360155136, 4056481905620490735060420407296, 2704321270413660490040638185472, 0, 0, 3817865336270774843183405740032, 2545243557513849895455603826688, 0, 0, 12121908864682443691403769806848, 0, 0, 10775030101939949947914939269120, 11408855402054064653052747448320, 0, 0, 10141204801825835247157997731840, 547625059298595101446575784722482, 365083372865730067631050523148322, 0, 486777830487640090174734030864432, 324518553658426726783156020576288, 0, 0, 0, 0, 280384030360880691940646855464976384, 186922686907253794627097904359145472, 0, 249230249209671726169463875342172160, 166153499473114484112975916894781440, 0, 17944577943096364284208432188202418176, 11963051962064242856139048617127182336, 0, 15950735949418990474852440122805190656, 10633823966279326983234960081870127104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038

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
    ((certificate.witnesses.toList.drop 38).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 38).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness038

def originalWitnessWindow038To039 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[2, 10, 13, 16, 27, 28, 32, 33], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 19, 20, 21, 23, 25, 28, 29, 31, 32, 34, 36, 42, 43, 46, 48, 50, 51, 52, 54, 55, 58, 59, 62, 80, 81, 83, 84, 85, 87, 88, 91, 92, 95, 96, 97, 100, 101, 104, 105, 106, 107, 108, 109, 113, 115, 116, 118, 119, 120, 122, 123], #[0, 2, 4, 8, 16, 10634148484832985409961743237890703392, 332956036053545821679518145830715456, 18014398509482112, 256, 0, 8389632, 288230376151713792, 4096, 2535339886082686479923090038784, 0, 32768, 65536, 0, 0, 8912896, 42089961335702929346839707648, 10485760, 0, 8388608, 0, 44565841414273689896670461952, 0, 0, 39614081257132168797040410624, 536870912, 0, 2693757525484987486978734817280, 373845373814507589254195808718290944, 0, 415383748682786210282439792236953600, 0, 332306998946228968225951833789562880, 0, 0, 0, 0, 0, 3802951800684688217684249149440, 2535301200456458811789499432960, 0, 0, 70368744177664, 0, 11963051962064242856139048617127182336, 0, 1125899906842624, 2251799813685248, 10633823966279326983234960081870127104, 0, 18014398509481984, 324259173170675712, 0, 0, 288230376151711744, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20551738933448695970009088, 2693798628962854384368527351808, 0, 42254375247170518914598731776, 19342813113834066795302912, 2535339886082686479923090038784, 0, 39768823762042841331402833920, 47351206502665795515193491456, 0, 0, 42089961335702929346838659072, 44565841414273689896670461952, 0, 0, 39614081257132168797040410624, 4040636288227481230464881000448, 2693757525484987486976587333632, 0, 0, 3802951800684688217684249149440, 2535301200456458811789499432960, 0, 0, 182541686432865033815525261574160, 11963417045437108586206398192673620000, 374575540560239049389457905469620288, 162259276829213363391578010288144, 10634148484832985409961743237890703392, 332956036053545821679518145830715456, 0, 0, 0, 467306717268134486567744755529154560, 0, 373845373814507589254195804423323648, 415383748682786210282439792236953600, 0, 332306998946228968225951833789562880, 17944577943096364284208150713225707520, 11963051962064242856138767142150471680, 0, 15950735949418990474852440122805190656, 10633823966279326983234960081870127104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[13, 18, 20, 34], [2, 3, 4, 6, 7, 8, 10, 11, 46, 49, 50, 51, 53, 55, 58, 63, 66, 67, 68, 71, 72, 74, 104, 106, 107, 109, 119, 121, 122, 124], #[0, 0, 4, 8, 16, 0, 21268296969665970819923486475781406784, 2361183241434822606976, 256, 0, 18889465931478580855808, 288230376151713792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 0, 23926103924128485712278097234254364672, 289356276058554368, 26584559915698317458087400204675317760, 0, 21267647932558653966469920163740254208, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 9223372036854775808, 0, 0, 18963252907773419061248, 2508757194024499019776, 2656331146614175432704, 0, 0, 2361183241434822606848, 23611832414348226068480, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29908542613592771465516628800381648980, 0, 23926834090874217172413359335300661316, 26585371212082463524904358094726758480, 0, 21268296969665970819923486475781406784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29907629905160607140347551174073778176, 0, 23926103924128485712278097234254364672, 26584559915698317458087400204675317760, 0, 21267647932558653966469920163740254208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[2, 21, 23, 27], [2, 3, 8, 10, 11, 12, 14, 15, 16, 19, 20, 21, 23, 25, 28, 63, 66, 67, 72, 75, 76, 78, 80, 83, 84, 87, 88, 91, 92, 95], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 8389632, 37778931862957161711616, 4096, 0, 302231454903657293692928, 39768823762042841331402833920, 65536, 0, 0, 8912896, 42089961335702929346839707648, 10485760, 0, 8388608, 0, 44565841414273689896670461952, 0, 0, 39614081257132168797040410624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 302305241879952131883008, 37926505815546838122496, 0, 0, 0, 0, 42501298345826806923264, 0, 0, 37778931862957161709568, 377789318629571617095680, 0, 302231454903657293676544, 0, 47536172153066833778924687368, 0, 0, 42254375247170518914599780360, 44739926732298196497828188160, 0, 0, 39768823762042841331402833920, 47351206502665795515194605568, 0, 0, 42089961335702929346839707648, 44565841414273689896670461952, 0, 0, 39614081257132168797040410624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[2, 19, 36, 37], [1, 2, 4, 6, 8, 9, 10, 16, 18, 19, 21, 23, 63, 65, 66, 68, 70, 72, 73, 80, 81, 88, 89, 104, 105, 106, 107, 109, 110, 111, 125, 127, 128, 130, 131, 132, 134, 135], #[0, 2, 4, 0, 1914089226638711022865401118658461171796, 0, 1531271381310968818299699592556252758084, 0, 256, 9444732965739290427904, 8389632, 0, 0, 0, 0, 0, 65536, 0, 43556145562029171560745406706651945500672, 8912896, 0, 10485760, 0, 8388608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 9481626453886709530624, 1531270651144223086839564330455206461440, 0, 1914088313930278858540232041032153300992, 0, 1531270651144223086839564330455206461440, 0, 14167099448608935641088, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 73500995209993512901971570754069633236994, 49000663473329008601314380502713088868354, 0, 0, 0, 0, 0, 0, 65334218343043757341118110059977918185472, 43556145562029171560745406706651945500672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20282409603651670423947251286016, 49000663473328387213443098583317289631744, 1531271381310968817045320995544003248128, 1914089226638711021306651244430004060160, 0, 1531271381310968817045320995544003248128, 65334218343042828886088646024771743514624, 43556145562028552590725764016514495676416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1914088313930278856981482166803696189440, 0, 1531270651144223085585185733442956951552, 1914088313930278856981482166803696189440, 0, 1531270651144223085585185733442956951552, 73500995209992580820164647874975934447616, 49000663473328387213443098583317289631744, 0, 65334218343042828886088646024771743514624, 43556145562028552590725764016514495676416, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[8, 10, 16, 25, 29, 31, 33], [1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15, 16, 18, 25, 26, 29, 31, 32, 33, 34, 35, 38, 41, 42, 44, 46, 48, 50, 51, 52, 54, 59, 62, 80, 81, 82, 84, 85, 86, 88, 89, 92, 93, 96, 98, 100, 102, 104, 105, 107, 108, 113, 114, 116, 117, 119, 120, 122, 123], #[0, 2, 20203489717221407882779524395022, 8, 16, 324518553658426726783156020576288, 0, 18014398509482112, 12122093830332844732296019876248, 0, 0, 10775194515851417539819161553032, 4096, 2545243557513849895455603826688, 19015049145620148599423175290880, 4611686018427420672, 4056481905666607947088415502338, 0, 2704321270450554259663034261506, 0, 0, 0, 0, 0, 0, 3817865336270774843183405740032, 2545243557513849895455603826688, 0, 0, 536870912, 0, 186922686907253794627097904359145472, 20203181441137406152339974258688, 10775030101939949950251401478144, 249230249209671726169463875342172160, 166153499473114484112975916894781440, 0, 0, 12121908864682443694032289792000, 0, 0, 10775030101939949950251401478144, 19014759003423441088421245747200, 0, 19014759003423441088421245747200, 0, 70368744177664, 0, 11963051962064242856139048617127182336, 0, 1125899906842624, 2251799813685248, 10633823966279326983234960081870127104, 0, 18014398509481984, 0, 0, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4040697943444281576555475382274, 2704321270450554259663034261506, 20203489717221407882779524395010, 0, 3803009829124029719884635058176, 2545243557513849895455603826688, 19015049145620148599423175290880, 0, 4056481905657384504682816483330, 2704321270450554259663034261506, 0, 0, 3817865336270774843183405740032, 2545243557513849895455603826688, 0, 0, 20203181441137406152339974258688, 0, 20203181441137406152339974258688, 0, 19014759003423441088421245747200, 0, 19014759003423441088421245747200, 0, 547625059298595101446575784722482, 365083372865730067631050523148322, 0, 486777830487640090174734030864432, 324518553658426726783156020576288, 0, 0, 0, 0, 280384030360880691940646855464976384, 186922686907253794627097904359145472, 0, 249230249209671726169463875342172160, 166153499473114484112975916894781440, 0, 17944577943096364284208432188202418176, 11963051962064242856139048617127182336, 0, 15950735949418990474852440122805190656, 10633823966279326983234960081870127104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[13, 20, 24, 25, 33, 38], [1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 15, 16, 18, 19, 25, 26, 46, 48, 50, 51, 52, 55, 58, 63, 66, 67, 72, 74, 76, 79, 80, 81, 82, 84, 85, 88, 89, 90, 92, 93, 104, 105, 106, 107, 108, 110, 112, 119, 120, 122, 123, 131, 133, 134, 136], #[0, 2, 4, 8, 17945125568155662879309949132731318322, 11963417045437108586206679667650330658, 0, 0, 256, 0, 18889465931478580855808, 288230376151713792, 4096, 2545243406396969522122350141440, 0, 604462909807314587385856, 79538856449905297291980374016, 0, 2704321119296780116707384754176, 794899988165301079118659586876081363746816, 0, 0, 0, 0, 0, 3817865109595454283183525199872, 2545243406396969522122350133248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 11963051962064242856139048617127182336, 0, 289356276058554368, 17944577943096364284208502556946595840, 11963051962064242856139048617127182336, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 9223372036854775808, 0, 0, 18963252907773419061248, 604610483759904263766016, 0, 0, 0, 0, 23611832414348226068480, 0, 18889465931478580854784, 0, 680020773533228910772224, 0, 0, 604462909807314587353088, 79538856449905297291980374016, 2704321119296780116707384754176, 794899988165301079118659586876081363746816, 0, 3817865109595454283183525199872, 2545243406396969522122350133248, 0, 0, 79538856449905297291980374016, 2704321119296780116707384754176, 794899988165301079118659586876081363746816, 0, 3817865109595454283183525199872, 2545243406396969522122350133248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182541686432865033815525261574160, 11963417045437108586206398192673620000, 794899988895149669424320100949012340801600, 17945125568155662879309597289010430000, 11963417045437108586206398192673620000, 0, 993624985206228654616074957108639118131200, 0, 794899988164982923692859965686911294504960, 0, 0, 0, 0, 0, 0, 17944577943096364284208150713225707520, 11963051962064242856138767142150471680, 0, 17944577943096364284208150713225707520, 11963051962064242856138767142150471680, 0, 0, 0, 0, 0, 0, 0, 993624985206228654616074957108639118131200, 0, 794899988164982923692859965686911294504960, 993624985206228654616074957108639118131200, 0, 794899988164982923692859965686911294504960, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[1, 20, 35, 38], [1, 2, 4, 5, 8, 9, 10, 16, 18, 19, 21, 22, 63, 65, 66, 68, 69, 72, 74, 80, 82, 88, 90, 104, 105, 106, 107, 108, 110, 112, 125, 126, 128, 129, 131, 133, 134, 136], #[0, 2, 4, 0, 1148453535983226613715551322380334792754, 765635690655484409149849796278126379042, 0, 0, 256, 4194816, 18889465931478580855808, 0, 0, 0, 0, 0, 65536, 0, 4456448, 87112291124058343121490813413303891001344, 0, 6291456, 4194304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 765635325572111543419782165227603230720, 18963252907773419061248, 0, 1148452988358167315120449875804550070272, 765635325572111543419782165227603230720, 0, 0, 23611832414348226068480, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 122501658683322521503285951256782722105348, 0, 98001326946658017202628761005426177736708, 0, 0, 0, 0, 0, 108890363905072928901863516766629863686144, 0, 87112291124058343121490813413303891001344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20282409603651670423947251286016, 765635690655484408522660497772001624064, 98001326946656774426886197166634579263488, 1148453535983226612783990746658002436096, 765635690655484408522660497772001624064, 0, 108890363905071381476814410041286239191040, 0, 87112291124057105181451528033028991352832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1148452988358167314188889300082217713664, 765635325572111542792592866721478475776, 0, 1148452988358167314188889300082217713664, 765635325572111542792592866721478475776, 0, 122501658683320968033607746458293224079360, 0, 98001326946656774426886197166634579263488, 108890363905071381476814410041286239191040, 0, 87112291124057105181451528033028991352832, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[16, 22, 23, 33, 34, 35], [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 46, 48, 49, 50, 51, 52, 53, 59, 62, 63, 65, 66, 68, 69, 76, 77, 78, 104, 105, 106, 107, 108, 109, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129], #[0, 2, 4, 8648951978132566030, 182541686432865033815525261574160, 365083372865730067631050523148320, 23926834090874217172412796385347240000, 0, 0, 0, 0, 0, 4096, 151115727451828646846464, 302231454903657293692928, 8646911284551413760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 11963051962064242856139048617127182336, 23926103924128485712278097234254364672, 8648951978132504576, 5981525981032121428069383571075235840, 11963051962064242856138767142150471680, 23926103924128485712277534284300943360, 0, 0, 0, 0, 0, 8646911284551352320, 0, 0, 8646911284551352320, 9223372036854775808, 0, 36893488147419103232, 302305241879952131883008, 0, 1148452988358167315074333015620276191232, 765635325572111543382888677080184127488, 0, 0, 0, 0, 0, 0, 75557863725914323419136, 151115727451828646838272, 302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182541686432865033815525261574160, 365083372865730067631050523148320, 23926834090874217172412796385347240000, 182541686432865033815525261574160, 365083372865730067631050523148320, 23926834090874217172412796385347240000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5981525981032121428069383571075235840, 11963051962064242856138767142150471680, 23926103924128485712277534284300943360, 5981525981032121428069383571075235840, 11963051962064242856138767142150471680, 23926103924128485712277534284300943360, 1148452988358167315074333015620276191232, 765635325572111543382888677080184127488, 0, 1148452988358167315074333015620276191232, 765635325572111543382888677080184127488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 140 41 := ⟨[3, 11, 16, 25], [1, 3, 8, 9, 11, 12, 13, 15, 16, 18, 20, 21, 24, 25, 26, 46, 48, 50, 55, 56, 59, 62, 80, 81, 84, 85, 88, 89, 92, 93], #[0, 2, 0, 8, 0, 0, 0, 0, 256, 72057594037928448, 0, 16779264, 4096, 9942205940510710332850708480, 0, 4611686018427420672, 65536, 0, 10522490333925732336709926912, 0, 17825792, 18874368, 0, 0, 16777216, 14855280471424563298890153984, 9903520314283042199260102656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70368744177664, 0, 72339069014638592, 0, 4612811918334230528, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 5188146770730811392, 0, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15845390717688944592974852098, 10563593811792629728649945090, 0, 0, 14913308910766065499276062720, 9942205940510710332850708480, 0, 0, 15783735500888598505064824832, 10522490333925732336709926912, 0, 0, 14855280471424563298890153984, 9903520314283042199260102656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 140) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 140).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow048To072 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 48).take 24

theorem originalWitnessesChecked048To072 :
    (originalWitnessWindow048To072).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked048To072

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow072To096 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 72).take 24

theorem originalWitnessesChecked072To096 :
    (originalWitnessWindow072To096).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked072To096

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow096To120 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 96).take 24

theorem originalWitnessesChecked096To120 :
    (originalWitnessWindow096To120).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked096To120

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow120To144 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 120).take 24

theorem originalWitnessesChecked120To144 :
    (originalWitnessWindow120To144).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked120To144

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow144To168 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 144).take 24

theorem originalWitnessesChecked144To168 :
    (originalWitnessWindow144To168).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked144To168

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow168To192 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 168).take 24

theorem originalWitnessesChecked168To192 :
    (originalWitnessWindow168To192).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked168To192

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow192To216 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 192).take 24

theorem originalWitnessesChecked192To216 :
    (originalWitnessWindow192To216).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked192To216

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow216To240 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 216).take 24

theorem originalWitnessesChecked216To240 :
    (originalWitnessWindow216To240).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked216To240

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow240To264 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 240).take 24

theorem originalWitnessesChecked240To264 :
    (originalWitnessWindow240To264).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked240To264

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow264To288 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 264).take 24

theorem originalWitnessesChecked264To288 :
    (originalWitnessWindow264To288).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked264To288

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow288To312 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 288).take 24

theorem originalWitnessesChecked288To312 :
    (originalWitnessWindow288To312).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked288To312

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow312To336 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 312).take 24

theorem originalWitnessesChecked312To336 :
    (originalWitnessWindow312To336).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked312To336

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow336To360 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 336).take 24

theorem originalWitnessesChecked336To360 :
    (originalWitnessWindow336To360).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked336To360

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow360To384 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 360).take 24

theorem originalWitnessesChecked360To384 :
    (originalWitnessWindow360To384).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked360To384

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow384To408 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 384).take 24

theorem originalWitnessesChecked384To408 :
    (originalWitnessWindow384To408).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked384To408

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow408To432 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 408).take 24

theorem originalWitnessesChecked408To432 :
    (originalWitnessWindow408To432).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked408To432

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow432To456 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 432).take 24

theorem originalWitnessesChecked432To456 :
    (originalWitnessWindow432To456).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked432To456

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow456To470 :
    List (BaseCocycleCoordinateWitness 13 140 41) :=
  (certificate.witnesses.toList.drop 456).take 14

theorem originalWitnessesChecked456To470 :
    (originalWitnessWindow456To470).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked456To470

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204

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
      originalWitnessWindow048To072 ++
      originalWitnessWindow072To096 ++
      originalWitnessWindow096To120 ++
      originalWitnessWindow120To144 ++
      originalWitnessWindow144To168 ++
      originalWitnessWindow168To192 ++
      originalWitnessWindow192To216 ++
      originalWitnessWindow216To240 ++
      originalWitnessWindow240To264 ++
      originalWitnessWindow264To288 ++
      originalWitnessWindow288To312 ++
      originalWitnessWindow312To336 ++
      originalWitnessWindow336To360 ++
      originalWitnessWindow360To384 ++
      originalWitnessWindow384To408 ++
      originalWitnessWindow408To432 ++
      originalWitnessWindow432To456 ++
      originalWitnessWindow456To470 := by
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
      originalWitnessesChecked048To072,
      originalWitnessesChecked072To096,
      originalWitnessesChecked096To120,
      originalWitnessesChecked120To144,
      originalWitnessesChecked144To168,
      originalWitnessesChecked168To192,
      originalWitnessesChecked192To216,
      originalWitnessesChecked216To240,
      originalWitnessesChecked240To264,
      originalWitnessesChecked264To288,
      originalWitnessesChecked288To312,
      originalWitnessesChecked312To336,
      originalWitnessesChecked336To360,
      originalWitnessesChecked360To384,
      originalWitnessesChecked384To408,
      originalWitnessesChecked408To432,
      originalWitnessesChecked432To456,
      originalWitnessesChecked456To470, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 41
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial204
