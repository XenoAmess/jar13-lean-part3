module

public import R865MarkedCore149Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial149MaskPermissionsTreeWindow012
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore149Part007
public import R865MarkedCore149Part008
public import R865MarkedCore149Part009

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness077
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 14, 20, 29, 30], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 46, 47, 48, 49, 50, 55, 57, 59, 63, 71, 74, 99, 101, 102, 103, 104, 105, 113, 115, 116, 117, 118, 119], #[0, 0, 4, 8, 16, 332327281355832619896938662274793504, 64, 0, 0, 0, 0, 2048, 0, 8192, 18889754166252846202880, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 747690747629015178509658108802891776, 166153499473114484113257357511753728, 332306998946228968226514715023507456, 664613997892457936453029430047014912, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 21260773419359473813512, 0, 0, 0, 18898977679029337341960, 0, 0, 0, 0, 0, 0, 0, 21250973437034451978240, 0, 0, 18889754166252846202880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 176548868220286079320239868240461840, 0, 373868191525311697384055995059142688, 747736383050623394768111990118285376, 166163640677916309948469331137396752, 332327281355832619896938662274793504, 664654562711665239793877324549587008, 0, 0, 0, 0, 0, 0, 0, 176538093190184139370327146263216128, 0, 373845373814507589254829054401445888, 747690747629015178509658108802891776, 166153499473114484113257357511753728, 332306998946228968226514715023507456, 664613997892457936453029430047014912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[77]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness077
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 77).take 1

theorem originalWitnessesChecked077To078 :
    (originalWitnessWindow077To078).all originalWitnessChecker = true :=
  OriginalBitwiseWitness077.archivedCoordinatePassed

#print axioms originalWitnessesChecked077To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness078
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[8, 15, 34, 35], [1, 3, 11, 12, 14, 27, 29, 31, 39, 40, 43, 45, 47, 55, 58, 75, 76, 77, 81, 83, 87, 88, 99, 100, 102, 106, 109, 113, 114, 127, 128, 129, 130, 132, 133, 134], #[0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2048, 1099511631872, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1100048498688, 0, 5444523712069068309754088069311445860352, 0, 0, 0, 0, 0, 0, 0, 1649267441664, 1099511627776, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 0, 288371113640067072, 0, 0, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 6125088491546368204938642804494791869440, 0, 0, 0, 6805654558956696972585928390791783251968, 0, 5444523712069068309754088069292118507520, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 0, 6125088491546368204938642804494791869440, 0, 0, 0, 6805654558956696972585928390791783251968, 0, 0, 5444523712069068309754088069292118507520, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 6125088491546368204938642804494791869440, 6805654558956696972585928390791783251968, 0, 5444523712069068309754088069292118507520, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[78]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness078
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 78).take 1

theorem originalWitnessesChecked078To079 :
    (originalWitnessWindow078To079).all originalWitnessChecker = true :=
  OriginalBitwiseWitness078.archivedCoordinatePassed

#print axioms originalWitnessesChecked078To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness079
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[8, 15, 23, 34], [1, 3, 7, 8, 11, 12, 14, 27, 29, 31, 39, 40, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 99, 102, 106, 109, 127, 129, 130, 132], #[0, 2, 0, 8, 0, 0, 0, 33177561930478306364650894767471487615362, 22118374620318870909767263184178387091714, 0, 0, 2048, 1099511631872, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1100048498688, 0, 5444523712069068309754088069311445860352, 0, 0, 0, 0, 0, 0, 0, 1649267441664, 1099511627776, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 0, 288371113640067072, 0, 0, 0, 32667138378195421749082328454235414331392, 21778092252130281166054885642021004902400, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 6125088491546368204938642804494791869440, 33177561930478306364650894723491022504320, 22118374620318870909767263148994015002880, 0, 6805654558956696972585928390791783251968, 0, 5444523712069068309754088069292118507520, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 0, 0, 0, 7656360532669496541452507109070529889496, 0, 0, 6125088491546368204938642804514119222344, 0, 0, 0, 6805654558956696972585928390815539789824, 0, 0, 5444523712069068309754088069311445860352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7656360532669496541452507109046773351552, 0, 6125088491546368204938642804494791869440, 6805654558956696972585928390791783251968, 0, 5444523712069068309754088069292118507520, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[79]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness079
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 79).take 1

theorem originalWitnessesChecked079To080 :
    (originalWitnessWindow079To080).all originalWitnessChecker = true :=
  OriginalBitwiseWitness079.archivedCoordinatePassed

#print axioms originalWitnessesChecked079To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness080
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[7, 26, 31, 34], [2, 3, 4, 5, 7, 9, 10, 27, 30, 31, 35, 37, 59, 62, 63, 64, 65, 67, 70, 75, 77, 78, 80, 81, 83, 93, 95, 96, 98, 99, 101, 102, 103, 104, 106, 109, 120, 122, 124, 125, 127, 129, 130, 132], #[0, 0, 4, 264452523040700131966986, 70449117369341447372509292849352671284, 47852230665967775574171455276596592676, 0, 128, 0, 137438953984, 554599254695774214652627518720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 9527912277379536582830409101304200691712, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 47852207848256971466042228335938895872, 623921781287100399491991207936, 70449083776600541324430153186717728768, 47852207848256971466042228335938895872, 0, 554597139223163841641248194560, 0, 0, 554597139075589889051571781632, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 554599254695774214652627518720, 0, 554599254695774214652627518720, 9527912277379536582830409101304200691712, 0, 9527912277379536582830409101304200691712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 623921781287100399491991207936, 0, 623921781287100399491991207936, 554597139075589889051571781632, 0, 554597139075589889051571781632, 10775030101939949912721977245712, 0, 47852230665967775569559769258169204768, 10718900608505876488435233477882277789760, 70449117369341447367321146078621859888, 47852230665967775569559769258169204768, 0, 9527913656583372706182523324910452867072, 0, 0, 9527912277379519657868934496493070450688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70449083776600541319242006415986917376, 0, 47852207848256971461430542317511507968, 0, 70449083776600541319242006415986917376, 47852207848256971461430542317511507968, 0, 10718900608505876488435233477882277789760, 0, 10718900608505876488435233477882277789760, 9527912277379519657868934496493070450688, 0, 9527912277379519657868934496493070450688, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[80]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness080
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 80).take 1

theorem originalWitnessesChecked080To081 :
    (originalWitnessWindow080To081).all originalWitnessChecker = true :=
  OriginalBitwiseWitness080.archivedCoordinatePassed

#print axioms originalWitnessesChecked080To081

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness081
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[14, 17, 18, 23], [1, 2, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 52, 55, 57, 59, 61, 62, 67, 69, 71, 72, 75, 76, 78, 79, 87, 88, 90, 91], #[0, 2, 4, 0, 0, 0, 0, 128, 2476484541485071464012972288, 590295810358705652224, 0, 2048, 4722366482869645217792, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 2785365088396644402522488832, 144185556820033536, 0, 0, 0, 0, 3713820117862896224138428416, 2475880078575264149425618944, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 4724672325878858907648, 594907496377133039616, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 4179067663755257651056869762, 2786045109170177631433261314, 0, 3714726812227607196019458432, 2476484541485071464012972288, 0, 0, 0, 0, 0, 0, 0, 4178047632594957807690711040, 2785365088396644402522488832, 0, 3713820117862896224138428416, 2475880078575264149425618944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[81]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness081
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 81).take 1

theorem originalWitnessesChecked081To082 :
    (originalWitnessWindow081To082).all originalWitnessChecker = true :=
  OriginalBitwiseWitness081.archivedCoordinatePassed

#print axioms originalWitnessesChecked081To082

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness082
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[15, 18, 26, 35], [1, 3, 7, 10, 11, 12, 14, 43, 45, 47, 55, 58, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 99, 100, 113, 114, 127, 128, 133, 134], #[0, 2, 0, 8, 0, 0, 0, 436530436924584548730247451084711729824984, 0, 0, 349225412922571327157107018341893558764616, 2048, 4722366482869645217792, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 0, 288371113640067072, 0, 0, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 4724672325878858907648, 0, 348544848143094027261922463606690885402624, 0, 0, 0, 435679730950871749161380872366456739725312, 0, 0, 348544848143094027261922463606690885402624, 7083549724304467820544, 4722366482869645213696, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 436530436924584548730145417531554023867520, 0, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 33177561930478306364650894767471487615362, 22118374620318870909767263184178387091714, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32667138378195421749082328454235414331392, 21778092252130281166054885642021004902400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33177561930478306364650894723491022504320, 22118374620318870909767263148994015002880, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[82]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness082
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 82).take 1

theorem originalWitnessesChecked082To083 :
    (originalWitnessWindow082To083).all originalWitnessChecker = true :=
  OriginalBitwiseWitness082.archivedCoordinatePassed

#print axioms originalWitnessesChecked082To083

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness083
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[15, 18, 23, 26], [1, 3, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 52, 55, 58, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 79, 80, 87, 88, 90, 91, 93, 95, 96, 98], #[0, 2, 0, 8, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 0, 349225412922571327157024007993561865782272, 2048, 4722366482869645217792, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 0, 288371113640067072, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 4724672325878858907648, 0, 348544848143094027261922463606690885402624, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 0, 348544848143094027261839453258359192420352, 7083549724304467820544, 4722366482869645213696, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[83]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness083
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 83).take 1

theorem originalWitnessesChecked083To084 :
    (originalWitnessWindow083To084).all originalWitnessChecker = true :=
  OriginalBitwiseWitness083.archivedCoordinatePassed

#print axioms originalWitnessesChecked083To084

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness084
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[13, 18, 20, 26, 35, 36], [1, 3, 7, 10, 11, 12, 14, 43, 45, 47, 55, 56, 59, 61, 63, 67, 70, 71, 72, 74, 75, 76, 77, 78, 80, 87, 88, 89, 93, 95, 96, 98, 99, 100, 102, 113, 114, 116, 127, 128, 129, 133, 134, 135], #[0, 2, 0, 8, 0, 0, 0, 436530436924584548730247451084711729824984, 0, 0, 349225412922571327157107018341893558764616, 2048, 4096, 0, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 35184372088832, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 4724672325878858907648, 0, 9223372036854775808, 0, 0, 0, 435679730950871749161380872366456739725312, 0, 0, 348544848143094027261922463606690885402624, 2361183241434822606848, 4722366482869645213696, 0, 18889465931478580854784, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 680564779477299895184554735202673361920, 436530436924584548730145417531554023867520, 0, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 10889046126065140583027442803418316406784, 21778092252130281166054885606836632813568, 43556890656633323068667260368373294301184, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 11059187310159435454883631583293100523648, 22118374620318870909767263184178387091712, 0, 44237455436110622963851816370213362861056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889046126065140583027442812214409428992, 21778092252130281166054885642021004902400, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11059187310159435454883631574497007501440, 22118374620318870909767263148994015002880, 44237455436110622963851815103575967663104, 0, 0, 0, 10889046126065140583027442803418316406784, 21778092252130281166054885606836632813568, 43556890656633323068667260368373294301184, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[84]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness084
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 84).take 1

theorem originalWitnessesChecked084To085 :
    (originalWitnessWindow084To085).all originalWitnessChecker = true :=
  OriginalBitwiseWitness084.archivedCoordinatePassed

#print axioms originalWitnessesChecked084To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness085
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 13, 17, 24, 31, 37], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 47, 51, 54, 55, 56, 59, 61, 62, 64, 65, 67, 69, 75, 76, 77, 78, 80, 87, 89, 90, 92, 93, 94, 99, 100, 101, 103, 104, 120, 121, 122, 124, 125, 127, 128, 136, 137], #[0, 2, 4, 8, 16, 42535316147526911621485738023641415712, 4194368, 128, 0, 590295810358705652224, 4952969082979150127280686080, 2048, 72057594037932032, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 5570730176802366373043896320, 0, 0, 0, 6189700196447167572818788352, 0, 0, 4951760157159535498105978880, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 174227230319690326490948155126959925362688, 4611686018427387904, 0, 63802943797675961954722971114585194496, 42535295865117307969815314076390129664, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455386240, 174564854230619695802684189810490829963520, 5572090218349292093377086464, 6191211353721685859287172224, 0, 4952969082979150127280686080, 0, 0, 0, 0, 0, 0, 6963412721000530244630740992, 0, 5570730176802225635555540992, 6189700196447167572818788352, 0, 4951760157159535498105978880, 261336857795548134988800062504745226469376, 174224571863698756659200041669830150979584, 0, 0, 0, 0, 1329228629610215987594968560935370752, 174567512687878915554639759135888396779520, 47852230665967775574171455276596592640, 0, 63802974221290367432228607035462123520, 42535316147526911621485738023641415680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329227995784915873480267812583768064, 174227230319690326490948155126959925362688, 47852207848256971466042228335938895872, 0, 63802943797675961954722971114585194496, 42535295865117307969815314076390129664, 0, 261847281345929542683995124415892878786560, 174564854230619695122663416277261919191040, 0, 0, 0, 0, 0, 0, 0, 261336857795548134988800062504745226469376, 174224571863698756659200041669830150979584, 0]⟩

theorem originalAddress : certificate.witnesses[85]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness085
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 85).take 1

theorem originalWitnessesChecked085To086 :
    (originalWitnessWindow085To086).all originalWitnessChecker = true :=
  OriginalBitwiseWitness085.archivedCoordinatePassed

#print axioms originalWitnessesChecked085To086

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness086
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 13, 17, 23, 31, 36, 37], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 47, 51, 52, 55, 56, 59, 61, 62, 64, 65, 67, 69, 75, 76, 77, 78, 79, 87, 88, 89, 90, 91, 93, 94, 99, 100, 101, 102, 103, 104, 113, 116, 120, 121, 122, 124, 125, 127, 128, 129, 133, 135, 136, 137], #[0, 2, 4, 8, 16, 42535316147526911621485738023641415712, 4194368, 128, 2476484541485071464012972288, 590295810358705652224, 0, 2048, 72057594037932032, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 35184372088832, 0, 43556226042630478850573649070082536505344, 0, 0, 0, 3713820117862896224138428416, 2475880078575264149425618944, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 174227230319531870165624478546593484636160, 4611686018427387904, 0, 63802943797675961954722971114585194496, 42535295865117307969815314076390129664, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 37778931862957161709568, 75557863725914323419136, 44236707699722619371374069108095963889664, 3714726812220851796578402304, 2476484541480567864385601536, 0, 0, 0, 0, 0, 0, 0, 154742504910672534362390528, 2785365088392105618523029504, 43556142965880742293331592441403780628480, 3713820117856140824697372672, 2475880078570760549798248448, 0, 261336857795310450500814547634195565379584, 174224571863540300333876365089463710253056, 0, 0, 0, 0, 633825300114114700748351602688, 174567512687700652188685210628114356371456, 47852230665967775532666281110750101504, 44236790781542339208393673060057947832320, 63802974221290367376888374814333468672, 42535316147526911584592249876222312448, 0, 0, 0, 0, 0, 0, 0, 0, 54445272168693607781037250738016839794688, 0, 0, 43556226042629859880554006239207598587904, 0, 0, 0, 1329227995784915872903807060280344576, 174227230319512063124993606619185884954624, 47852207848256971424537054170092404736, 0, 63802943797675961899382738893456539648, 42535295865117307932921825928971026432, 0, 170141183460469231731687303715884105728, 174564854230441431756711173612497092476928, 44236707699722000250238698966129867489280, 0, 0, 0, 54445178707350154154139937189082913832960, 0, 43556142965880123323311949751266331066368, 261336857795280739939871698507597986398208, 174224571863520493293247799005065324265472, 0]⟩

theorem originalAddress : certificate.witnesses[86]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness086
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 86).take 1

theorem originalWitnessesChecked086To087 :
    (originalWitnessWindow086To087).all originalWitnessChecker = true :=
  OriginalBitwiseWitness086.archivedCoordinatePassed

#print axioms originalWitnessesChecked086To087

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness087
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 14, 15, 30, 31], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 46, 47, 48, 50, 55, 57, 58, 59, 62, 64, 65, 99, 101, 102, 103, 104, 105, 113, 116, 117, 119, 120, 122, 124, 125], #[0, 0, 4, 8, 16, 42870219294902408003526517995421564960, 64, 0, 0, 0, 0, 2048, 0, 8192, 288230376151728128, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 140737488355328, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 0, 0, 0, 0, 36028797018963968, 0, 144115188075855872, 288230376151711744, 71003800707182113255264325881386270772, 0, 0, 48228996706765209003967332744849260580, 0, 64305328942353612005289776993132347440, 42870219294902408003526517995421564960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 176548868220286079320239868240461840, 0, 48228996706765208999355646725347868704, 747736383050623394768111990118285376, 166163640677916309948469331137396752, 42870219294902408003526517995421564960, 664654562711665239793877324549587008, 0, 0, 0, 0, 0, 0, 0, 924228840819199317879985255066107904, 0, 0, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 71003800707182113250076179109447204912, 0, 48228996706765208999355646725347868704, 0, 64305328942353612005289776993132347440, 42870219294902408003526517995421564960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[87]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness087
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 87).take 1

theorem originalWitnessesChecked087To088 :
    (originalWitnessWindow087To088).all originalWitnessChecker = true :=
  OriginalBitwiseWitness087.archivedCoordinatePassed

#print axioms originalWitnessesChecked087To088

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 8, 17, 21, 31, 34, 37], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 29, 31, 35, 36, 39, 40, 59, 61, 62, 64, 65, 67, 69, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 93, 94, 99, 100, 101, 102, 103, 104, 106, 109, 120, 121, 122, 124, 125, 127, 128, 129, 130, 132, 136, 137], #[0, 2, 4, 8, 16, 42535316147526911621485738023641415712, 4194368, 128, 39290089137475516897427712, 590295810358705652224, 0, 2048, 1099511631872, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 536870912, 0, 5444518519772132403674004202255877668864, 0, 0, 0, 58028439341502303465111552, 38685626227668202310074368, 0, 0, 1649267441664, 1099511627776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 174227230319531870165624478546593484636160, 4611686018427387904, 0, 63802943797675961954722971114585194496, 42535295865117307969815314076390129664, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 37778931862957161709568, 75557863725914323419136, 6125082604576902164863027302633872293888, 58935133706213172266926080, 39290089137475448177950720, 0, 2417851639229258349412352, 43521329506126650289422336, 5444517870735025086820550635941689032704, 58028439341502200385896448, 38685626227668133590597632, 0, 0, 0, 0, 0, 0, 0, 261336857795310450500814547634195565379584, 174224571863540300333876365089463710253056, 0, 0, 0, 0, 633825300114114700748351602688, 174567512687700652188685210628114356371456, 47852230665967775532666281110750101504, 6125083258684602060107114106070681780224, 63802974221290367376888374814333468672, 42535316147526911584592249876222312448, 0, 6805648068585515000727627410736410525696, 0, 0, 5444518519772122732267447285220332535808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329227995784915872903807060280344576, 174227230319512063124993606619185884954624, 47852207848256971424537054170092404736, 0, 63802943797675961899382738893456539648, 42535295865117307932921825928971026432, 0, 170141183460469231731687303715884105728, 174564854230441431756711173612497092476928, 6125082604576892342340742933771827806208, 6805647338418769269267492148635364229120, 0, 5444517870735015415413993718908291383296, 0, 0, 0, 261336857795280739939871698507597986398208, 174224571863520493293247799005065324265472, 0]⟩

theorem originalAddress : certificate.witnesses[88]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness088
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 88).take 1

theorem originalWitnessesChecked088To089 :
    (originalWitnessWindow088To089).all originalWitnessChecker = true :=
  OriginalBitwiseWitness088.archivedCoordinatePassed

#print axioms originalWitnessesChecked088To089

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 9, 10, 17, 21, 26, 31], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 27, 29, 30, 31, 35, 36, 39, 41, 42, 59, 62, 63, 64, 65, 67, 69, 70, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 93, 95, 96, 98, 99, 101, 103, 104, 120, 122, 124, 125], #[0, 154704725978810096489072526, 4, 8, 16, 42535316147526911621485738023641415712, 4194368, 128, 137515311981164584018904960, 590295810358705652224, 316913860163468585720761811968, 2048, 0, 8192, 4398046527488, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 152324653271443795301367808, 2200096997376, 4400193994752, 0, 0, 0, 135399691796838982963167232, 135399691796838982963167232, 0, 0, 549755813888, 0, 2199023255552, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 356526732504004511925213855744, 63802943797675961954722971114585194496, 42535295865117307969815314076390129664, 0, 147573952589676412928, 0, 590295810358705651712, 316912651237648971091587104768, 0, 0, 0, 0, 1700051933833072276931720, 154704725978810094744242056, 356528092545551578383035401224, 1511157274518286468383872, 137515311981164584018904960, 316913860163468585720761811968, 152324653271443793556537344, 152324653271443793556537344, 0, 135399691796838982963167232, 135399691796838982963167232, 0, 0, 0, 0, 0, 0, 0, 445658415480125844307627212800, 0, 356526732504004511925213855744, 396140813899487261274807468032, 0, 316912651237648971091587104768, 70449117369341447372509292849352671284, 0, 47852230665967775574171455276596592676, 0, 63802974221290367432228607035462123568, 42535316147526911621485738023641415712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70449083776600541324430153186717728768, 0, 47852207848256971466042228335938895872, 0, 63802943797675961954722971114585194496, 42535295865117307969815314076390129664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[89]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness089
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 89).take 1

theorem originalWitnessesChecked089To090 :
    (originalWitnessWindow089To090).all originalWitnessChecker = true :=
  OriginalBitwiseWitness089.archivedCoordinatePassed

#print axioms originalWitnessesChecked089To090

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness090
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[4, 12, 15, 17, 20, 26], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 23, 25, 43, 46, 47, 51, 53, 55, 58, 59, 62, 63, 67, 69, 70, 71, 74, 75, 77, 78, 80, 93, 95, 96, 98], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 512, 316913860163468585720761811968, 2048, 0, 9444877083126423101440, 16384, 11811284579844805142532, 0, 0, 9449488839514668670980, 0, 0, 0, 0, 11806096353908028876800, 0, 9444877083126423101440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 288371113640067072, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 316912651237648971091587104768, 21250649172913403461632, 0, 0, 18889465931478580854784, 445660115532636138132207568008, 0, 356528092545551578383035401224, 396142325056761779561275851904, 0, 316913860163468585720761811968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658415480702305059930636288, 0, 356526732504004511925213855744, 396140813899487261274807468032, 0, 316912651237648971091587104768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[90]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness090
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 90).take 1

theorem originalWitnessesChecked090To091 :
    (originalWitnessWindow090To091).all originalWitnessChecker = true :=
  OriginalBitwiseWitness090.archivedCoordinatePassed

#print axioms originalWitnessesChecked090To091

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness091
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 12, 18, 26, 29, 35], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 46, 48, 49, 51, 53, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 99, 100, 101, 103, 104, 113, 114, 115, 117, 118, 127, 128, 133, 134], #[0, 2, 4, 8, 16, 332327281355832619896938662274793504, 4194368, 128, 0, 9007199254741504, 316913860163468585720761811968, 2048, 4722366482869645217792, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 70368744177664, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 4724672325878858907648, 0, 356526732504004511925213855744, 0, 0, 0, 396140813899487261274807468032, 0, 0, 316912651237648971091587104768, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 22118353849863786170228519625511994917120, 356528092536328206346180625408, 396142325056761779561275851904, 0, 316913860163468585720761811968, 0, 0, 0, 0, 0, 0, 32667107224414270540116557227276973899776, 21778071482942847026744371484851315933184, 0, 0, 0, 0, 445658415470902472270772436992, 0, 356526732494781139888359079936, 396140813899487261274807468032, 0, 316912651237648971091587104768, 10385227542369769371770537103065088, 22118374620318870229746489650949476319232, 373868191525311697384055995059142656, 0, 498490922033748929845407993412190208, 332327281355832619896938662274793472, 0, 0, 0, 0, 0, 0, 0, 0, 10384593717069655257069788751462400, 21778092252130281166054885642021004902400, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 33177530774795678235311619138424626216960, 22118353849863785490207746092283084144640, 0, 0, 0, 0, 32667107224414270540116557227276973899776, 21778071482942847026744371484851315933184, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[91]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness091
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 91).take 1

theorem originalWitnessesChecked091To092 :
    (originalWitnessWindow091To092).all originalWitnessChecker = true :=
  OriginalBitwiseWitness091.archivedCoordinatePassed

#print axioms originalWitnessesChecked091To092

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow092To116 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 92).take 24

theorem originalWitnessesChecked092To116 :
    (originalWitnessWindow092To116).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked092To116

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow116To140 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 116).take 24

theorem originalWitnessesChecked116To140 :
    (originalWitnessWindow116To140).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked116To140

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow140To164 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 140).take 24

theorem originalWitnessesChecked140To164 :
    (originalWitnessWindow140To164).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked140To164

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow164To188 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 164).take 24

theorem originalWitnessesChecked164To188 :
    (originalWitnessWindow164To188).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked164To188

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow188To212 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 188).take 24

theorem originalWitnessesChecked188To212 :
    (originalWitnessWindow188To212).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked188To212

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow212To236 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 212).take 24

theorem originalWitnessesChecked212To236 :
    (originalWitnessWindow212To236).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked212To236

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow236To260 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 236).take 24

theorem originalWitnessesChecked236To260 :
    (originalWitnessWindow236To260).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked236To260

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow260To284 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 260).take 24

theorem originalWitnessesChecked260To284 :
    (originalWitnessWindow260To284).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked260To284

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow284To308 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 284).take 24

theorem originalWitnessesChecked284To308 :
    (originalWitnessWindow284To308).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked284To308

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow308To332 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 308).take 24

theorem originalWitnessesChecked308To332 :
    (originalWitnessWindow308To332).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked308To332

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow332To356 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 332).take 24

theorem originalWitnessesChecked332To356 :
    (originalWitnessWindow332To356).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked332To356

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow356To380 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 356).take 24

theorem originalWitnessesChecked356To380 :
    (originalWitnessWindow356To380).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked356To380

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow380To404 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 380).take 24

theorem originalWitnessesChecked380To404 :
    (originalWitnessWindow380To404).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked380To404

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow404To424 :
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 404).take 20

theorem originalWitnessesChecked404To424 :
    (originalWitnessWindow404To424).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked404To424

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
      originalWitnessWindow091To092 ++
      originalWitnessWindow092To116 ++
      originalWitnessWindow116To140 ++
      originalWitnessWindow140To164 ++
      originalWitnessWindow164To188 ++
      originalWitnessWindow188To212 ++
      originalWitnessWindow212To236 ++
      originalWitnessWindow236To260 ++
      originalWitnessWindow260To284 ++
      originalWitnessWindow284To308 ++
      originalWitnessWindow308To332 ++
      originalWitnessWindow332To356 ++
      originalWitnessWindow356To380 ++
      originalWitnessWindow380To404 ++
      originalWitnessWindow404To424 := by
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
      originalWitnessesChecked091To092,
      originalWitnessesChecked092To116,
      originalWitnessesChecked116To140,
      originalWitnessesChecked140To164,
      originalWitnessesChecked164To188,
      originalWitnessesChecked188To212,
      originalWitnessesChecked212To236,
      originalWitnessesChecked236To260,
      originalWitnessesChecked260To284,
      originalWitnessesChecked284To308,
      originalWitnessesChecked308To332,
      originalWitnessesChecked332To356,
      originalWitnessesChecked356To380,
      originalWitnessesChecked380To404,
      originalWitnessesChecked404To424, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 39
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149
