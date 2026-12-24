module

public import R865MarkedCore148Part004
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[14, 17, 18, 20, 27, 32, 33, 34], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 27, 29, 31, 43, 46, 47, 48, 50, 55, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 93, 94, 96, 97, 99, 100, 102, 103, 105, 106, 107, 109, 113, 116, 117, 119, 120, 121, 122, 123, 124, 125], #[0, 2, 4, 8, 16, 36893488147419103264, 64, 267396068962406600752123347330, 178264045975322041002951180546, 0, 0, 2048, 4722366482869645217792, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97044110050875083504255682208587579520, 0, 194088220101750167008511382009629638912, 0, 388218305632223471521245671708392686592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 41505174165846491136, 83010348331692982272, 18446744073709551616, 36893488147419103232, 73786976294838206464, 267395048931246300908757188608, 178263365954548507774040408064, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 680020773533228910772480, 388134574774777196512817870728635352064, 267396068959524296990606229888, 178264045973016197993737486592, 0, 97033643693694299128202215882345152640, 194067287387388598256404431764690305280, 388134574774777196512817870728635352064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 10385227542369769371770537103065088, 194088220101744651284459390263483170816, 0, 83081820338958154974234665568698368, 830818203389581549742346655686983680, 0, 664654562711665239793877324549586944, 97044110050872325642229686335648563200, 194088220101744651284459390263483170816, 0, 388218305632212440073141688215026008064, 0, 0, 0, 924228840819199317879985255066107904, 0, 0, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 97033643693691541266176220009540354048, 194067287387383082532352440019080708096, 388134574774766165064713887237416157184, 97033643693691541266176220009540354048, 194067287387383082532352440019080708096, 388134574774766165064713887237416157184, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[13, 22, 27, 36], [1, 3, 7, 8, 11, 12, 14, 43, 45, 47, 55, 56, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 79, 87, 89, 93, 94, 96, 97, 99, 102, 113, 116, 120, 122, 126, 128], #[0, 2, 0, 8, 0, 0, 0, 267396068962406600752123347330, 178264045975322041002951180546, 0, 0, 2048, 72057594037932032, 0, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 340365443676245750882233461746079629312, 0, 0, 0, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 0, 18898689303515435630592, 0, 0, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 340010386766614455386240, 178264045973016197993737486592, 345599278909650217173339127766266676224, 267396068959524296990606229888, 178264045973016197993737486592, 0, 0, 0, 0, 0, 0, 0, 425352958658136492050218789534341005312, 0, 340282366926509193640176833067323752448, 0, 0, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 432092565684944099391017663110691423368, 0, 0, 345682360729989175328313362431835374600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425446420001590118947532488001848344576, 0, 0, 340365443676245750882233461746079629312, 0, 0, 0, 431999098637062771466671657908019659904, 0, 345599278909650217173339127766266676224, 0, 0, 0, 425352958658136492050218789534341005312, 0, 340282366926509193640176833067323752448]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[3, 15, 22, 27, 35, 36], [1, 3, 7, 8, 11, 12, 14, 15, 17, 23, 24, 43, 45, 47, 55, 58, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 79, 87, 88, 89, 93, 94, 96, 97, 99, 100, 102, 113, 114, 116, 120, 121, 122, 126, 127, 128], #[0, 2, 0, 8, 0, 0, 0, 267396068962406600752123347330, 178264045975322041002951180546, 0, 0, 2048, 4722438541563211550720, 0, 16384, 7086540160087470807042, 0, 4724744419757334335490, 0, 0, 0, 0, 0, 7083657812344817326080, 4722438541563211550720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 0, 140737488355328, 0, 0, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 178263365954548507774040408064, 0, 18898689303515435630592, 0, 0, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 340010386766614455386240, 680020773533228910772480, 345599278909650217173339127766266676224, 267396068959524296990606229888, 178264045973016197993737486592, 0, 0, 0, 0, 0, 0, 0, 85070591731627298410041956467017252864, 170141183463254596820083912934034505728, 340282366926509193640176833067323752448, 0, 0, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 86410204954954924062704300678856048768, 172820409909909848125408618949898141952, 0, 345682360729989175328313362431835374592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85080976325344368065299026255768715264, 170161952650688736130598070103723474944, 0, 340365443676245750882233461746079629312, 0, 0, 0, 86399819727412554293332530141752983680, 172799639454825108586665060283505967360, 345599278909650217173339127766266676224, 0, 0, 0, 85070591731627298410041956467017252864, 170141183463254596820083912934034505728, 340282366926509193640176833067323752448]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 17, 19, 26, 28, 31], [2, 3, 4, 5, 6, 7, 9, 10, 15, 19, 20, 22, 43, 46, 47, 48, 49, 51, 54, 59, 62, 63, 64, 65, 67, 69, 70, 75, 77, 78, 80, 87, 89, 90, 92, 93, 95, 96, 98, 99, 101, 103, 104, 113, 115, 117, 118], #[0, 0, 4, 8, 16, 32, 669846859570200141209384132901077056, 128, 0, 590295810358705652224, 1208925819614629174707200, 0, 0, 0, 0, 931505789089809570792830261284864088, 0, 0, 0, 753577717016475158860557149513711688, 837308574462750176511730166126346320, 0, 669846859570200141209384132901077056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589254829054401445888, 5570730176802366373043896320, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 6189700196447167572818788352, 0, 0, 4951760157159535498105978880, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 356526732504004511925213855744, 55340232221128654848, 36893488147419103232, 0, 147573952589676412928, 0, 590295810358705651712, 316912651237648971091587104768, 0, 0, 0, 0, 1700051933833072276931720, 0, 1360041547066457821545480, 1511157274518286468383872, 0, 1208925819614629174707200, 0, 0, 0, 0, 0, 0, 6963412721000670982119096320, 0, 5570730176802366373043896320, 6189700196447167572818788352, 0, 4951760157159535498105978880, 445658415480125844307627212800, 0, 356526732504004511925213855744, 396140813899487261274807468032, 0, 316912651237648971091587104768, 550417059745597776704295863299604532, 0, 373868191525311697384055995059142692, 0, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625156200664662016, 0, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 17, 19, 25, 28, 31, 36], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 19, 20, 22, 43, 45, 46, 47, 48, 49, 51, 52, 59, 62, 63, 64, 65, 67, 69, 70, 75, 76, 77, 78, 79, 80, 87, 88, 89, 90, 91, 93, 95, 96, 98, 99, 101, 102, 103, 104, 113, 115, 116, 117, 118, 120, 122, 126, 128], #[0, 9751157882113768049921230734, 4, 8, 16, 32, 669846859570200141209384132901077056, 128, 8667695895215764522554886016, 590295810358705652224, 316913860163468585720761811968, 0, 0, 0, 0, 931505789089809570792830261284864088, 0, 0, 0, 753577717016475158860557149513711688, 837308574462750176511730166126346320, 0, 669846859570200141209384132901077056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 9748777809406401748733526016, 373845373814507589254829054401445888, 341030057674138208818974721552278355968, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 8665580275031438921499148288, 8665580275031438921499148288, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 356526732504004511925213855744, 55340232221128654848, 36893488147419103232, 0, 147573952589676412928, 0, 590295810358705651712, 316912651237648971091587104768, 0, 0, 0, 0, 1700051933833072276931720, 9751157882113653700711942024, 1360041547066457821545480, 1511157274518286468383872, 8667695895215764522554886016, 316913860163468585720761811968, 0, 0, 0, 0, 0, 0, 6963412721000670982119096320, 9748777809406287399524237312, 341030057674138208818974721552278355968, 8665580275031438921499148288, 8665580275031438921499148288, 0, 445658415480125844307627212800, 0, 356526732504004511925213855744, 396140813899487261274807468032, 0, 316912651237648971091587104768, 176548868220286079320239868240461840, 0, 373868191525311697384055995059142688, 346347015292699480526848403674715127872, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 176538093190184139370327146263216128, 0, 373845373814507589254829054401445888, 341030057674138208818974721552278355968, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 432746835020111694809794167202012725312, 0, 346347015292699480526848403674715127872, 0, 0, 0, 426100649405765507229016678019295608832, 0, 341030057674138208818974721552278355968]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[14, 15, 18, 19, 20, 31], [1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 43, 46, 47, 48, 49, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 69, 71, 72, 99, 101, 103, 104, 113, 115, 117, 118], #[0, 35434465983339138414606, 4, 8, 16, 332327281355832619896938662274793504, 73786976294838206528, 12604314349114354576052, 0, 10076533950263842578980, 0, 2048, 35417748621522339133440, 144115188075864064, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 288371113640067072, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 36028797018963968, 0, 144115188075855872, 288230376151711744, 576460752303423488, 0, 35434465983339138383872, 10076533950263842570240, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 12604314349114354565120, 0, 10076533950263842570240, 0, 35417748621522339102720, 35417748621522339102720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550417059745597776704295863299604532, 0, 373868191525311697384055995059142692, 0, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625156200664662016, 0, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[14, 15, 17, 18, 20, 31], [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 43, 46, 47, 48, 49, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 71, 72, 99, 101, 103, 104, 113, 115, 117, 118], #[0, 35434465983339138414606, 4, 8, 16, 32, 73786976294838206528, 0, 0, 0, 0, 2048, 35417748621522339133440, 144115188075864064, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 288371113640067072, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 36028797018963968, 0, 144115188075855872, 288230376151711744, 576460752303423488, 0, 35434465983339138383872, 41505174165846491136, 83010348331692982272, 18446744073709551616, 36893488147419103232, 73786976294838206464, 0, 0, 0, 0, 35417748621522339102720, 35417748621522339102720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550417059745597776704295863299604532, 0, 373868191525311697384055995059142692, 0, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625156200664662016, 0, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[58]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness058
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 58).take 1

theorem originalWitnessesChecked058To059 :
    (originalWitnessWindow058To059).all originalWitnessChecker = true :=
  OriginalBitwiseWitness058.archivedCoordinatePassed

#print axioms originalWitnessesChecked058To059

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[18, 19, 26, 31], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 54, 59, 62, 63, 64, 66, 67, 69, 75, 77, 78, 80, 87, 89, 90, 92, 99, 101, 103, 104, 113, 115, 117, 118], #[0, 0, 4, 8, 16, 332327281355832619896938662274793504, 73786976294838206528, 128, 0, 590295810358705652224, 4952969082979150127280686080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589254829054401445888, 5570730176802366373043896320, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 6189700196447167572818788352, 0, 0, 4951760157159535498105978880, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 6965112772934512850489050248, 0, 5572090218349432830865441800, 6191211353721685859287172224, 0, 4952969082979150127280686080, 0, 0, 0, 0, 0, 0, 6963412721000679778212118528, 0, 5570730176802366373043896320, 6189700196447167572818788352, 0, 4951760157159535498105978880, 0, 0, 0, 0, 0, 0, 550417059745597776704295863299604532, 0, 373868191525311697384055995059142692, 0, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625156200664662016, 0, 373845373814507589254829054401445888, 0, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[59]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness059
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 59).take 1

theorem originalWitnessesChecked059To060 :
    (originalWitnessWindow059To060).all originalWitnessChecker = true :=
  OriginalBitwiseWitness059.archivedCoordinatePassed

#print axioms originalWitnessesChecked059To060

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[14, 17, 20, 28, 32, 35], [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 43, 45, 46, 47, 48, 50, 55, 57, 59, 61, 62, 63, 64, 65, 67, 70, 71, 72, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 99, 100, 102, 103, 105, 113, 114, 116, 117, 119, 120, 121, 126, 127], #[0, 2, 4, 8, 16, 36893488147419103264, 664654562711665239793877324549587008, 445660115532636138132207568008, 0, 0, 356528092545551578383035401224, 2048, 4722366482869645217792, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 144185556820033536, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 4724672325878858907648, 41505174165846491136, 356526732504004511925213855744, 55340232221128654848, 36893488147419103232, 0, 445658415480702305059930636288, 0, 0, 356526732504004511925213855744, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 172799639454825108586665060283505967360, 356528092536328206346180625408, 445660115522836305343049368704, 0, 356528092536328206346180625408, 0, 0, 0, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 0, 0, 0, 445658415470902472270772436992, 0, 356526732494781139888359079936, 445658415470902472270772436992, 0, 356526732494781139888359079936, 10385227542369769371770537103065088, 172820409909909168104635085720987369472, 0, 747736383050623394768111990118285312, 830818203389581549742346655686983680, 0, 664654562711665239793877324549586944, 0, 0, 0, 0, 0, 0, 0, 10384593717069655257069788751462400, 170161952650688736130598070103723474944, 0, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 259199459182236642848837290581892792320, 172799639454824428565891527054595194880, 0, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0]⟩

theorem originalAddress : certificate.witnesses[60]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness060
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 60).take 1

theorem originalWitnessesChecked060To061 :
    (originalWitnessWindow060To061).all originalWitnessChecker = true :=
  OriginalBitwiseWitness060.archivedCoordinatePassed

#print axioms originalWitnessesChecked060To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[8, 10, 14, 33, 35, 36], [1, 2, 3, 11, 12, 13, 14, 27, 29, 31, 39, 40, 42, 43, 45, 46, 47, 55, 57, 75, 76, 77, 81, 82, 87, 88, 89, 99, 100, 102, 106, 107, 113, 114, 116, 120, 121, 122, 123, 124, 126, 127, 128], #[0, 2, 540687041982134286, 8, 0, 0, 0, 0, 0, 0, 0, 2048, 1099511631872, 540431955284490240, 4398046527488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 536870912, 0, 4400193994752, 0, 0, 0, 0, 0, 0, 0, 549755813888, 1099511627776, 0, 4398046511104, 8796093022208, 0, 170161952650688736130598070103723474944, 540687041982103552, 341030057674138208818686491176126644224, 0, 0, 0, 0, 0, 0, 0, 540431955284459520, 0, 540431955284459520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329228629610555997405274423087333504, 2658457259221111994810548846174667008, 346347015292700840568105973118989763584, 0, 0, 0, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 0, 0, 0, 85080976325344368065299017459675693056, 170161952650688736130598034919351386112, 341030057674138208818685224538731446272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1329228629610555997405274423087333504, 2658457259221111994810548846174667008, 0, 346347015292700840568105973118989763584, 0, 0, 0, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 0, 0, 0, 0, 85080976325344368065299017459675693056, 170161952650688736130598034919351386112, 0, 341030057674138208818685224538731446272, 0, 0, 0, 1329228629610555997405274423087333504, 2658457259221111994810548846174667008, 346347015292700840568105973118989763584, 31901715287818506763995646892257050624, 21267810191879004509330431261504700416, 0, 85080976325344368065299017459675693056, 170161952650688736130598034919351386112, 341030057674138208818685224538731446272]⟩

theorem originalAddress : certificate.witnesses[61]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness061
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 61).take 1

theorem originalWitnessesChecked061To062 :
    (originalWitnessWindow061To062).all originalWitnessChecker = true :=
  OriginalBitwiseWitness061.archivedCoordinatePassed

#print axioms originalWitnessesChecked061To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[7, 26, 31, 34], [2, 3, 4, 5, 7, 9, 10, 27, 30, 31, 35, 37, 43, 46, 47, 48, 49, 51, 54, 75, 77, 78, 80, 81, 83, 87, 89, 90, 92, 99, 101, 102, 103, 104, 106, 109, 113, 115, 117, 118, 120, 122, 123, 125], #[0, 0, 4, 264452523040700131966986, 550417059745597776704295863299604532, 373868191525311697384055995059142692, 0, 128, 0, 137438953984, 8667695895204505523486459136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 74442771357214894738533288590390067200, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589254829054401445888, 9748777809395063584827899904, 550383467004691728625156200664662016, 373845373814507589254829054401445888, 0, 8665580275022431722244407296, 0, 0, 8665580275020179922430722048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 8667695895204505523486459136, 0, 8667695895204505523486459136, 74442771357214894738533288590390067200, 0, 74442771357214894738533288590390067200, 0, 0, 0, 9748777809395063584827899904, 0, 9748777809395063584827899904, 8665580275020179922430722048, 0, 8665580275020179922430722048, 0, 0, 0, 0, 0, 0, 10775030101939949912721977245712, 0, 373868191525311697383985626314965024, 83747414230764589331873188579240837184, 550417059745597776704216698462404656, 373868191525311697383985626314965024, 0, 74444150561051018090647512196642242560, 0, 0, 74442771357197969777058683779259826176, 0, 0, 0, 550383467004691728625077035827462144, 0, 373845373814507589254758685657268224, 0, 550383467004691728625077035827462144, 373845373814507589254758685657268224, 0, 83747414230764589331873188579240837184, 0, 83747414230764589331873188579240837184, 74442771357197969777058683779259826176, 0, 74442771357197969777058683779259826176, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[62]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness062
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 62).take 1

theorem originalWitnessesChecked062To063 :
    (originalWitnessWindow062To063).all originalWitnessChecker = true :=
  OriginalBitwiseWitness062.archivedCoordinatePassed

#print axioms originalWitnessesChecked062To063

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[7, 10, 14, 26], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 37, 39, 42, 43, 46, 47, 51, 54, 55, 57, 75, 77, 78, 80, 87, 89, 90, 92], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 137438953984, 4952969082979150127280686080, 2048, 0, 144115188075864064, 4398046527488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 4400193994752, 0, 0, 0, 171798691840, 0, 137438953472, 0, 4947802324992, 0, 0, 4398046511104, 8796093022208, 0, 0, 144185556820033536, 5570730176802366373043896320, 0, 0, 0, 6189700196447167572818788352, 0, 0, 4951760157159535498105978880, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6965112772934512850489050248, 0, 5572090218349432830865441800, 6191211353721685859287172224, 0, 4952969082979150127280686080, 0, 0, 0, 0, 0, 0, 6963412721000679778212118528, 0, 5570730176802366373043896320, 6189700196447167572818788352, 0, 4951760157159535498105978880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[63]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness063
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 63).take 1

theorem originalWitnessesChecked063To064 :
    (originalWitnessWindow063To064).all originalWitnessChecker = true :=
  OriginalBitwiseWitness063.archivedCoordinatePassed

#print axioms originalWitnessesChecked063To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[12, 23, 29, 36], [1, 2, 3, 4, 5, 7, 8, 9, 27, 29, 30, 32, 33, 35, 36, 43, 46, 47, 51, 53, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 89, 99, 101, 102, 103, 104, 106, 108, 110, 111, 113, 116, 120, 122, 126, 128], #[0, 154704725978809957976376714, 4, 605743793789575833170961871392976404570, 4333463576880202209016494000439348, 2943484693729948670275354506559524, 0, 128, 137515311981164446579950976, 9007199254741504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 152324653271443656788672512, 2920666982925840541048413848862720, 0, 4299870835974154129876831365496832, 2920666982925840541048413848862720, 0, 135399691796838845524213760, 135399691796838845524213760, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 596439140140978847223674413170886180864, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 154704725978809923482420490, 605567244921355547091641631524735942730, 137515311981164412220212480, 137515311981164412220212480, 0, 152324653271443622294716416, 152324653271443622294716416, 0, 135399691796838811164475392, 135399691796838811164475392, 0, 596262602047788663084304086024622964736, 0, 596262602047788663084304086024622964736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10775030101939949912721977245712, 0, 2943484693729948670275353432817696, 605743793788492371184063938234354237520, 4333463576880202209016492792479792, 2943484693729948670275353432817696, 0, 4299870835974154129876830157537280, 0, 2920666982925840541048412775120896, 0, 4299870835974154129876830157537280, 2920666982925840541048412775120896, 0, 596439140139895649689299520712395980800, 0, 0, 596439140139895649689299520712395980800, 0, 0, 0, 605567244920272085104743707162206797888, 0, 605567244920272085104743707162206797888, 0, 0, 0, 596262602046705465549929202362225786880, 0, 596262602046705465549929202362225786880]⟩

theorem originalAddress : certificate.witnesses[64]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness064
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 64).take 1

theorem originalWitnessesChecked064To065 :
    (originalWitnessWindow064To065).all originalWitnessChecker = true :=
  OriginalBitwiseWitness064.archivedCoordinatePassed

#print axioms originalWitnessesChecked064To065

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 4, 17, 20, 27, 32, 35, 36], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 43, 45, 47, 48, 50, 59, 61, 62, 64, 65, 67, 68, 71, 72, 75, 76, 77, 78, 79, 87, 88, 89, 93, 94, 96, 97, 99, 100, 102, 103, 105, 113, 114, 116, 117, 119, 120, 121, 122, 126, 127, 128], #[0, 2, 4, 8, 16, 36893488147419103264, 64, 267396068962406600752123347330, 178264045975322041002951180546, 0, 0, 2048, 4722366482869645217792, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10466357180784376053466326242426880, 0, 194088220101788172613965516983028940800, 0, 83730857446275008427800979757334528, 837308574462750084278009797573345280, 0, 669846859570200067422407838058676224, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 680020773533228910772480, 388134574774854567765273207270694454272, 267396068959524296990606229888, 178264045973016197993737486592, 0, 0, 0, 0, 0, 0, 0, 97033643693713301930929283369044803584, 194067287387426603861858566738089607168, 388134574774853207723726140812872908800, 0, 0, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 10466357180784376053466326242426880, 194088220101788172613965516983028940800, 0, 83730857446275008427800979757334528, 837308574462750084278009797573345280, 0, 669846859570200067422407838058676224, 0, 0, 0, 0, 0, 0, 0, 10466357180784376053466326242426880, 194088220101788172613965516983028940800, 0, 83730857446275008427800979757334528, 837308574462750084278009797573345280, 0, 669846859570200067422407838058676224, 97033643693713301930929283369044803584, 194067287387426603861858566738089607168, 388134574774853207723726140812872908800, 0, 0, 0, 97033643693713301930929283369044803584, 194067287387426603861858566738089607168, 388134574774853207723726140812872908800]⟩

theorem originalAddress : certificate.witnesses[65]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness065
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 65).take 1

theorem originalWitnessesChecked065To066 :
    (originalWitnessWindow065To066).all originalWitnessChecker = true :=
  OriginalBitwiseWitness065.archivedCoordinatePassed

#print axioms originalWitnessesChecked065To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[3, 15, 21, 27, 28, 35], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 15, 17, 23, 24, 43, 45, 47, 55, 58, 59, 61, 62, 63, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 80, 87, 88, 93, 94, 95, 96, 97, 98, 99, 100, 113, 114, 120, 121, 126, 127], #[0, 2, 35434465983339138414606, 8, 0, 0, 0, 89132022987084559749172166784, 178264045975322041002951180544, 0, 356528092545551578383035401216, 2048, 4722438541563211550720, 35417748621522339133440, 288230376151728128, 7086540160087470807042, 0, 4724744419757334335490, 0, 0, 0, 0, 0, 7083657812344817326080, 4722438541563211550720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 170161952650688736130598070103723474944, 0, 288371113640067072, 0, 0, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 178263365954548507774040408064, 35434465983339138383872, 356526732504004511925213855744, 0, 0, 0, 89131682976697793134716780544, 178263365954548507774040408064, 0, 356526732504004511925213855744, 35417748621522339102720, 0, 35417748621522339102720, 0, 340010386766614455386240, 680020773533228910772480, 356528092536328206346180625408, 89132022986508098996868743296, 178264045973016197993737486592, 356528092536328206346180625408, 0, 0, 0, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0, 0, 0, 0, 89131682976121332382413357056, 178263365952242664764826714112, 356526732494781139888359079936, 89131682976121332382413357056, 178263365952242664764826714112, 356526732494781139888359079936, 259230614864864772188112919628754190722, 172820409909909848125408618949898141954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255242928976033104195897096359492190208, 170161952650688736130598070103723474944, 0, 0, 0, 0, 0, 259199459182237662879997590425258951040, 172799639454825108586665060283505967360, 0, 0, 0, 0, 255211775194881895230125869401051758592, 170141183463254596820083912934034505728, 0]⟩

theorem originalAddress : certificate.witnesses[66]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness066
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 66).take 1

theorem originalWitnessesChecked066To067 :
    (originalWitnessWindow066To067).all originalWitnessChecker = true :=
  OriginalBitwiseWitness066.archivedCoordinatePassed

#print axioms originalWitnessesChecked066To067

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[10, 12, 13, 15, 23, 24], [1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 27, 29, 31, 35, 36, 38, 39, 42, 43, 45, 46, 47, 51, 53, 55, 56, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86], #[0, 2, 606117661989768840763561691910590433278, 8, 0, 0, 0, 1329228629610555997405274423087333504, 23926267451100116504140980107679367424, 606117661989768840763559466499055814528, 47858094817732834022436924893056467968, 2048, 72057594037932032, 0, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 21267810191879004509330431262041571328, 0, 2147483648, 0, 0, 0, 10633905095939502254665215630752350208, 21267810191879004509330431261504700416, 0, 42541137199170202273016176312798150656, 4947802324992, 0, 0, 4398046511104, 8796093022208, 0, 72092778410016768, 596812985523458935087960681146786775040, 288371113640067072, 0, 0, 0, 596812985523458935087958455735252156416, 0, 596812985523458935087958455735252156416, 0, 36028797018963968, 72057594037927936, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11963133725550058252070490053973901440, 23926267451100116504140980108216238336, 47858094817732834022436924912383820800, 11963133725550058252070490053839683712, 23926267451100116504140980107679367424, 47858094817732834022436924893056467968, 10633905095939502254665215630886567936, 21267810191879004509330431262041571328, 42541137199170202273016176332125503488, 10633905095939502254665215630752350208, 21267810191879004509330431261504700416, 42541137199170202273016176312798150656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[67]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness067
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 67).take 1

theorem originalWitnessesChecked067To068 :
    (originalWitnessWindow067To068).all originalWitnessChecker = true :=
  OriginalBitwiseWitness067.archivedCoordinatePassed

#print axioms originalWitnessesChecked067To068

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[7, 10, 14, 15, 31, 34], [2, 3, 4, 5, 7, 9, 11, 13, 14, 27, 30, 31, 35, 37, 39, 42, 43, 46, 47, 48, 49, 55, 57, 58, 75, 77, 81, 83, 99, 101, 102, 103, 104, 106, 109, 113, 115, 117, 118, 120, 122, 123, 125], #[0, 0, 4, 8, 550417059745597776704295863299604532, 373868191525311697384055995059142692, 0, 4333463576880202209019414578211508, 0, 2943484693729948670277690968777252, 0, 2048, 0, 144115188075864064, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2920666982925840541050750311071744, 2147483648, 0, 0, 0, 4299870835974154129879751943258112, 0, 2920666982925840541050750311071744, 0, 4947802324992, 0, 0, 4398046511104, 8796093022208, 0, 0, 70368744177664, 288371113640067072, 550383467004691728625156200664662016, 373845373814507589254829054401445888, 0, 0, 0, 0, 0, 36028797018963968, 0, 144115188075855872, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59822536758604102584406070638678114392, 0, 47858094817654253844161973741150011464, 0, 0, 0, 53176340369227624169019353948175204352, 0, 42541137199092831020560839790066401280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10775030101939949912721977245712, 0, 373868191525311697383985626314965024, 47858094817644431321877604876958040128, 550417059745597776704216698462404656, 373868191525311697383985626314965024, 0, 53176340369215534910823207654146441216, 0, 0, 42541137199083159614003922754521268224, 0, 0, 0, 550383467004691728625077035827462144, 0, 373845373814507589254758685657268224, 0, 550383467004691728625077035827462144, 373845373814507589254758685657268224, 0, 59822536758591824431550609558840803408, 0, 47858094817644431321877604876958040128, 53176340369215534910823207654146441216, 0, 42541137199083159614003922754521268224, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[68]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness068
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 68).take 1

theorem originalWitnessesChecked068To069 :
    (originalWitnessWindow068To069).all originalWitnessChecker = true :=
  OriginalBitwiseWitness068.archivedCoordinatePassed

#print axioms originalWitnessesChecked068To069

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[1, 3, 18, 19, 24, 28, 30, 33], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 18, 20, 21, 23, 24, 27, 29, 31, 32, 34, 35, 38, 59, 62, 63, 64, 66, 67, 69, 70, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 93, 95, 96, 98, 99, 100, 102, 103, 105, 106, 107, 109, 110, 112, 120, 121, 123, 124], #[0, 2, 4, 8, 16, 2097184, 64, 128, 0, 590295810358705652224, 1208925819614629174707200, 25335810, 16912386, 0, 0, 32768, 0, 16908288, 2359296, 0, 3145728, 2097152, 0, 25329664, 16908288, 0, 0, 134217728, 0, 21267810191879004509330431262041571328, 0, 2147483648, 6490371073168534535663141886361600, 0, 5192296858534827628530513509089280, 96714065569170643214139392, 0, 0, 77371252455336542059102208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 316912651237648971091587104768, 0, 0, 0, 0, 340010386766614455386240, 23926103924172687062548187032965873920, 1360041547066457821545472, 1511157274518286468383872, 0, 1208925819614629174707200, 21760664753063359504449536, 21267647932602175295967039683494412288, 87042659012253575456751616, 96714065569170643214139392, 0, 77371252455336542059102208, 0, 0, 0, 0, 0, 0, 445658415470902472270772436992, 0, 356526732494781139888359079936, 396140813899487261274807468032, 0, 316912651237648971091587104768, 81763463714720796396537490964480, 23926267451099436483367446879305465856, 0, 5886969387459897340550709013118976, 6541077097177663711723010014576640, 0, 5232861677742130969378408011661312, 81129638414606681695789139361792, 21267810191879004509330431262041571328, 0, 5841333965851681082096827697725440, 6490371073168534535663141886361600, 0, 5192296858534827628530513509089280, 0, 0, 0, 0, 0, 0, 0, 35889155886258010562661980706082652160, 23926103924172007041774653804055101440, 0, 31901471898903262943950559525241618432, 21267647932602175295967039683494412288, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[69]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness069
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 69).take 1

theorem originalWitnessesChecked069To070 :
    (originalWitnessWindow069To070).all originalWitnessChecker = true :=
  OriginalBitwiseWitness069.archivedCoordinatePassed

#print axioms originalWitnessesChecked069To070

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[8, 10, 21, 27, 28, 34], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 27, 29, 31, 39, 40, 42, 59, 61, 62, 63, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 93, 94, 95, 96, 97, 98, 99, 102, 106, 109, 120, 122, 123, 125], #[0, 2, 35434465983339138414606, 8, 0, 0, 0, 89132022987084559749172166784, 178264045975322041002951180544, 0, 356528092545551578383035401216, 2048, 1099511631872, 35417748621522339133440, 4398046527488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1100048498688, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 549755813888, 1099511627776, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 35434465983339138383872, 356526732504004511925213855744, 0, 0, 0, 89131682976697793134716780544, 178263365954548507774040408064, 0, 356526732504004511925213855744, 35417748621522339102720, 0, 35417748621522339102720, 0, 340010386766614455386240, 178264045973016197993737486592, 1360041547066457821545472, 89132022986508098996868743296, 178264045973016197993737486592, 356528092536328206346180625408, 53169119831505438239917599346174984192, 0, 42535295865204350591934079504427778048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89131682976121332382413357056, 178263365952242664764826714112, 356526732494781139888359079936, 89131682976121332382413357056, 178263365952242664764826714112, 356526732494781139888359079936, 59815995681605150143538036558346060936, 0, 0, 47852861956055091891467546504372159496, 0, 0, 0, 53169849998251169700052861449502982144, 0, 0, 42535944902311667445387645818616414208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59815259810431717656370467719853638784, 0, 47852207848345374125096374203370701824, 53169119831505438239917599346174984192, 0, 42535295865204350591934079504427778048, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[70]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness070
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 70).take 1

theorem originalWitnessesChecked070To071 :
    (originalWitnessWindow070To071).all originalWitnessChecker = true :=
  OriginalBitwiseWitness070.archivedCoordinatePassed

#print axioms originalWitnessesChecked070To071

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[2, 4, 10, 17, 20, 23, 27, 34], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 25, 27, 29, 31, 35, 36, 39, 42, 59, 61, 62, 64, 65, 67, 68, 71, 72, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 93, 94, 96, 97, 99, 102, 106, 109, 120, 122, 123, 125], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 1020031160299843366158722, 680020773533228910772482, 0, 0, 2048, 4722366482869645217792, 33562624, 4398046527488, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 21267810191879004509330431262041571328, 0, 2147483648, 0, 0, 0, 31901634158180092157313951103788777472, 21267810191879004509330431262041571328, 0, 0, 4947802324992, 0, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 267395048930669840156453765120, 178263365954548507774040408064, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 680020773533228910772480, 47852207848345374125096374203370701824, 1020031160299843366158720, 680020773533228910772480, 0, 10633823966301087647983519841747206144, 21267647932602175295967039683494412288, 42535295865204350591934079504427778048, 31901471898903262943950559525241618432, 21267647932602175295967039683494412288, 0, 0, 0, 0, 0, 0, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 267395048928363997147240071168, 178263365952242664764826714112, 0, 59815995681605150143538036558346060936, 0, 0, 47852861956055091891467546504372159496, 0, 0, 0, 53169849998251169700052861449502982144, 0, 0, 42535944902311667445387645818616414208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59815259810431717656370467719853638784, 0, 47852207848345374125096374203370701824, 53169119831505438239917599346174984192, 0, 42535295865204350591934079504427778048, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[71]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness071
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 71).take 1

theorem originalWitnessesChecked071To072 :
    (originalWitnessWindow071To072).all originalWitnessChecker = true :=
  OriginalBitwiseWitness071.archivedCoordinatePassed

#print axioms originalWitnessesChecked071To072

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[9, 13, 31, 33], [1, 2, 4, 5, 11, 12, 13, 27, 29, 30, 39, 41, 43, 45, 46, 48, 49, 55, 56, 75, 76, 81, 82, 99, 100, 101, 103, 104, 106, 107, 113, 115, 117, 118, 120, 121, 123, 124], #[0, 2, 4, 0, 550417059745597776704295863299604532, 373868191525311697384055995059142692, 0, 0, 0, 0, 0, 2048, 72057594037932032, 2199023263744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 21267810191840318883102763059731496960, 2200096997376, 0, 0, 0, 0, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 72092778410016768, 373845373814507589254829054401445888, 0, 550383467004691728625156200664662016, 373845373814507589254829054401445888, 0, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889401176591239622505256886843998210, 23926267451060826415003504591318810626, 0, 0, 0, 0, 31901715287760478324654144589463027712, 21267810191840318883102763059731496960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 633825300114114700748351602688, 23926267451055915153861320159759695872, 373868191525311697383422676361543680, 0, 550417059745597776703372273532272640, 373868191525311697383422676361543680, 0, 31901715287753224769736456813743702016, 21267810191835483179824304542495801344, 0, 0, 0, 0, 0, 550383467004691728624232610897330176, 0, 373845373814507589254195735703846912, 0, 550383467004691728624232610897330176, 373845373814507589254195735703846912, 0, 35889401176583872730791980239639543808, 23926267451055915153861320159759695872, 0, 31901715287753224769736456813743702016, 21267810191835483179824304542495801344, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[72]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness072
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 72).take 1

theorem originalWitnessesChecked072To073 :
    (originalWitnessWindow072To073).all originalWitnessChecker = true :=
  OriginalBitwiseWitness072.archivedCoordinatePassed

#print axioms originalWitnessesChecked072To073

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[9, 12, 13, 23], [1, 2, 7, 8, 9, 11, 12, 13, 27, 29, 30, 35, 36, 39, 41, 43, 45, 46, 51, 53, 55, 56, 75, 76, 78, 79, 81, 82, 84, 85], #[0, 2, 4, 0, 0, 0, 0, 128, 39290089137475516897427712, 9007199254741504, 0, 2048, 72057594037932032, 2199023263744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 43521329506126719545769984, 2200096997376, 0, 0, 0, 0, 58028439341502303465111552, 38685626227668202310074368, 0, 0, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 72092778410016768, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66302025419489922550595970, 44201350279659948456542466, 0, 58935133706213275346141568, 39290089137475516897427712, 0, 65281994259190079184437248, 43521329506126719545769984, 0, 58028439341502303465111552, 38685626227668202310074368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[73]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness073
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 73).take 1

theorem originalWitnessesChecked073To074 :
    (originalWitnessWindow073To074).all originalWitnessChecker = true :=
  OriginalBitwiseWitness073.archivedCoordinatePassed

#print axioms originalWitnessesChecked073To074

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 37 := ⟨[1, 5, 14, 32], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 46, 47, 48, 50, 55, 57, 99, 102, 103, 105, 113, 116, 117, 119], #[0, 0, 4, 8, 16, 2097184, 664654562711665239793877324549587008, 0, 0, 0, 0, 2048, 0, 144115188075864064, 67125248, 32768, 0, 0, 2359296, 67633152, 3145728, 2097152, 0, 75497472, 0, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 924285251270909474088351858358747224, 0, 0, 747736383050623394768111990118285384, 830818203389581549742346655686983760, 0, 664654562711665239793877324549587008, 0, 0, 0, 0, 0, 0, 0, 924228840819199317879985255066107904, 0, 0, 747690747629015178509658108802891776, 830767497365572420566286787558768640, 0, 664613997892457936453029430047014912, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[74]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness074
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148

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
    List (BaseCocycleCoordinateWitness 13 129 37) :=
  (certificate.witnesses.toList.drop 74).take 1

theorem originalWitnessesChecked074To075 :
    (originalWitnessWindow074To075).all originalWitnessChecker = true :=
  OriginalBitwiseWitness074.archivedCoordinatePassed

#print axioms originalWitnessesChecked074To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial148
