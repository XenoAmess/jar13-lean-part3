module

public import R865MarkedCore160Part004
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial160MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore160Part005

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[16, 21, 29, 32], [2, 3, 4, 5, 6, 7, 9, 15, 18, 19, 20, 21, 55, 58, 59, 60, 62, 63, 65, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 89, 90, 91, 92, 93, 95, 97, 110, 111, 113, 114, 116, 118, 119, 121], #[0, 0, 4, 8, 16, 157198135481764750412480544, 4611686018427387968, 35048020507300663286333918804968068, 0, 23365347004867115078528231144423940, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 176847902416985344214040576, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 23365335863406761510105757052305408, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 35048003795110132933700207666790400, 0, 23365335863406761510105757052305408, 0, 0, 0, 0, 0, 9824883467610296875515904, 176847902416985344214040576, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 9824883467610296875515904, 176847902416985344214040576, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 0, 0, 0, 0, 0, 0, 5570730176784211237046059136, 23365347004867114790297854992712192, 24258422512669362470224612472897143808, 35048020507300662962074745634292352, 23365347004867114790297854992712192, 0, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35048003795110132609441034496114688, 23365335863406761221875380900593664, 0, 35048003795110132609441034496114688, 23365335863406761221875380900593664, 0, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[15, 22, 30, 31], [2, 3, 4, 5, 6, 7, 10, 15, 18, 19, 20, 22, 55, 58, 59, 60, 61, 63, 66, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 89, 90, 91, 92, 94, 95, 96, 110, 112, 113, 115, 116, 117, 119, 120], #[0, 0, 4, 8, 16, 2305843009213693984, 314396270963529500824961088, 58413367512167778364862149949392008, 0, 0, 46730694009734230157056462288847880, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 2594073385365405696, 46730671726813523020211514104610816, 3458764513820540928, 2305843009213693952, 0, 58413339658516894443805964719095808, 0, 0, 46730671726813523020211514104610816, 0, 0, 0, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 5570730176784211237046059136, 12129211256334681235112306236448571904, 46730694009734229580595709985424384, 58413367512167777752372600627004544, 0, 46730694009734229580595709985424384, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[8, 11, 17, 20, 24, 27, 33, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 23, 26, 27, 28, 30, 39, 41, 42, 44, 45, 47, 49, 51, 52, 55, 57, 59, 63, 64, 67, 70, 71, 72, 73, 74, 76, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 98, 99, 100, 104, 105, 107, 108, 116, 117, 118, 122, 123, 124], #[0, 2, 4, 8, 16, 35184372088864, 314396270963529500824961088, 128, 18446744073709551872, 324528457178741010388305166991872, 0, 2048, 4503599627374592, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245212870648479104356158013440, 39299533870441187603120128, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 4398046511104, 0, 52776558133248, 35184372088832, 0, 486777830487640090878421472641024, 0, 324518553658426727346105973997568, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 0, 1181168081469714726912, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 9824883467610296875515904, 12129211245212870648479104356158013440, 39299533870441187603120128, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 39299533870441187603120128, 392995338704411876031201280, 0, 314396270963529500824961024, 5570730176784211237046059136, 11141460353568422474092118528, 24258422512669362470224612472897143808, 486792685768111515441720262132352, 324528457178741010388305166991872, 0, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 486777830487640090878421472641024, 324518553658426727346105973997568, 0, 0, 0, 0, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 13, 15, 18, 24, 25], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 23, 26, 27, 28, 30, 31, 33, 39, 41, 43, 47, 48, 51, 54, 55, 57, 58, 60, 61, 67, 68, 71, 73, 74, 76, 83, 85, 86, 88, 89, 90, 92, 93, 98, 99, 101, 102], #[0, 2, 4, 8, 16, 2305843009213693984, 309560567685070984121942080, 128, 281474976710912, 5080505921227200648194595750400, 0, 2048, 295147905179352829952, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 5704427701027032306743821467648, 348170636049013203523338240, 386856262276681337248153600, 0, 309485009821345069798522880, 7605903601369376408990956650496, 0, 5070602400912917605995402756096, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 0, 18023194602504192, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 295292020367428681728, 2594073385365405696, 0, 3458764513820540928, 2305843009213693952, 0, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 435319548307131071396315224, 0, 348255638645704857137184840, 386950709606338730152427600, 0, 309560567685070984121942080, 0, 0, 0, 0, 0, 0, 435213295061266504379006976, 0, 348170636049013203523338240, 386856262276681337248153600, 0, 309485009821345069798522880, 8573353742070901093824697729668, 5715569161380600729217913586180, 0, 7620758881840800972289746141824, 5080505921227200648194595750400, 0, 0, 0, 0, 8556641551540548460113559552000, 5704427701027032306743821467648, 0, 7605903601369376408990956650496, 5070602400912917605995402756096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 12, 17, 18, 19, 25], [1, 2, 7, 8, 9, 11, 12, 13, 23, 26, 31, 33, 39, 41, 42, 47, 48, 51, 53, 55, 57, 58, 63, 64, 67, 68, 69, 89, 90, 92, 93, 98, 99, 101, 102], #[0, 2, 4, 0, 0, 0, 0, 128, 256, 21098786493719001335604433305731584, 0, 2048, 295147905179352829952, 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35604202208150798936949243393344132, 0, 0, 23736134805433872179033373488972292, 0, 0, 0, 0, 31648179740578492779893873467982464, 0, 21098786493719001335604433305731584, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 9011597301252096, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 144115188075855872, 590584040734857363456, 0, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35604202208150798936949243393344132, 23736134805433872179033373488972292, 0, 31648179740578492779893873467982464, 21098786493719001335604433305731584, 0, 0, 0, 0, 35604202208150798936949243393344132, 23736134805433872179033373488972292, 0, 31648179740578492779893873467982464, 21098786493719001335604433305731584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[15, 17, 20, 24, 25, 26], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 23, 26, 27, 28, 30, 31, 33, 34, 55, 57, 58, 59, 60, 61, 63, 64, 67, 70, 71, 73, 74, 76, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 98, 99, 100, 101, 102, 103], #[0, 81778714517034912034249642879223694, 4, 8, 16, 2305843009213693984, 314396270963529500824961088, 5570730176784211237046059136, 81778714517034910989414529329268608, 12129211256334681235112306236448571904, 24258422512669362470224612472897143808, 58413367512169112295042980071361752, 0, 0, 46730694009735415360363198127555656, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245212870648479104356158013440, 39299533870441187603120128, 392995338704411876031201280, 0, 314396270963529500824961024, 6064605622596610440771941879030743040, 0, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 81778675521923674544770983556808704, 2594073385365405696, 46730671726814708223518249943302144, 3458764513820540928, 2305843009213693952, 0, 81778675521923673499935870006853632, 81778675521923673499935870006853632, 0, 0, 58413339658518228373986794841047040, 0, 0, 46730671726814708223518249943302144, 442119756042463360509837400, 0, 353695804833970688428081224, 392995338704411876031201360, 0, 314396270963529500824961088, 0, 0, 0, 0, 0, 0, 442119756042463360509837312, 0, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 6064605628177165501023763412952318080, 12129211256354331002047526830250131968, 24258422512708662004095053660500263936, 6064605628167340617556153116076802176, 12129211256334681235112306236448571904, 24258422512669362470224612472897143808, 0, 0, 0, 6064605622606435324239552175906258944, 12129211245212870648479104356158013440, 24258422490425741296958208712316026880, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 13, 16, 17, 18, 26], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 23, 27, 31, 34, 39, 41, 43, 47, 48, 51, 54, 55, 57, 59, 60, 62, 63, 64, 67, 68, 89, 91, 92, 94, 98, 100, 101, 103], #[0, 2, 0, 8, 58413367512169112295042980071361752, 0, 46730694009735415360363198127555656, 128, 256, 0, 42197572987438002671208866611463168, 2048, 295147905179352829952, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 59340337013584671115982616882316424, 0, 0, 0, 47472269610867744358066746977944584, 0, 0, 0, 52746966234297494115498306773714048, 0, 0, 42197572987438002671208866611463168, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 0, 18023194602504192, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 144115188075855872, 0, 46730671726814708223518249943302144, 58413339658518228373986794841047040, 0, 46730671726814708223518249943302144, 27670116110564327424, 18446744073709551616, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59340337013584671115982616882316424, 0, 47472269610867744358066746977944584, 52746966234297494115498306773714048, 0, 42197572987438002671208866611463168, 0, 0, 0, 59340337013584671115982616882316424, 0, 47472269610867744358066746977944584, 52746966234297494115498306773714048, 0, 42197572987438002671208866611463168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[6, 11, 16, 17, 23, 27], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 23, 26, 27, 28, 29, 35, 38, 39, 41, 42, 47, 49, 51, 52, 55, 57, 59, 60, 62, 63, 64, 71, 72, 74, 75, 83, 84, 86, 87, 89, 90, 92, 93, 104, 105, 107, 108], #[0, 2, 4, 8, 16, 154780283842535492060971040, 4611686018427387968, 128, 18446744073709551872, 324528457178741010388305166991872, 0, 2048, 4503599627374592, 0, 274877923328, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 174085318024506601761669120, 275012124672, 232113757366008802348892160, 154742504910672534899261440, 0, 0, 0, 0, 0, 309237645312, 0, 0, 274877906944, 549755813888, 0, 4505798650626048, 365083372865730068198398523080704, 0, 0, 0, 0, 486777830487640090878421472641024, 0, 324518553658426727346105973997568, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 0, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 27670116110564327424, 18446744073709551616, 0, 0, 0, 0, 0, 0, 261191728984278642827722804, 174127819322852428568592420, 0, 232170425763803238091456560, 154780283842535492060971040, 0, 0, 0, 0, 0, 0, 0, 261127977036759902617337856, 174085318024506601761669120, 0, 232113757366008802348892160, 154742504910672534899261440, 0, 547641771489125454788922167001732, 365094514326083636620872615199236, 0, 486792685768111515441720262132352, 324528457178741010388305166991872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 547625059298595102155211028824064, 365083372865730068198398523080704, 0, 486777830487640090878421472641024, 324518553658426727346105973997568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow042To066 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 42).take 24

theorem originalWitnessesChecked042To066 :
    (originalWitnessWindow042To066).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked042To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow066To090 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 66).take 24

theorem originalWitnessesChecked066To090 :
    (originalWitnessWindow066To090).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked066To090

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow090To114 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 90).take 24

theorem originalWitnessesChecked090To114 :
    (originalWitnessWindow090To114).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked090To114

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow114To138 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 114).take 24

theorem originalWitnessesChecked114To138 :
    (originalWitnessWindow114To138).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked114To138

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow138To162 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 138).take 24

theorem originalWitnessesChecked138To162 :
    (originalWitnessWindow138To162).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked138To162

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow162To186 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 162).take 24

theorem originalWitnessesChecked162To186 :
    (originalWitnessWindow162To186).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked162To186

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow186To210 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 186).take 24

theorem originalWitnessesChecked186To210 :
    (originalWitnessWindow186To210).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked186To210

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow210To234 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 210).take 24

theorem originalWitnessesChecked210To234 :
    (originalWitnessWindow210To234).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked210To234

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow234To258 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 234).take 24

theorem originalWitnessesChecked234To258 :
    (originalWitnessWindow234To258).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked234To258

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow258To282 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 258).take 24

theorem originalWitnessesChecked258To282 :
    (originalWitnessWindow258To282).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked258To282

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow282To306 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 282).take 24

theorem originalWitnessesChecked282To306 :
    (originalWitnessWindow282To306).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked282To306

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow306To330 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 306).take 24

theorem originalWitnessesChecked306To330 :
    (originalWitnessWindow306To330).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked306To330

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow330To354 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 330).take 24

theorem originalWitnessesChecked330To354 :
    (originalWitnessWindow330To354).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked330To354

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow354To378 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 354).take 24

theorem originalWitnessesChecked354To378 :
    (originalWitnessWindow354To378).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked354To378

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow378To401 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 378).take 23

theorem originalWitnessesChecked378To401 :
    (originalWitnessWindow378To401).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked378To401

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
      originalWitnessWindow042To066 ++
      originalWitnessWindow066To090 ++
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
      originalWitnessWindow378To401 := by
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
      originalWitnessesChecked042To066,
      originalWitnessesChecked066To090,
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
      originalWitnessesChecked378To401, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 35
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160
