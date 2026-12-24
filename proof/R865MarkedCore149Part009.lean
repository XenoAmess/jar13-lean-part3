module

public import R865MarkedCore149Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 7, 18, 26, 27, 33], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 29, 30, 32, 33, 35, 37, 59, 61, 63, 67, 70, 71, 72, 75, 76, 77, 78, 80, 81, 82, 93, 95, 96, 98, 99, 100, 101, 103, 104, 106, 107, 108, 110, 111, 127, 128, 130, 131], #[0, 2, 4, 8, 16, 2616430838871065484689204005830688, 4194368, 128, 0, 137438953984, 316913860163468585720761811968, 2048, 4722366482869645217792, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 2722259097626828058249866377751701749760, 1073741824, 0, 3894222643901120721397885131816960, 2596148429267413814265256754544640, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 4724672325878858907648, 0, 356526732504004511925213855744, 0, 0, 0, 396140813899487261274807468032, 0, 0, 316912651237648971091587104768, 7083549724304467820544, 4722366482869645213696, 0, 0, 340010386766614455386240, 3062541302288490372520651126833833574656, 356528092536328206346180625408, 396142325056761779561275851904, 0, 316913860163468585720761811968, 4083388403051326843554754479259731886080, 2722258935367551229036502986173154590720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658415470902472270772436992, 0, 356526732494781139888359079936, 396140813899487261274807468032, 0, 316912651237648971091587104768, 81763463714720796396537490964480, 3062541465815417121941470386680173166592, 2943484693729948670275354506559488, 0, 3924646258306598227033806008745984, 2616430838871065484689204005830656, 0, 81129638414606681695789139361792, 2722259097626828058249866377751701749760, 2920666982925840541048413848862720, 0, 3894222643901120721397885131816960, 2596148429267413814265256754544640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4593811953432734538749816390407384203264, 3062541302288489692499877593604922802176, 0, 4083388403051326843554754479259731886080, 2722258935367551229036502986173154590720, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[15, 18, 35, 38], [1, 3, 11, 12, 14, 43, 45, 47, 55, 58, 59, 61, 63, 71, 72, 75, 76, 77, 87, 88, 93, 95, 99, 100, 102, 113, 114, 120, 123, 127, 128, 129, 133, 134, 136, 138], #[0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2048, 4722366482869645217792, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 0, 288371113640067072, 0, 0, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 4724672325878858907648, 0, 348544848143094027261922463606690885402624, 0, 0, 0, 0, 0, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 0, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[15, 18, 23, 38], [1, 3, 7, 8, 11, 12, 14, 43, 45, 47, 51, 52, 55, 58, 59, 61, 63, 71, 72, 75, 76, 77, 78, 79, 87, 88, 90, 91, 93, 95, 99, 102, 120, 123, 127, 129, 136, 138], #[0, 2, 0, 8, 0, 0, 0, 33177561930478306364650894767471487615362, 22118374620318870909767263184178387091714, 0, 0, 2048, 4722366482869645217792, 0, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 0, 288371113640067072, 0, 0, 0, 32667138378195421749082328454235414331392, 21778092252130281166054885642021004902400, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 4724672325878858907648, 0, 348544848143094027261922463606690885402624, 0, 0, 0, 0, 0, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 33177561930478306364650894723491022504320, 22118374620318870909767263148994015002880, 0, 0, 0, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 436530436924584548730247451084711729824984, 0, 0, 349225412922571327157107018341893558764616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 435679730950871749161380872366456739725312, 0, 0, 348544848143094027261922463606690885402624, 0, 0, 0, 436530436924584548730145417531554023867520, 0, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[1, 3, 14, 20, 32, 36, 37], [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 43, 46, 47, 55, 57, 59, 61, 63, 64, 66, 71, 74, 75, 76, 77, 87, 89, 93, 94, 99, 100, 102, 103, 105, 113, 116, 120, 121, 123, 124, 126, 127, 128, 129, 133, 135, 136, 137], #[0, 2, 4, 8, 16, 2097184, 85070632295053823242971476047282831424, 0, 0, 0, 0, 2048, 16781312, 144115188075864064, 18889465931478580871168, 32768, 0, 16908288, 2359296, 0, 3145728, 2097152, 0, 25165824, 16777216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 43556890656628371308510102099512583520256, 0, 0, 0, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 174227230319531870165624478546593484636160, 0, 9223372036854775808, 106338239662793269924538285190975324160, 0, 85070591730234615939630628152780259328, 0, 0, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 170141184094294569624733867421397417984, 174567512687720459304871640438427065778176, 44237455436105669994768835953448686977024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54446102936191747065982368980101326962688, 0, 43556890656628371308510100832875188322304, 0, 0, 0, 261340845479297805248433259055376406413312, 174227230319531870165622172703584270942208, 0, 0, 0, 0, 633825300114114700748351602688, 174567512687700652188685210628114356371456, 0, 45635421608216258453881315393536, 106338290368817278961480624690555781120, 0, 85070632295053823169184499752444624896, 0, 0, 0, 0, 0, 0, 0, 54446102936190973353457815617429515010048, 0, 0, 43556890656627752338490458142737738760192, 0, 0, 0, 1329227995784915872903807060280344576, 174227230319512063124993606619185884954624, 0, 95704415696513942849074108340184809472, 106338239662793269832304564822427566080, 0, 85070591730234615865843651857942052864, 170141184094294531845802004464235708416, 174567512687700652188685210628114356371456, 44237455436105050873633465811482590576640, 0, 0, 0, 54446102936190973353457815617429515010048, 0, 43556890656627752338490458142737738760192, 261340845479268094687490409928778827431936, 174227230319512063124993606619185884954624, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[17, 22, 27, 32], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 35, 38, 59, 62, 63, 64, 66, 67, 69, 75, 77, 78, 80, 81, 83, 84, 86, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 120, 123, 124, 126], #[0, 0, 4, 264452523040700131966986, 10775030101939949912721977245712, 2943484693729948670275353432817696, 611075352725136167131602264197873425973312, 128, 0, 590295810358705652224, 137515311981164412220212480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2920666982925840541048413848862720, 152324653271443622294716416, 4299870835974154129876830157537280, 2920666982925840541048412775120896, 0, 135399691796838845524213760, 0, 0, 135399691796838811164475392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 609884364394079134943247475726924638060544, 609906961269938153870893776680582694043648, 0, 609884364394009810301035965216484218634240, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 154704725978809957976376714, 0, 154704725978809923482420490, 137515311981164446579950976, 0, 137515311981164412220212480, 152324653271443656788672512, 0, 152324653271443622294716416, 135399691796838845524213760, 0, 135399691796838811164475392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10775030101939949912721977245712, 0, 2943484693729948670275353432817696, 611075352725136167131602264197873425973312, 10775030101939949912721977245712, 2943484693729948670275353432817696, 611075352725136167131602264197873425973312, 4299870835974154129876830157537280, 0, 2920666982925840541048412775120896, 0, 4299870835974154129876830157537280, 2920666982925840541048412775120896, 0, 0, 0, 0, 0, 0, 0, 0, 609906961269938153870893776680582694043648, 0, 0, 609884364394009810301035965216484218634240, 609906961269938153870893776680582694043648, 0, 609884364394009810301035965216484218634240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[58]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness058
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 58).take 1

theorem originalWitnessesChecked058To059 :
    (originalWitnessWindow058To059).all originalWitnessChecker = true :=
  OriginalBitwiseWitness058.archivedCoordinatePassed

#print axioms originalWitnessesChecked058To059

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[13, 20, 24, 37], [1, 3, 7, 10, 11, 12, 14, 43, 45, 47, 51, 54, 55, 56, 59, 61, 63, 71, 74, 75, 76, 77, 78, 80, 87, 89, 90, 92, 93, 94, 99, 100, 120, 121, 127, 128, 136, 137], #[0, 2, 0, 8, 0, 0, 0, 55296808909910736335045396422837600781528, 0, 0, 44237455436110622963851816370213362861128, 2048, 72057594037932032, 0, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 54446102936197936766178817704582610681856, 0, 0, 43556890656633323068667261635010689499136, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 174227230319690326490948155126959925362688, 0, 18898689303515435630592, 0, 0, 0, 0, 0, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 170141184094294871856188771078691094656, 174567512687878916234658226826108093858048, 44237455436110622963851815103575967663104, 55296808909910736335045394865929135850624, 0, 44237455436110622963851815103575967663104, 0, 0, 0, 0, 0, 0, 54446102936197936766178816147674145751040, 0, 43556890656633323068667260368373294301184, 54446102936197936766178816147674145751040, 0, 43556890656633323068667260368373294301184, 261340845479535489736418773925926067503104, 174227230319690326490945849283950711668736, 0, 0, 0, 0, 261851269031818374351990222542923657904514, 174567512687878916234660532669117307552002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 261340845479535489736421656229687584620544, 174227230319690326490948155126959925362688, 0, 0, 0, 0, 0, 261851269031818374351987340239162140787072, 174567512687878916234658226826108093858048, 0, 0, 0, 0, 0, 0, 0, 261340845479535489736418773925926067503104, 174227230319690326490945849283950711668736, 0]⟩

theorem originalAddress : certificate.witnesses[59]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness059
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 59).take 1

theorem originalWitnessesChecked059To060 :
    (originalWitnessWindow059To060).all originalWitnessChecker = true :=
  OriginalBitwiseWitness059.archivedCoordinatePassed

#print axioms originalWitnessesChecked059To060

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[12, 13, 15, 20, 25, 26], [1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 43, 45, 46, 47, 51, 53, 55, 56, 58, 59, 61, 63, 67, 68, 70, 71, 74, 75, 76, 77, 78, 79, 80, 93, 94, 95, 96, 97, 98], #[0, 2, 77415557398421132556510052670210301757438, 8, 0, 0, 0, 170141184094294871856188771078691094656, 174567512687878916234658226826108093858048, 77415557398421132556510050444798767138688, 349225412922571327157024007993561865782272, 2048, 72057594037932032, 0, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 76224569033702032439822967182857271771136, 288371113640067072, 0, 0, 0, 76224569033702032439822964957445737152512, 0, 76224569033702032439822964957445737152512, 0, 36028797018963968, 72057594037927936, 0, 288230376151711744, 576460752303423488, 0, 174227230319690326490948155126959925362688, 0, 9223372036854775808, 0, 0, 0, 87113615159845163245472924641975355834368, 174227230319690326490945849283950711668736, 0, 348544848143094027261839453258359192420352, 21250649172913403461632, 0, 0, 18889465931478580854784, 87283756343939458117329689873806350352512, 174567512687878916234660532669117307552000, 349225412922571327157107018341893558764544, 87283756343939458117329113413054046929024, 174567512687878916234658226826108093858048, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87113615159845163245473501102727659257856, 174227230319690326490948155126959925362688, 348544848143094027261922463606690885402624, 87113615159845163245472924641975355834368, 174227230319690326490945849283950711668736, 348544848143094027261839453258359192420352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[60]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness060
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 60).take 1

theorem originalWitnessesChecked060To061 :
    (originalWitnessWindow060To061).all originalWitnessChecker = true :=
  OriginalBitwiseWitness060.archivedCoordinatePassed

#print axioms originalWitnessesChecked060To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[1, 5, 12, 13, 25, 32], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 20, 21, 23, 26, 43, 45, 46, 51, 53, 55, 56, 59, 61, 63, 64, 66, 67, 68, 75, 76, 78, 79, 93, 94, 96, 97, 99, 102, 103, 105, 120, 123, 124, 126], #[0, 2, 4, 8, 16, 2097184, 85070632295053823242971476047282831424, 128, 158456929786586387681028079872, 9007199254741504, 0, 2048, 72057594037932032, 0, 67125248, 32768, 0, 0, 2359296, 67633152, 3145728, 2097152, 0, 75497472, 0, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 0, 95704415696513942932084456671877791744, 106338239662793269924538285190975324160, 0, 85070591730234615939630628152780259328, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 0, 0, 0, 0, 267396068962406600752123347330, 178264045975322041002951180546, 0, 237685394679879581521542119808, 158456929786586387681028079872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 118301348035309222946680748125949263960, 0, 0, 95704461331935551148342910553193185352, 106338290368817279053714345059103539280, 0, 85070632295053823242971476047282831424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118301291624857512790472381522656624640, 0, 0, 95704415696513942932084456671877791744, 106338239662793269924538285190975324160, 0, 85070591730234615939630628152780259328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[61]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness061
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 61).take 1

theorem originalWitnessesChecked061To062 :
    (originalWitnessWindow061To062).all originalWitnessChecker = true :=
  OriginalBitwiseWitness061.archivedCoordinatePassed

#print axioms originalWitnessesChecked061To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[17, 23, 29, 38], [1, 2, 3, 4, 5, 7, 8, 9, 43, 45, 46, 48, 49, 51, 52, 59, 62, 63, 67, 69, 75, 76, 77, 78, 79, 87, 88, 90, 91, 93, 95, 99, 101, 102, 103, 104, 113, 115, 117, 118, 120, 123, 127, 129, 136, 138], #[0, 9751157882104690481922311562, 4, 611097949611908865710064635586586733445210, 550417059745597776704295863299604532, 373868191525311697384055995059142692, 0, 128, 8667695895206757323300144512, 590295810358705652224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 9748777809397324180734607360, 373845373814507589254829054401445888, 0, 550383467004691728625156200664662016, 373845373814507589254829054401445888, 0, 8665580275022431722244407296, 8665580275022431722244407296, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 609906961270007478513105863651775416893440, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 264452523040700131966986, 9751157882102429886015603978, 611075352725205492038266297749013977366602, 8667695895204505523486459136, 8667695895204505523486459136, 0, 0, 0, 0, 0, 0, 0, 9748777809395063584827899904, 9748777809395063584827899904, 0, 8665580275020179922430722048, 8665580275020179922430722048, 0, 609884364394079134943247475726924638060544, 0, 609884364394079134943247475726924638060544, 0, 0, 0, 10775030101939949912721977245712, 0, 373868191525311697383985626314965024, 611097949611839540803400025574693878628432, 550417059745597776704216698462404656, 373868191525311697383985626314965024, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625077035827462144, 0, 373845373814507589254758685657268224, 0, 550383467004691728625077035827462144, 373845373814507589254758685657268224, 0, 609906961269938153870893776680582694043648, 0, 0, 609906961269938153870893776680582694043648, 0, 0, 0, 611075352725136167131602264197873425973312, 0, 611075352725136167131602264197873425973312, 0, 0, 0, 0, 0, 0, 609884364394009810301035965216484218634240, 0, 609884364394009810301035965216484218634240]⟩

theorem originalAddress : certificate.witnesses[62]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness062
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 62).take 1

theorem originalWitnessesChecked062To063 :
    (originalWitnessWindow062To063).all originalWitnessChecker = true :=
  OriginalBitwiseWitness062.archivedCoordinatePassed

#print axioms originalWitnessesChecked062To063

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[14, 18, 31, 35], [1, 2, 4, 5, 11, 12, 13, 43, 45, 46, 55, 57, 59, 61, 62, 64, 65, 71, 72, 75, 76, 87, 88, 99, 100, 101, 103, 104, 113, 114, 120, 122, 124, 125, 127, 128, 133, 134], #[0, 2, 4, 0, 70449117369341447372509292849352671284, 47852230665967775574171455276596592676, 0, 0, 0, 0, 0, 2048, 4722366482869645217792, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252127805285976310377871579283456, 144185556820033536, 0, 0, 0, 0, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 4724672325878858907648, 47852207848256971466042228335938895872, 0, 70449083776600541324430153186717728768, 47852207848256971466042228335938895872, 0, 0, 0, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 33177561930474591637838667160275468156930, 22118374620316394425225778112714374119426, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32667138378191707928964465558011275902976, 21778092252127805285976310377871579283456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 633825300114114700748351602688, 22118374620316084864658093006546953830400, 47852230665967775532666281110750101504, 0, 70449117369341447311980913857493204992, 47852230665967775532666281110750101504, 0, 0, 0, 0, 0, 0, 0, 0, 32667138378191243701449733496427723620352, 21778092252127495800966488997618482413568, 0, 0, 0, 0, 0, 70449083776600541263901774194858262528, 0, 47852207848256971424537054170092404736, 0, 70449083776600541263901774194858262528, 47852207848256971424537054170092404736, 0, 33177561930474127296987139509820430745600, 22118374620316084864658093006546953830400, 0, 0, 0, 0, 32667138378191243701449733496427723620352, 21778092252127495800966488997618482413568, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[63]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness063
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 63).take 1

theorem originalWitnessesChecked063To064 :
    (originalWitnessWindow063To064).all originalWitnessChecker = true :=
  OriginalBitwiseWitness063.archivedCoordinatePassed

#print axioms originalWitnessesChecked063To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[5, 13, 18, 36, 37, 38], [1, 3, 11, 12, 14, 15, 19, 23, 26, 43, 45, 47, 55, 56, 59, 61, 63, 71, 72, 75, 76, 77, 87, 89, 93, 94, 95, 99, 100, 102, 113, 116, 120, 121, 123, 127, 128, 129, 133, 135, 136, 137, 138], #[0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2048, 4096, 0, 18889754166252846202880, 21260773419359473813512, 0, 0, 0, 18898977679029337341960, 0, 0, 0, 21250973437034451978240, 0, 0, 18889754166252846202880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 348544848143094027261922463606690885402624, 0, 0, 0, 0, 0, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 170141184094294871856188771078691094656, 174567512687878916234658226826108093858048, 680564779477299895184554735202673361920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54446102936197936766178816147674145751040, 0, 43556890656633323068667260368373294301184, 0, 0, 0, 87113615159845163245472924641975355834368, 174227230319690326490945849283950711668736, 348544848143094027261839453258359192420352, 0, 0, 0, 170141184094294871856188771078691094656, 174567512687878916234658226826108093858048, 0, 680564779477299895184554735202673361920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54446102936197936766178816147674145751040, 0, 0, 43556890656633323068667260368373294301184, 0, 0, 0, 87113615159845163245472924641975355834368, 174227230319690326490945849283950711668736, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 170141184094294871856188771078691094656, 174567512687878916234658226826108093858048, 680564779477299895184554735202673361920, 0, 0, 0, 54446102936197936766178816147674145751040, 0, 43556890656633323068667260368373294301184, 87113615159845163245472924641975355834368, 174227230319690326490945849283950711668736, 348544848143094027261839453258359192420352]⟩

theorem originalAddress : certificate.witnesses[64]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness064
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 64).take 1

theorem originalWitnessesChecked064To065 :
    (originalWitnessWindow064To065).all originalWitnessChecker = true :=
  OriginalBitwiseWitness064.archivedCoordinatePassed

#print axioms originalWitnessesChecked064To065

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[13, 14, 17, 19, 24, 25], [1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 43, 45, 46, 47, 51, 54, 55, 56, 57, 59, 61, 62, 67, 68, 69, 71, 73, 75, 76, 77, 78, 79, 80, 87, 89, 90, 92, 93, 94, 96, 97], #[0, 2, 4, 9751157882113768049921230734, 0, 0, 0, 128, 158456929786586387681028079872, 590295810358705652224, 8667695895215764522554886016, 2048, 72057594037932032, 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 144185556820033536, 9748777809406401748733526016, 0, 0, 0, 8665580275031438921499148288, 0, 0, 8665580275031438921499148288, 36028797018963968, 72057594037927936, 144115188075855872, 0, 576460752303423488, 0, 178263365954548507774040408064, 4611686018427387904, 0, 0, 0, 0, 147573952589676412928, 158456325323676580366440726528, 590295810358705651712, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 1020031160299843366158722, 178264045975322041002951180546, 9751157882113548147595675522, 906694364710971881030016, 158456929786586387681028079872, 8667695895215764522554886016, 0, 0, 0, 0, 0, 0, 9748777809406181846407970816, 0, 9748777809406181846407970816, 8665580275031438921499148288, 0, 8665580275031438921499148288, 267395048930669840156453765120, 178263365954548507774040408064, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[65]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness065
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 65).take 1

theorem originalWitnessesChecked065To066 :
    (originalWitnessWindow065To066).all originalWitnessChecker = true :=
  OriginalBitwiseWitness065.archivedCoordinatePassed

#print axioms originalWitnessesChecked065To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[12, 13, 19, 25], [1, 2, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 56, 59, 61, 62, 67, 68, 71, 73, 75, 76, 78, 79, 93, 94, 96, 97], #[0, 2, 4, 0, 0, 0, 0, 128, 158456929786586387681028079872, 9007199254741504, 0, 2048, 72057594037932032, 9444732965739290435584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 178263365954548507774040408064, 9449344651757717815296, 0, 0, 0, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 267396068962406600752123347330, 178264045975322041002951180546, 0, 237685394679879581521542119808, 158456929786586387681028079872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[66]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness066
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 66).take 1

theorem originalWitnessesChecked066To067 :
    (originalWitnessWindow066To067).all originalWitnessChecker = true :=
  OriginalBitwiseWitness066.archivedCoordinatePassed

#print axioms originalWitnessesChecked066To067

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[12, 13, 14, 18, 25, 31], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 56, 57, 59, 61, 62, 64, 65, 67, 68, 71, 72, 75, 76, 78, 79, 93, 94, 96, 97, 99, 101, 103, 104, 120, 122, 124, 125], #[0, 2, 4, 0, 70449117369341459916295262971847781044, 47852230665967785609200231374592680484, 0, 128, 158456929786586387681028079872, 9007199254741504, 0, 2048, 4096, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 70368744177664, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 72057594037927936, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 47852207848256981501071004433934974976, 0, 70449083776600553868216123309212827648, 47852207848256981501071004433934974976, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 267396068962406600752123347330, 178264045975322041002951180546, 0, 237685394679879581521542119808, 158456929786586387681028079872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 70449117369341459916295262971847781044, 0, 47852230665967785609200231374592680484, 0, 70449117369341459916295262971847781044, 47852230665967785609200231374592680484, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70449083776600553868216123309212827648, 0, 47852207848256981501071004433934974976, 0, 70449083776600553868216123309212827648, 47852207848256981501071004433934974976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[67]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness067
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 67).take 1

theorem originalWitnessesChecked067To068 :
    (originalWitnessWindow067To068).all originalWitnessChecker = true :=
  OriginalBitwiseWitness067.archivedCoordinatePassed

#print axioms originalWitnessesChecked067To068

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[1, 5, 19, 32], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 59, 62, 63, 64, 66, 71, 73, 99, 102, 103, 105, 120, 123, 124, 126], #[0, 0, 4, 8, 16, 2097184, 85070632295053823242971476047282831424, 0, 0, 0, 0, 2048, 0, 9444732965739290435584, 67125248, 32768, 0, 0, 2359296, 67633152, 3145728, 2097152, 0, 75497472, 0, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 95704415696513942932084456671877791744, 106338239662793269924538285190975324160, 0, 85070591730234615939630628152780259328, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118301348035309222946680748125949263960, 0, 0, 95704461331935551148342910553193185352, 106338290368817279053714345059103539280, 0, 85070632295053823242971476047282831424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 118301291624857512790472381522656624640, 0, 0, 95704415696513942932084456671877791744, 106338239662793269924538285190975324160, 0, 85070591730234615939630628152780259328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[68]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness068
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 68).take 1

theorem originalWitnessesChecked068To069 :
    (originalWitnessWindow068To069).all originalWitnessChecker = true :=
  OriginalBitwiseWitness068.archivedCoordinatePassed

#print axioms originalWitnessesChecked068To069

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[12, 13, 14, 17, 20, 25], [1, 2, 3, 7, 8, 9, 11, 12, 13, 14, 43, 45, 46, 51, 53, 55, 56, 57, 59, 61, 62, 63, 67, 68, 69, 71, 74, 75, 76, 78, 79, 93, 94, 96, 97], #[0, 2, 4, 35434465983339138414606, 0, 0, 0, 128, 158456929786586387681028079872, 512, 0, 2048, 72057594037932032, 144115188075864064, 35417748621522339133440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 70368744177664, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 72057594037927936, 144115188075855872, 0, 576460752303423488, 0, 178263365954548507774040408064, 594907496377133039616, 35434465983339138383872, 0, 0, 0, 147573952589676412928, 158456325323676580366440726528, 590295810358705651712, 0, 35417748621522339102720, 0, 0, 35417748621522339102720, 267396068962406600752123347330, 178264045975322041002951180546, 0, 237685394679879581521542119808, 158456929786586387681028079872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048931246300908757188608, 178263365954548507774040408064, 0, 237684487985514870549661089792, 158456325323676580366440726528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[69]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness069
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 69).take 1

theorem originalWitnessesChecked069To070 :
    (originalWitnessWindow069To070).all originalWitnessChecker = true :=
  OriginalBitwiseWitness069.archivedCoordinatePassed

#print axioms originalWitnessesChecked069To070

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[14, 18, 20, 30, 35, 38], [1, 2, 3, 4, 6, 11, 12, 13, 14, 43, 45, 46, 47, 48, 50, 55, 57, 59, 61, 63, 71, 72, 74, 75, 76, 77, 87, 88, 93, 95, 99, 100, 102, 103, 105, 113, 114, 116, 117, 119, 120, 123, 127, 128, 129, 133, 134, 136, 138], #[0, 2, 540687041982134286, 8, 55296808909910736335045396422837600781528, 0, 44237455436110622963851816370213362861128, 0, 0, 0, 0, 2048, 4722366482869645217792, 540431955284490240, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 540687041982103552, 43556890656633323068667261635010689499136, 54446102936197936766178817704582610681856, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 540431955284459520, 0, 540431955284459520, 0, 576460752303423488, 0, 4724672325878858907648, 0, 9223372036854775808, 0, 0, 0, 0, 0, 0, 0, 2361183241434822606848, 4722366482869645213696, 0, 18889465931478580854784, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 0, 0, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 0, 680564779477299895184554735202673361920, 55296808909910736335045394865929135850624, 0, 44237455436110622963851815103575967663104, 0, 0, 0, 0, 0, 0, 0, 10889046126065140583027442803418316406784, 21778092252130281166054885606836632813568, 0, 43556890656633323068667260368373294301184, 54446102936197936766178816147674145751040, 0, 43556890656633323068667260368373294301184, 435679730950871749161278838813299033767936, 0, 0, 348544848143094027261839453258359192420352, 0, 0, 0, 170141184094294871856188771078691094656, 22118374620318870909767263148994015002880, 349225412922571327157024007993561865782272, 0, 0, 0, 32667138378195421749082328410254949220352, 21778092252130281166054885606836632813568, 0, 435679730950871749161278838813299033767936, 0, 348544848143094027261839453258359192420352]⟩

theorem originalAddress : certificate.witnesses[70]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness070
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 70).take 1

theorem originalWitnessesChecked070To071 :
    (originalWitnessWindow070To071).all originalWitnessChecker = true :=
  OriginalBitwiseWitness070.archivedCoordinatePassed

#print axioms originalWitnessesChecked070To071

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[13, 20, 30, 37], [1, 3, 4, 6, 11, 12, 14, 43, 45, 47, 48, 50, 55, 56, 59, 61, 63, 71, 74, 75, 76, 93, 94, 99, 100, 102, 103, 105, 113, 116, 117, 119, 120, 121, 127, 128, 136, 137], #[0, 2, 0, 8, 55296808909910736335045396422837600781528, 0, 44237455436110622963851816370213362861128, 0, 0, 0, 0, 2048, 72057594037932032, 0, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 43556890656633323068667261635010689499136, 54446102936197936766178817704582610681856, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 174227230319690326490948155126959925362688, 0, 18898689303515435630592, 0, 0, 0, 0, 0, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 261851269031818374351990222542923657904514, 174567512687878916234660532669117307552002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 261340845479535489736421656229687584620544, 174227230319690326490948155126959925362688, 0, 0, 0, 0, 170141184094294871856188771078691094656, 174567512687878916234658226826108093858048, 0, 44237455436110622963851815103575967663104, 55296808909910736335045394865929135850624, 0, 44237455436110622963851815103575967663104, 0, 0, 0, 0, 0, 0, 0, 54446102936197936766178816147674145751040, 0, 0, 43556890656633323068667260368373294301184, 54446102936197936766178816147674145751040, 0, 43556890656633323068667260368373294301184, 261340845479535489736418773925926067503104, 174227230319690326490945849283950711668736, 0, 0, 0, 0, 0, 261851269031818374351987340239162140787072, 174567512687878916234658226826108093858048, 0, 0, 0, 0, 0, 0, 0, 261340845479535489736418773925926067503104, 174227230319690326490945849283950711668736, 0]⟩

theorem originalAddress : certificate.witnesses[71]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness071
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 71).take 1

theorem originalWitnessesChecked071To072 :
    (originalWitnessWindow071To072).all originalWitnessChecker = true :=
  OriginalBitwiseWitness071.archivedCoordinatePassed

#print axioms originalWitnessesChecked071To072

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[9, 15, 29, 34], [2, 3, 4, 5, 11, 13, 14, 27, 30, 31, 39, 41, 43, 46, 47, 48, 49, 55, 58, 75, 77, 81, 83, 99, 101, 102, 103, 104, 106, 109, 113, 115, 117, 118, 127, 129, 130, 132], #[0, 0, 4, 8, 550417059745597776704295863299604532, 373868191525311697384055995059142692, 0, 0, 0, 0, 0, 2048, 0, 2199023263744, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 5444523712068990938501632732769386758144, 0, 0, 0, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 0, 373845373814507589254829054401445888, 288371113640067072, 550383467004691728625156200664662016, 373845373814507589254829054401445888, 0, 0, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7656360532669398316229663420140847366232, 0, 6125088491546289624760367853342885412936, 0, 0, 0, 6805654558956600258520359220172325650432, 0, 5444523712068990938501632732769386758144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10775030101939949912721977245712, 0, 373868191525311697383985626314965024, 6125088491546279802238083484478693441600, 550417059745597776704216698462404656, 373868191525311697383985626314965024, 0, 6805654558956588169262163073878296887296, 0, 0, 5444523712068981267095075815733841625088, 0, 0, 0, 550383467004691728625077035827462144, 0, 373845373814507589254758685657268224, 0, 550383467004691728625077035827462144, 373845373814507589254758685657268224, 0, 0, 0, 0, 0, 0, 0, 0, 7656360532669386038076807959061010055248, 0, 6125088491546279802238083484478693441600, 6805654558956588169262163073878296887296, 0, 5444523712068981267095075815733841625088, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[72]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness072
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 72).take 1

theorem originalWitnessesChecked072To073 :
    (originalWitnessWindow072To073).all originalWitnessChecker = true :=
  OriginalBitwiseWitness072.archivedCoordinatePassed

#print axioms originalWitnessesChecked072To073

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[17, 24, 29, 37], [1, 2, 3, 4, 5, 7, 9, 10, 43, 46, 47, 48, 49, 51, 54, 59, 61, 62, 67, 69, 75, 76, 77, 78, 80, 87, 89, 90, 92, 93, 94, 99, 100, 101, 103, 104, 113, 115, 117, 118, 120, 121, 127, 128, 136, 137], #[0, 611097949611908865710064635586586733445210, 4, 9751157882104690481922311562, 550417059745597776704295863299604532, 373868191525311697384055995059142692, 0, 128, 0, 590295810358705652224, 8667695895206757323300144512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589254829054401445888, 9748777809397324180734607360, 550383467004691728625156200664662016, 373845373814507589254829054401445888, 0, 8665580275022431722244407296, 0, 0, 8665580275022431722244407296, 0, 0, 0, 0, 576460752303423488, 0, 609906961270007478513105863651775416893440, 594907496377133039616, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 264452523040700131966986, 611075352725205492038266297749013977366602, 9751157882102429886015603978, 8667695895204505523486459136, 0, 8667695895204505523486459136, 0, 0, 0, 0, 0, 0, 9748777809395063584827899904, 0, 9748777809395063584827899904, 8665580275020179922430722048, 0, 8665580275020179922430722048, 609884364394079134943247475726924638060544, 609884364394079134943247475726924638060544, 0, 0, 0, 0, 10775030101939949912721977245712, 611097949611839540803400025574693878628432, 373868191525311697383985626314965024, 0, 550417059745597776704216698462404656, 373868191525311697383985626314965024, 0, 0, 0, 0, 0, 0, 0, 0, 550383467004691728625077035827462144, 0, 373845373814507589254758685657268224, 0, 550383467004691728625077035827462144, 373845373814507589254758685657268224, 0, 609906961269938153870893776680582694043648, 609906961269938153870893776680582694043648, 0, 0, 0, 0, 0, 611075352725136167131602264197873425973312, 611075352725136167131602264197873425973312, 0, 0, 0, 0, 0, 0, 0, 609884364394009810301035965216484218634240, 609884364394009810301035965216484218634240, 0]⟩

theorem originalAddress : certificate.witnesses[73]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness073
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 73).take 1

theorem originalWitnessesChecked073To074 :
    (originalWitnessWindow073To074).all originalWitnessChecker = true :=
  OriginalBitwiseWitness073.archivedCoordinatePassed

#print axioms originalWitnessesChecked073To074

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[14, 18, 20, 25, 35, 36], [1, 2, 3, 7, 8, 11, 12, 13, 14, 43, 45, 46, 47, 55, 57, 59, 61, 63, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 87, 88, 89, 93, 94, 96, 97, 99, 100, 102, 113, 114, 116, 127, 128, 129, 133, 134, 135], #[0, 2, 540687041982134286, 8, 0, 0, 0, 261851269031818374351990222542923657904514, 174567512687878916234660532669117307552002, 0, 0, 2048, 4722366482869645217792, 540431955284490240, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 21778092252130281166054885642021004902400, 540687041982103552, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 0, 0, 0, 540431955284459520, 0, 540431955284459520, 0, 576460752303423488, 0, 2305843009213693952, 0, 18898689303515435630592, 0, 0, 0, 261340845479535489736421656229687584620544, 174227230319690326490948155126959925362688, 0, 0, 2361183241434822606848, 4722366482869645213696, 0, 18889465931478580854784, 170141184094294871856188771078691094656, 340282368188589743712377542157382189312, 44237455436110622963851815103575967663104, 261851269031818374351987340239162140787072, 174567512687878916234658226826108093858048, 0, 0, 0, 0, 0, 0, 0, 10889046126065140583027442803418316406784, 21778092252130281166054885606836632813568, 43556890656633323068667260368373294301184, 0, 0, 0, 261340845479535489736418773925926067503104, 174227230319690326490945849283950711668736, 0, 261340845479535489736418773925926067503104, 174227230319690326490945849283950711668736, 0, 11059187310159435454883631583293100523648, 22118374620318870909767263184178387091712, 0, 44237455436110622963851816370213362861056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889046126065140583027442812214409428992, 21778092252130281166054885642021004902400, 0, 43556890656633323068667261635010689499136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11059187310159435454883631574497007501440, 22118374620318870909767263148994015002880, 44237455436110622963851815103575967663104, 0, 0, 0, 10889046126065140583027442803418316406784, 21778092252130281166054885606836632813568, 43556890656633323068667260368373294301184, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[74]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness074
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 74).take 1

theorem originalWitnessesChecked074To075 :
    (originalWitnessWindow074To075).all originalWitnessChecker = true :=
  OriginalBitwiseWitness074.archivedCoordinatePassed

#print axioms originalWitnessesChecked074To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[14, 17, 20, 24], [2, 3, 7, 9, 10, 11, 13, 14, 43, 46, 47, 51, 54, 55, 57, 59, 62, 63, 67, 69, 71, 74, 75, 77, 78, 80, 87, 89, 90, 92], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 4952969082979150127280686080, 2048, 0, 144115188075864064, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 5570730176802366373043896320, 0, 0, 0, 6189700196447167572818788352, 0, 0, 4951760157159535498105978880, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 0, 594907496377133039616, 18898689303515435630592, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 6965112772934512850489050248, 0, 5572090218349432830865441800, 6191211353721685859287172224, 0, 4952969082979150127280686080, 0, 0, 0, 0, 0, 0, 6963412721000679778212118528, 0, 5570730176802366373043896320, 6189700196447167572818788352, 0, 4951760157159535498105978880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[75]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness075
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 75).take 1

theorem originalWitnessesChecked075To076 :
    (originalWitnessWindow075To076).all originalWitnessChecker = true :=
  OriginalBitwiseWitness075.archivedCoordinatePassed

#print axioms originalWitnessesChecked075To076

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness076
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 39 := ⟨[2, 4, 14, 20, 29, 36], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 46, 47, 48, 49, 55, 57, 59, 63, 71, 74, 75, 77, 87, 89, 99, 101, 102, 103, 104, 113, 115, 116, 117, 118, 127, 129, 133, 135], #[0, 0, 4, 8, 16, 332327281355832619896938662274793504, 4194368, 0, 0, 0, 0, 2048, 0, 8192, 18889754166252846202880, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 43556890656633323068667549865386841210880, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 21260773419359473813512, 0, 0, 0, 18898977679029337341960, 0, 0, 0, 0, 0, 0, 0, 21250973437034451978240, 0, 0, 18889754166252846202880, 55296808909910736335045720682010771475672, 0, 44237455436110622963852104600589514589256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54446102936197936766179141963755781357568, 0, 43556890656633323068667549865386841210880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 176548868220286079320239868240461840, 0, 373868191525311697384055995059142688, 44237455436110621603810557534131693027392, 498490922033748929845407993412190256, 332327281355832619896938662274793504, 0, 0, 0, 0, 0, 0, 0, 0, 176538093190184139370327146263216128, 0, 373845373814507589254829054401445888, 43556890656633323068667549865386841210880, 498460498419343452339772072535261184, 332306998946228968226514715023507456, 0, 0, 0, 0, 0, 0, 0, 0, 55296808909910734634993786848938494525520, 0, 44237455436110621603810557534131693027392, 0, 0, 0, 54446102936197936766179141963755781357568, 0, 43556890656633323068667549865386841210880, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[76]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness076
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149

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
    List (BaseCocycleCoordinateWitness 13 139 39) :=
  (certificate.witnesses.toList.drop 76).take 1

theorem originalWitnessesChecked076To077 :
    (originalWitnessWindow076To077).all originalWitnessChecker = true :=
  OriginalBitwiseWitness076.archivedCoordinatePassed

#print axioms originalWitnessesChecked076To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial149
