module

public import R865MarkedCore160Part004
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[5, 11, 17, 18, 27, 29], [1, 2, 7, 8, 9, 11, 12, 13, 23, 26, 35, 37, 39, 41, 42, 47, 49, 51, 52, 55, 57, 58, 63, 64, 65, 67, 68, 89, 90, 92, 93, 104, 105, 107, 108, 110, 111, 113, 114], #[0, 2, 4, 0, 0, 0, 0, 128, 18446744073709551872, 9903520314283042199192994304, 0, 2048, 4096, 590304817695399354368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 738205286240297691140, 0, 0, 590593052469664686084, 0, 0, 0, 0, 0, 0, 0, 0, 737881022119249192960, 0, 590304817695399354368, 0, 549755813888, 0, 4505798650626048, 365083372865730068198398523080704, 0, 0, 0, 0, 486777830487640090878421472641024, 0, 324518553658426727346105973997568, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 144115188075855872, 23365335863406761510105757052305408, 0, 0, 0, 0, 9223372036854775808, 18446744073709551616, 20769187434139347407610132735983616, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16712190530352633711138177668, 11141460353568422474092118532, 0, 14855280471424563298789491328, 9903520314283042199192994304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 547625059298595102154661273010176, 365083372865730068198398523080704, 0, 486777830487640090878421472641024, 324518553658426727346105973997568, 0, 35048003795110132897671410647826432, 23365335863406761510105757052305408, 0, 31153781151209011888043162249199616, 20769187434139347407610132735983616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011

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
    ((certificate.witnesses.toList.drop 11).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 11).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness011

def originalWitnessWindow011To012 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[15, 24, 30, 33], [2, 3, 4, 5, 6, 7, 10, 23, 26, 27, 28, 30, 55, 58, 59, 60, 61, 63, 66, 71, 72, 73, 74, 76, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 98, 99, 110, 112, 113, 115, 116, 117, 122, 123], #[0, 0, 4, 8, 16, 2305843009213693984, 314396270963529500824961088, 58413367512167778364862149949392008, 0, 0, 46730694009734230157056462288847880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 2594073385365405696, 46730671726813523020211514104610816, 3458764513820540928, 2305843009213693952, 0, 58413339658516894443805964719095808, 0, 0, 46730671726813523020211514104610816, 0, 0, 0, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 5570730176784211237046059136, 12129211256334681235112306236448571904, 46730694009734229580595709985424384, 58413367512167777752372600627004544, 0, 46730694009734229580595709985424384, 0, 0, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012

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
    ((certificate.witnesses.toList.drop 12).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 12).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness012

def originalWitnessWindow012To013 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[6, 11, 17, 18, 28, 30], [1, 3, 7, 8, 10, 11, 12, 14, 23, 27, 35, 38, 39, 41, 43, 47, 50, 51, 52, 55, 57, 59, 63, 64, 66, 67, 68, 89, 91, 92, 94, 104, 106, 107, 109, 110, 112, 113, 115], #[0, 2, 0, 8, 0, 0, 0, 128, 18446744073709551872, 0, 19807040628566084398385988608, 2048, 4096, 0, 1180609635390798708736, 0, 0, 0, 0, 0, 0, 0, 0, 1328798338709962377224, 0, 0, 0, 1181186104939329372168, 0, 0, 0, 0, 0, 0, 0, 1328185839814648547328, 0, 0, 1180609635390798708736, 549755813888, 0, 4505798650626048, 0, 730166745731460136396797046161408, 0, 0, 0, 811296384146066818224527446638592, 0, 0, 649037107316853454692211947995136, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 144115188075855872, 0, 46730671726813523020211514104610816, 0, 0, 0, 9223372036854775808, 18446744073709551616, 0, 41538374868278694815220265471967232, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27853650883921056185230296200, 0, 22282920707136844948184237064, 24758800785707605497982485632, 0, 19807040628566084398385988608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 912708432164325170353059796090880, 0, 730166745731460136396797046161408, 811296384146066818224527446638592, 0, 649037107316853454692211947995136, 58413339658516894407777167700131840, 0, 46730671726813523020211514104610816, 51922968585348359295653294985183232, 0, 41538374868278694815220265471967232, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness013
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013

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
    ((certificate.witnesses.toList.drop 13).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 13).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness013

def originalWitnessWindow013To014 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[15, 16, 17, 24, 25, 26], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 26, 27, 28, 30, 31, 33, 34, 55, 57, 58, 59, 60, 61, 62, 63, 64, 71, 73, 74, 76, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 98, 99, 100, 101, 102, 103], #[0, 81778714517034912034249642879223694, 4, 8, 16, 2305843009213693984, 64, 5570730176784211237046059136, 81778714517034910989414529329268608, 12129211256334681235112306236448571904, 24258422512669362470224612472897143808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245212870648479104356158013440, 39299533870441187603120128, 392995338704411876031201280, 0, 314396270963529500824961024, 6064605622596610440771941879030743040, 0, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 81778675521923674544770983556808704, 2594073385365405696, 5188146770730811392, 1152921504606846976, 2305843009213693952, 4611686018427387904, 81778675521923673499935870006853632, 81778675521923673499935870006853632, 0, 0, 0, 0, 0, 0, 442119756042463360509837400, 0, 353695804833970688428081224, 392995338704411876031201360, 0, 314396270963529500824961088, 0, 0, 0, 0, 0, 0, 442119756042463360509837312, 0, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 6064605628177165501023763412952318080, 12129211256354331002047526830250131968, 24258422512708662004095053660500263936, 6064605628167340617556153116076802176, 12129211256334681235112306236448571904, 24258422512669362470224612472897143808, 0, 0, 0, 6064605622606435324239552175906258944, 12129211245212870648479104356158013440, 24258422490425741296958208712316026880, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness014
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014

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
    ((certificate.witnesses.toList.drop 14).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 14).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness014

def originalWitnessWindow014To015 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 14).take 1

theorem originalWitnessesChecked014To015 :
    (originalWitnessWindow014To015).all originalWitnessChecker = true :=
  OriginalBitwiseWitness014.archivedCoordinatePassed

#print axioms originalWitnessesChecked014To015

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 13, 18, 30], [1, 3, 7, 8, 10, 11, 12, 14, 39, 41, 43, 47, 48, 51, 54, 55, 57, 59, 63, 66, 67, 68, 89, 91, 92, 94, 110, 112, 113, 115], #[0, 2, 0, 8, 0, 0, 0, 128, 281474976710912, 0, 41538394675319323381304663857955840, 2048, 295147905179352829952, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 0, 18023194602504192, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 295292020367428681728, 0, 46730671726813523020211514104610816, 0, 0, 0, 51922968585348359295653294985183232, 0, 0, 41538374868278694815220265471967232, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413367512167778364862149949392008, 0, 46730694009734230157056462288847880, 51922993344149145003258792967668864, 0, 41538394675319323381304663857955840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516894443805964719095808, 0, 46730671726813523020211514104610816, 51922968585348359295653294985183232, 0, 41538374868278694815220265471967232, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[15]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness015
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015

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
    ((certificate.witnesses.toList.drop 15).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 15).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness015

def originalWitnessWindow015To016 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 15).take 1

theorem originalWitnessesChecked015To016 :
    (originalWitnessWindow015To016).all originalWitnessChecker = true :=
  OriginalBitwiseWitness015.archivedCoordinatePassed

#print axioms originalWitnessesChecked015To016

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 12, 16, 18, 23, 30, 33, 34], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 23, 26, 27, 28, 29, 39, 41, 42, 47, 48, 51, 53, 55, 57, 59, 60, 62, 63, 66, 67, 68, 71, 72, 73, 74, 75, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 98, 99, 100, 110, 112, 113, 115, 116, 117, 118, 122, 123, 124], #[0, 2, 4, 8, 16, 157198135481764750412480544, 4611686018427387968, 128, 281474976710912, 0, 41538394675319323381304663857955840, 2048, 295147905179352829952, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 19649766935220593801560064, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 9011597301252096, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 295292020367428681728, 0, 576460752303423488, 5764607523034234880, 0, 4611686018427387904, 51922968585348359295653294985183232, 0, 0, 41538374868278694815220265471967232, 442721857769029238784, 295147905179352825856, 0, 0, 9824883467610296875515904, 19649766935220593801560064, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 19649766935220593801560064, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 5570730176784211237046059136, 12129211256334681235112306236448571904, 22282920707136844948184237056, 51922993344149145003258792967668864, 0, 41538394675319323381304663857955840, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 51922968585348359295653294985183232, 0, 41538374868278694815220265471967232, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752]⟩

theorem originalAddress : certificate.witnesses[16]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness016
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016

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
    ((certificate.witnesses.toList.drop 16).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 16).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness016

def originalWitnessWindow016To017 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[5, 13, 26, 27], [2, 3, 7, 9, 10, 11, 13, 14, 23, 26, 27, 31, 34, 35, 37, 39, 42, 43, 47, 49, 51, 54, 89, 90, 91, 92, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108], #[0, 0, 4, 8, 0, 0, 0, 5570730176784211237046059136, 0, 365094514326083636616474568688128, 21599966362643205695888323165248553984, 2048, 0, 137438961664, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 137506062336, 21267659341452741646753194585719046144, 0, 0, 0, 26584574176767570025656908062845304832, 0, 0, 21267659341414056020525526451994230784, 171798691840, 0, 137438953472, 0, 549755813888, 0, 0, 365083372865730068198398523080704, 18023194602504192, 0, 0, 0, 547625059298595102150263226499072, 0, 365083372865730068194000476569600, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5570730176784211237046059136, 365094514326083636616474568688128, 21599966362643205695888323165248553984, 5570730176784211237046059136, 365094514326083636616474568688128, 21599966362643205695888323165248553984, 0, 0, 0, 26584574176767570025656908062845304832, 0, 21267659341414056020525526451994230784, 26584574176767570025656908062845304832, 0, 21267659341414056020525526451994230784, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017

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
    ((certificate.witnesses.toList.drop 17).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 17).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness017

def originalWitnessWindow017To018 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 10, 11, 18, 20, 30], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 39, 41, 43, 44, 46, 47, 48, 51, 52, 55, 57, 59, 63, 66, 67, 68, 70, 89, 91, 92, 94, 110, 112, 113, 115], #[0, 2, 0, 8, 912736285815209111763954035608792, 0, 730189028652167291326512484074568, 128, 281474976710912, 0, 41538394675319323381304663857955840, 2048, 4096, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 2199023255552, 0, 730166745731460154481564299821056, 912708432164325190707768805294080, 0, 730166745731460154481564299821056, 422212465065984, 281474976710656, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 295292020367428681728, 0, 576460752303423488, 0, 0, 0, 51922968585348359295653294985183232, 0, 0, 41538374868278694815220265471967232, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413367512167778364862149949392008, 0, 46730694009734230157056462288847880, 51922993344149145003258792967668864, 0, 41538394675319323381304663857955840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516894443805964719095808, 0, 46730671726813523020211514104610816, 51922968585348359295653294985183232, 0, 41538374868278694815220265471967232, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018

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
    ((certificate.witnesses.toList.drop 18).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 18).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness018

def originalWitnessWindow018To019 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 23, 27, 32], [2, 3, 4, 5, 6, 7, 9, 15, 19, 23, 26, 28, 29, 39, 42, 43, 44, 46, 47, 49, 71, 72, 73, 74, 75, 77, 79, 83, 84, 86, 87, 89, 90, 91, 92, 93, 95, 97, 104, 105, 107, 108, 116, 118, 119, 121], #[0, 0, 4, 8, 16, 157198135481764750412480544, 70368744177728, 547641771489125454788922167001732, 0, 365094514326083636620872615199236, 0, 0, 0, 0, 0, 30323028140885827505118817073452582024, 0, 0, 0, 24258422512708662004095053660500263944, 0, 0, 0, 265271853625478016295796788, 0, 0, 176847902416985344214040612, 0, 235797203222647125618720816, 157198135481764750412480544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 365083372865730068198398523080704, 79164837199872, 87960930222080, 0, 70368744177664, 547625059298595102155211028824064, 0, 365083372865730068198398523080704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 176847902416985344214040576, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 30323028113032176621197760888222285824, 0, 24258422490425741296958208712316026880, 0, 0, 0, 265271853625478016295796736, 176847902416985344214040576, 0, 235797203222647125618720768, 157198135481764750412480512, 0, 5570730176784211237046059136, 365094514326083636616474568688128, 24258422512669362470224612472897143808, 547641771489125454783974364676736, 365094514326083636616474568688128, 0, 30323028140836703087780765588973945984, 0, 24258422512669362470224612472897143808, 0, 0, 0, 0, 0, 0, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 0, 0, 0, 0, 0, 0, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019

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
    ((certificate.witnesses.toList.drop 19).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 19).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness019

def originalWitnessWindow019To020 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 13, 15, 16, 19, 27], [2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 39, 42, 43, 44, 46, 47, 49, 51, 54, 55, 58, 59, 60, 61, 62, 67, 69, 89, 90, 92, 93, 104, 105, 107, 108], #[0, 0, 4, 8, 16, 2305843009213693984, 64, 547641771489125466100697793571508, 0, 365094514326083645663256242037284, 0, 2048, 0, 590295810358705659904, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 365083372865730077240782149910528, 8796093022208, 87960930222080, 0, 70368744177664, 547625059298595113466986655383552, 0, 365083372865730077240782149910528, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 0, 288230376151711744, 5188146770730811392, 1152921504606846976, 2305843009213693952, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 547641771489125466100697793571508, 365094514326083645663256242037284, 0, 547641771489125466100697793571508, 365094514326083645663256242037284, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 547625059298595113466986655383552, 365083372865730077240782149910528, 0, 547625059298595113466986655383552, 365083372865730077240782149910528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020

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
    ((certificate.witnesses.toList.drop 20).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 20).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness020

def originalWitnessWindow020To021 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[8, 13, 16, 19], [2, 3, 4, 5, 6, 11, 13, 14, 39, 42, 43, 44, 45, 51, 54, 55, 58, 59, 60, 62, 67, 69], #[0, 0, 4, 8, 16, 35184372088864, 4611686018427387968, 0, 0, 0, 0, 2048, 0, 590295810358705659904, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 39582418599936, 18023194602504192, 52776558133248, 35184372088832, 0, 0, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 0, 590584040734857363456, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021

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
    ((certificate.witnesses.toList.drop 21).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 21).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness021

def originalWitnessWindow021To022 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[16, 19, 23, 30, 33, 34], [2, 3, 4, 5, 6, 7, 10, 11, 13, 23, 26, 27, 28, 29, 55, 58, 59, 60, 62, 63, 66, 67, 69, 71, 72, 73, 74, 75, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 98, 99, 100, 110, 112, 113, 115, 116, 117, 118, 122, 123, 124], #[0, 0, 4, 8, 16, 157198135481764750412480544, 4611686018427387968, 58413367512167778364862149949392008, 0, 0, 46730694009734230157056462288847880, 35048020507301404614861381007583924, 0, 23365347004867707680181599063777828, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 19649766935220593801560064, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 23365335863407354111759124971651072, 576460752303423488, 5764607523034234880, 0, 4611686018427387904, 58413339658516894443805964719095808, 0, 0, 46730671726813523020211514104610816, 35048003795110874262227669869395968, 0, 23365335863407354111759124971651072, 0, 9824883467610296875515904, 19649766935220593801560064, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 19649766935220593801560064, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 5570730176784211237046059136, 12129211256334681235112306236448571904, 22282920707136844948184237056, 58413367512167777752372600627004544, 0, 46730694009734229580595709985424384, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752, 0, 0, 0, 6064605622596610440771941879030743040, 12129211245193220881543883762356453376, 24258422490386441763087767524712906752]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022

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
    ((certificate.witnesses.toList.drop 22).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 22).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness022

def originalWitnessWindow022To023 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[15, 24, 30, 31], [2, 3, 4, 5, 6, 7, 10, 15, 18, 23, 27, 28, 30, 55, 58, 59, 60, 61, 63, 66, 71, 72, 73, 74, 76, 77, 78, 83, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 110, 112, 113, 115, 116, 117, 119, 120], #[0, 0, 4, 8, 16, 2305843009213693984, 314396270963529500824961088, 58413367512167778364862149949392008, 0, 0, 46730694009734230157056462288847880, 0, 0, 0, 0, 18193816884531496503071290243202450052, 0, 0, 12129211256354331002047526830250131972, 0, 0, 0, 0, 442119756042463360509837400, 0, 0, 0, 353695804833970688428081224, 392995338704411876031201360, 0, 314396270963529500824961088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 2594073385365405696, 46730671726813523020211514104610816, 3458764513820540928, 2305843009213693952, 0, 58413339658516894443805964719095808, 0, 0, 46730671726813523020211514104610816, 0, 0, 0, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 18193816867819305972718656532064272384, 12129211245212870648479104356158013440, 0, 0, 0, 0, 442119756042463360509837312, 0, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 5570730176784211237046059136, 12129211256334681235112306236448571904, 46730694009734229580595709985424384, 58413367512167777752372600627004544, 0, 46730694009734229580595709985424384, 18193816884502021852668459352525374080, 12129211256334681235112306236448571904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023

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
    ((certificate.witnesses.toList.drop 23).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 23).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness023

def originalWitnessWindow023To024 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[5, 20, 29, 34], [2, 3, 7, 9, 11, 13, 14, 23, 26, 27, 35, 37, 55, 58, 59, 63, 65, 67, 70, 71, 73, 83, 85, 89, 90, 91, 92, 93, 98, 100, 110, 111, 113, 114, 116, 118, 122, 124], #[0, 0, 4, 8, 0, 0, 0, 35048020507300663286333918804968068, 0, 23365347004867115078528231144423940, 0, 2048, 0, 137438961664, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 137506062336, 21267659341452741646753194585719046144, 0, 0, 0, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 23365335863406761510105757052305408, 1181168081469714726912, 0, 0, 0, 35048003795110132933700207666790400, 0, 23365335863406761510105757052305408, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 26999957953352375958561196295657096328, 0, 21599966362681900766848957038263796744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26584574176815927058441493229976158208, 0, 21267659341452741646753194585719046144, 0, 0, 0, 5570730176784211237046059136, 23365347004867114790297854992712192, 21599966362643205695888323165248553984, 35048020507300662962074745634292352, 23365347004867114790297854992712192, 0, 0, 0, 0, 26584574176767570025656908062845304832, 0, 21267659341414056020525526451994230784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35048003795110132609441034496114688, 23365335863406761221875380900593664, 0, 35048003795110132609441034496114688, 23365335863406761221875380900593664, 0, 26999957953304007119860403954413208704, 0, 21599966362643205695888323165248553984, 0, 0, 0, 26584574176767570025656908062845304832, 0, 21267659341414056020525526451994230784]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024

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
    ((certificate.witnesses.toList.drop 24).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 24).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness024

def originalWitnessWindow024To025 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[6, 19, 30, 33], [2, 3, 7, 10, 11, 13, 14, 23, 26, 27, 35, 38, 55, 58, 59, 63, 66, 67, 69, 71, 72, 83, 84, 89, 90, 91, 92, 94, 98, 99, 110, 112, 113, 115, 116, 117, 122, 123], #[0, 0, 4, 8, 0, 0, 0, 58413367512167778364862149949392008, 0, 0, 46730694009734230157056462288847880, 2048, 0, 590295810358705659904, 274877923328, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 10633829670726370823376597292859523072, 275012124672, 0, 0, 0, 0, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 590584040734857363456, 46730671726813523020211514104610816, 0, 0, 0, 58413339658516894443805964719095808, 0, 0, 46730671726813523020211514104610816, 737869762948382064640, 0, 590295810358705651712, 0, 16199974772011425575136717776525197956, 10799983181340950383424478519131898372, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15950744506089556235064895937116635136, 10633829670726370823376597292859523072, 0, 0, 0, 0, 5570730176784211237046059136, 10799983181321602847944161582624276992, 46730694009734229580595709985424384, 58413367512167777752372600627004544, 0, 46730694009734229580595709985424384, 0, 0, 0, 15950744506060542015394144836848189440, 10633829670707028010262763225997115392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 58413339658516893831316415396708352, 0, 46730671726813522443750761801187328, 16199974771982404271916242371788931712, 10799983181321602847944161582624276992, 0, 0, 0, 0, 15950744506060542015394144836848189440, 10633829670707028010262763225997115392, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025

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
    ((certificate.witnesses.toList.drop 25).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 25).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness025

def originalWitnessWindow025To026 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 21, 27, 34], [2, 3, 4, 5, 6, 7, 9, 15, 18, 20, 21, 23, 27, 39, 42, 43, 44, 46, 47, 49, 71, 72, 73, 74, 75, 77, 78, 80, 81, 83, 85, 89, 90, 91, 92, 93, 98, 100, 104, 105, 107, 108, 116, 118, 122, 124], #[0, 0, 4, 8, 16, 157198135481764750412480544, 70368744177728, 547641771489125454788922167001732, 0, 365094514326083636620872615199236, 0, 0, 0, 0, 0, 265271853625478016295796788, 0, 0, 176847902416985344214040612, 0, 235797203222647125618720816, 157198135481764750412480544, 0, 30323028140885827505118817073452582024, 0, 0, 0, 24258422512708662004095053660500263944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 365083372865730068198398523080704, 79164837199872, 87960930222080, 0, 70368744177664, 547625059298595102155211028824064, 0, 365083372865730068198398523080704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 176847902416985344214040576, 24258422490425741296958208712316026880, 235797203222647125618720768, 157198135481764750412480512, 0, 265271853625478016295796736, 176847902416985344214040576, 0, 235797203222647125618720768, 157198135481764750412480512, 0, 30323028113032176621197760888222285824, 0, 24258422490425741296958208712316026880, 0, 0, 0, 5570730176784211237046059136, 365094514326083636616474568688128, 24258422512669362470224612472897143808, 547641771489125454783974364676736, 365094514326083636616474568688128, 0, 0, 0, 0, 30323028140836703087780765588973945984, 0, 24258422512669362470224612472897143808, 0, 0, 0, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 547625059298595102150263226499072, 365083372865730068194000476569600, 0, 0, 0, 0, 0, 0, 0, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 0, 0, 0, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026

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
    ((certificate.witnesses.toList.drop 26).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 26).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness026

def originalWitnessWindow026To027 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[12, 13, 15, 16, 17, 18, 27, 28], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 39, 42, 43, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 89, 90, 91, 92, 93, 94, 104, 105, 106, 107, 108, 109], #[0, 1044835113549955086, 4, 8, 11682673502433696934679781943806096, 23365347004867707680181599063777824, 46730694009735415360363198127555648, 5570730176784211237046059136, 81778708946304734205203292283209472, 365094514326083636616474568688128, 730189028652167273232949137376256, 2048, 2213609288845146222592, 9007199254749184, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 4398046511104, 8796093022208, 0, 0, 0, 182541686432865033956262749929472, 0, 365083372865730068194000476569600, 730166745731460136388000953139200, 2251799813685248, 0, 9007199254740992, 18014398509481984, 36028797018963968, 0, 1044835113549955072, 23365335863407354111759124971651072, 46730671726814708223518249943302144, 11682667931703520150468544897744896, 23365335863407354111759124971651072, 46730671726814708223518249943302144, 81778675521923673499935870006853632, 81778675521923673499935870006853632, 0, 0, 2213609288845146193920, 2213609288845146193920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182547257163041818168049551802496, 365094514326083636620872615199232, 730189028652167273241745230398464, 182547257163041818167499795988608, 365094514326083636616474568688128, 730189028652167273232949137376256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182541686432865033956812505743360, 365083372865730068198398523080704, 730166745731460136396797046161408, 182541686432865033956262749929472, 365083372865730068194000476569600, 730166745731460136388000953139200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027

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
    ((certificate.witnesses.toList.drop 27).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 27).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness027

def originalWitnessWindow027To028 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[8, 9, 10, 24, 26, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 26, 27, 28, 30, 31, 34, 39, 41, 42, 43, 44, 45, 46, 47, 48, 55, 58, 63, 65, 71, 72, 73, 74, 76, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 98, 99, 100, 101, 103, 110, 111, 113, 114, 116, 117, 122, 123], #[0, 1277830800141292728314341397366670, 4, 8, 16, 35184372088864, 64, 5570730176784211237046059136, 1277830800141292728298398478763904, 12152941675570953726402375617825735168, 24258422512669362470224612472897143808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245370068783960869244009447424, 39299533870441187603120128, 392995338704411876031201280, 0, 314396270963529500824961024, 30323028112983052203859709403743649792, 0, 0, 24258422490386441763087767524712906752, 0, 0, 0, 0, 549755813888, 0, 1277791805030055238835682074951680, 39582418599936, 79164837199872, 17592186044416, 35184372088832, 70368744177664, 1277791805030055238819739156348928, 1277791805030055238819739156348928, 0, 0, 0, 0, 0, 0, 18229412513385905231107145661898064516, 0, 0, 12152941675590603493625830985825518084, 0, 0, 0, 0, 18229412513356430580380050650247987840, 0, 12152941675570953726402375617825735168, 0, 0, 0, 0, 0, 88423951208492672081756176, 12129211245370068783960869244009447456, 353695804833970688428081216, 392995338704411876031201360, 0, 314396270963529500824961088, 0, 0, 0, 0, 0, 0, 88423951208492672081756160, 12129211245370068783960869244009447424, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 6064605628177165501023763412952318080, 12129211256354331002047526830250131968, 24258422512708662004095053660500263936, 6064605628167340617556153116076802176, 12152941675570953726402375617825735168, 24258422512669362470224612472897143808, 0, 0, 0, 6064605622606435324239552175906258944, 12129211245370068783960869244009447424, 24258422490425741296958208712316026880, 30323028112983052203859709403743649792, 0, 24258422490386441763087767524712906752, 0, 0, 0, 0, 0, 0, 18229412513385905230782881540925063808, 12152941675590603493337596211627295232, 0, 18229412513356430580380050650247987840, 12152941675570953726402375617825735168, 0, 18193816868055103175941303829481684992, 12129211245370068783960869244009447424, 0, 0, 0, 0, 18193816868055103175941303829481684992, 12129211245370068783960869244009447424, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028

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
    ((certificate.witnesses.toList.drop 28).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 28).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness028

def originalWitnessWindow028To029 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 11, 12, 17, 18, 23, 26, 30], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 23, 26, 27, 28, 29, 31, 34, 39, 41, 42, 43, 44, 46, 51, 52, 53, 55, 57, 59, 63, 64, 66, 67, 68, 71, 72, 74, 75, 83, 84, 86, 87, 89, 91, 92, 94, 98, 100, 101, 103, 110, 112, 113, 115], #[0, 2, 4, 8, 16, 154780283842535492060971040, 70368744177728, 128, 18446744073709551872, 0, 19807040628566084398385988608, 2048, 4096, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 174085318024506601761669120, 11408855402054064613487642935296, 232113757366008802348892160, 154742504910672534899261440, 0, 12676506002282294014986359406592, 0, 0, 10141204801825835211990805512192, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 9011597301252096, 79164837199872, 87960930222080, 0, 70368744177664, 0, 0, 0, 0, 2251799813685248, 4503599627370496, 9007199254740992, 0, 36028797018963968, 0, 144115188075855872, 0, 46730671726813523020211514104610816, 0, 0, 0, 9223372036854775808, 18446744073709551616, 0, 41538374868278694815220265471967232, 442721857769029238784, 295147905179352825856, 0, 0, 261191728984278642827722804, 174127819322852428568592420, 0, 232170425763803238091456560, 154780283842535492060971040, 0, 0, 0, 0, 0, 0, 0, 261127977036759902617337856, 174085318024506601761669120, 0, 232113757366008802348892160, 154742504910672534899261440, 0, 27853650883921056185230296200, 0, 22282920707136844948184237064, 24758800785707605497982485632, 0, 19807040628566084398385988608, 0, 0, 0, 14261069252567580766857372631040, 0, 11408855402054064613487642935296, 12676506002282294014986359406592, 0, 10141204801825835211990805512192, 0, 0, 0, 0, 0, 0, 58413339658516894407777167700131840, 0, 46730671726813523020211514104610816, 51922968585348359295653294985183232, 0, 41538374868278694815220265471967232, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029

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
    ((certificate.witnesses.toList.drop 29).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 29).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness029

def originalWitnessWindow029To030 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[11, 15, 17, 19, 24, 28, 33], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 23, 26, 27, 28, 30, 39, 41, 43, 47, 50, 51, 52, 55, 57, 58, 60, 61, 63, 64, 67, 69, 71, 72, 73, 74, 76, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 98, 99, 104, 106, 107, 109, 116, 117, 122, 123], #[0, 2, 4, 8, 16, 2305843009213693984, 314396270963529500824961088, 128, 18446744073709551872, 0, 649056914357482020776610333983744, 2048, 4503599627374592, 590295810358705659904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 0, 0, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 0, 730166745731460136396797046161408, 0, 0, 0, 811296384146066818224527446638592, 0, 0, 649037107316853454692211947995136, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 288230376151711744, 0, 3458764513820540928, 2305843009213693952, 0, 27670116110564327424, 18446744073709551616, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 0, 0, 0, 0, 0, 0, 9824883467610296875515904, 12129211245212870648479104356158013440, 353695804833970688428081152, 392995338704411876031201280, 0, 314396270963529500824961024, 5570730176784211237046059136, 12129211256334681235112306236448571904, 730189028652167273232949137376256, 811321142946852525830025429124224, 0, 649056914357482020776610333983744, 0, 0, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0, 912708432164325170344263703068672, 0, 730166745731460136388000953139200, 811296384146066818224527446638592, 0, 649037107316853454692211947995136, 0, 0, 0, 0, 0, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0, 0, 0, 0, 18193816867789831322315825641387196416, 12129211245193220881543883762356453376, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030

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
    ((certificate.witnesses.toList.drop 30).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 30).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness030

def originalWitnessWindow030To031 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 13, 17, 18, 20, 26], [1, 3, 7, 8, 10, 11, 12, 14, 23, 27, 31, 34, 39, 41, 43, 47, 48, 51, 54, 55, 57, 59, 63, 64, 67, 68, 70, 89, 91, 92, 94, 98, 100, 101, 103], #[0, 2, 0, 8, 0, 0, 0, 128, 256, 0, 42197572987438002671208866611463168, 2048, 295147905179352829952, 0, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 59340337013584671115982616882316424, 0, 0, 0, 47472269610867744358066746977944584, 0, 0, 0, 52746966234297494115498306773714048, 0, 0, 42197572987438002671208866611463168, 0, 0, 0, 0, 549755813888, 0, 283673999966208, 0, 18023194602504192, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 144115188075855872, 0, 1181168081469714726912, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59340337013584671115982616882316424, 0, 47472269610867744358066746977944584, 52746966234297494115498306773714048, 0, 42197572987438002671208866611463168, 0, 0, 0, 59340337013584671115982616882316424, 0, 47472269610867744358066746977944584, 52746966234297494115498306773714048, 0, 42197572987438002671208866611463168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[31]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness031
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031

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
    ((certificate.witnesses.toList.drop 31).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 31).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness031

def originalWitnessWindow031To032 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 11, 17, 19, 23, 26], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 23, 26, 27, 28, 29, 31, 34, 39, 41, 43, 44, 46, 51, 52, 55, 57, 58, 63, 64, 67, 69, 71, 72, 74, 75, 83, 84, 86, 87, 89, 91, 92, 94, 98, 100, 101, 103], #[0, 2, 4, 8, 16, 154780283842535492060971040, 70368744177728, 128, 18446744073709551872, 0, 10161011842454401296389191500800, 2048, 4503599627374592, 590295810358705659904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 174085318024506601761669120, 11408855402054064613487642935296, 232113757366008802348892160, 154742504910672534899261440, 0, 12676506002282294014986359406592, 0, 0, 10141204801825835211990805512192, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 0, 79164837199872, 87960930222080, 0, 70368744177664, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 18590859261785407488, 590584040734857363456, 0, 0, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 261191728984278642827722804, 174127819322852428568592420, 0, 232170425763803238091456560, 154780283842535492060971040, 0, 0, 0, 0, 0, 0, 0, 261127977036759902617337856, 174085318024506601761669120, 0, 232113757366008802348892160, 154742504910672534899261440, 0, 14288922903451501823042611315848, 0, 11431138322761201458435827172360, 12701264803068001620484341892224, 0, 10161011842454401296389191500800, 0, 0, 0, 14261069252567580766857381019648, 0, 11408855402054064613487642935296, 12676506002282294014986359406592, 0, 10141204801825835211990805512192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[9, 11, 13, 17, 18, 23, 26, 29], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 23, 26, 27, 28, 29, 31, 34, 39, 41, 43, 44, 46, 51, 52, 54, 55, 57, 58, 63, 64, 65, 67, 68, 71, 72, 74, 75, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 98, 100, 101, 103, 110, 111, 113, 114], #[0, 2, 4, 8, 16, 154780283842535492060971040, 70368744177728, 128, 18446744073709551872, 20769197337659661690652331928977920, 10161011842454401296389191500800, 2048, 4096, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 174085318024506601761669120, 11408855402054064613487642935296, 232113757366008802348892160, 154742504910672534899261440, 0, 12676506002282294014986359406592, 0, 0, 10141204801825835211990805512192, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 0, 8796093022208, 87960930222080, 0, 70368744177664, 0, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 36028797018963968, 0, 144115188075855872, 23365335863406761510105757052305408, 0, 0, 0, 0, 9223372036854775808, 18446744073709551616, 20769187434139347407610132735983616, 0, 442721857769029238784, 295147905179352825856, 0, 0, 261191728984278642827722804, 174127819322852428568592420, 0, 232170425763803238091456560, 154780283842535492060971040, 0, 0, 0, 0, 0, 0, 0, 261127977036759902617337856, 174085318024506601761669120, 0, 232113757366008802348892160, 154742504910672534899261440, 0, 5570730176784211237046059136, 23365347004867114790297854992712192, 11431138322761201458435692954624, 4951760157141521099596497024, 20769197337659661690652331928977920, 10161011842454401296389191500800, 0, 0, 0, 14261069252567580766857238413312, 0, 11408855402054064613487508717568, 12676506002282294014986359406592, 0, 10141204801825835211990805512192, 0, 0, 0, 0, 0, 0, 35048003795110132609441034496114688, 23365335863406761221875380900593664, 0, 31153781151209011888043162249199616, 20769187434139347407610132735983616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[33]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness033
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial160
