module

public import R865MarkedCore146Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness009
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[16, 21, 26, 36], [2, 6, 8, 9, 11, 22, 25, 29, 32, 34, 48, 51, 55, 57, 58, 61, 62, 65, 66, 73, 74, 77, 78, 85, 89, 91, 93, 94, 98, 100, 106, 109, 110, 112, 122, 124], #[0, 0, 4, 0, 0, 0, 64, 0, 144115188075856128, 48422703193487573512, 0, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 396678784561067679809536, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 595018176841597107306496, 0, 396678784561067646255104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 146366987889541120, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 37219195179174188659197320359082721280, 0, 0, 48422703193487573512, 396775629967454621403168, 0, 0, 48422703193487573512, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 595018176841597107306496, 396678784561067646255104, 0, 0, 595018176841597107306496, 396678784561067646255104, 0, 0, 0, 0, 0, 0, 37219195179174188659197320359082721280, 0, 0, 0, 37219195179174188659197320359082721280, 0, 2475880078570760549798248448, 0, 1277554120542512443695896199168, 37228281722623027242181089444459708416, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 0, 0, 37219195178361790508123555577901088768, 37228281722623027242181089444459708416, 0, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219195178361790508123555577901088768, 0, 37219195178361790508123555577901088768]⟩

theorem originalAddress : certificate.witnesses[9]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness009
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness009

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
    ((certificate.witnesses.toList.drop 9).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 9).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness009

def originalWitnessWindow009To010 :
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 9).take 1

theorem originalWitnessesChecked009To010 :
    (originalWitnessWindow009To010).all originalWitnessChecker = true :=
  OriginalBitwiseWitness009.archivedCoordinatePassed

#print axioms originalWitnessesChecked009To010

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness010
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[1, 2, 5, 30, 31, 32], [1, 3, 4, 6, 7, 9, 10, 12, 14, 16, 17, 19, 20, 22, 24, 26, 29, 30, 32, 61, 63, 65, 67, 71, 73, 75, 77, 91, 92, 94, 95, 97, 98, 99, 101, 110, 111, 112, 113, 115, 116, 117, 118], #[0, 2, 0, 8, 131088, 0, 14717814490, 9814672530, 0, 512, 1049600, 0, 4096, 0, 16384, 0, 196608, 131072, 0, 524288, 1048576, 0, 4194304, 0, 9814671360, 0, 166154133298527935023265502707318784, 0, 0, 14717812736, 9814671360, 0, 332309534247882771867110265891848192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 0, 168750286679555533649167960965644320, 0, 5192316665575566875079336972519424, 0, 51923166655762088217731020651266048, 0, 0, 0, 41538533324610733106643462191579136, 0, 83077066649235633312735533348159488, 0, 166154133298527935023265502640209920, 0, 332309534247882771867110261596880896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 168750286679555533649167960965644320, 0, 5192316665575566875079336972519424, 51923166655762088217731020651266048, 0, 41538533324610733106643462191579136, 83077066649235633312735533348159488, 166154133298527935023265502640209920, 0, 332309534247882771867110261596880896, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 168750286679555533649167960965644320, 5192316665575566875079336972519424, 51923166655762088217731020651266048, 0, 41538533324610733106643462191579136, 83077066649235633312735533348159488, 166154133298527935023265502640209920, 332309534247882771867110261596880896, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[10]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness010
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness010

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
    ((certificate.witnesses.toList.drop 10).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 10).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness010

def originalWitnessWindow010To011 :
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 10).take 1

theorem originalWitnessesChecked010To011 :
    (originalWitnessWindow010To011).all originalWitnessChecker = true :=
  OriginalBitwiseWitness010.archivedCoordinatePassed

#print axioms originalWitnessesChecked010To011

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[5, 16, 17, 21], [1, 2, 6, 7, 8, 9, 10, 11, 22, 24, 25, 29, 30, 32, 34, 48, 50, 51, 55, 57, 58, 59, 61, 62, 65, 66, 73, 74, 77, 78], #[0, 2, 4, 0, 0, 0, 64, 1073741952, 144115188075856128, 512, 576460752303424512, 302305241879969311754240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 321120920835153087954944, 0, 0, 0, 1610612736, 1073741824, 0, 453347182355507415351296, 0, 302231454903674473545728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 577586652210266112, 146366987889541120, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 864691128455135232, 576460752303423488, 0, 481798979246195222776324, 321199319497466353551364, 0, 0, 453457862819949672663552, 302305241879969311754240, 0, 0, 0, 0, 0, 0, 481681381252725324382208, 321120920835153087954944, 0, 0, 453347182355507415351296, 302231454903674473545728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 14, 16, 17, 18, 19], [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 48, 50, 51, 52, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72], #[0, 2, 1298076690513792395422201521635332, 8, 9007199254741008, 23365420043331194291793113303482400, 37228687385631695267700920273927670636, 0, 37228687385631695267371876026152913188, 512, 1024, 46730849990186299981722799164098560, 4096, 0, 1064960, 10384633331151355111087558459686912, 20769266662303595665890654978113536, 0, 20769266662303595665890654978048000, 524288, 1048576, 41538533324610733106643462191579136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 1125899906842624, 37219600828991057995192429830140329984, 13510798882111488, 9007199254740992, 0, 37219600828991057995521474077915086848, 0, 37219600828991057995192429830140329984, 864691128455135232, 576460752303423488, 0, 11682710021665147506509759981326340, 11682710021665147506509759981322244, 23365420043331194291793113303547936, 23365420043331194291793113303482400, 46730849990186299981722799164622848, 46730849990186299981722799164098560, 10384633331151355111087558459691008, 10384633331151355111087558459686912, 20769266662303595665890654978113536, 20769266662303595665890654978048000, 41538533324610733106643462192103424, 41538533324610733106643462191579136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[11, 20, 26, 33], [2, 3, 5, 6, 8, 22, 25, 26, 28, 29, 35, 38, 39, 42, 44, 61, 62, 63, 64, 73, 74, 75, 76, 79, 81, 91, 92, 93, 98, 100, 102, 103, 110, 111, 119, 120], #[0, 0, 4, 48422703193487573512, 0, 396775629967454621403168, 64, 0, 17592186044672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 396678784561067679809536, 595018176841597107306496, 0, 396678784561067646255104, 1267650600228229401497240076288, 0, 0, 0, 0, 0, 34359738368, 0, 0, 17867063951360, 4652348691283908405445373919571738624, 0, 0, 21990232555520, 0, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48422703193487573512, 396775629967454621403168, 48422703193487573512, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 0, 0, 595018176841597107306496, 396678784561067646255104, 595018176841597107306496, 396678784561067646255104, 0, 0, 4652348691283908405445373919571738624, 0, 4652348691283908405445373919571738624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 4661435235532451418396918445668040704, 1277554120542512443695896199168, 0, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 4652353761873615597256990565922242560, 4652348691271214684339384579109421056, 0, 0, 0, 0, 0, 0, 4661435235532451418396918445668040704, 4661435235532451418396918445668040704, 0, 0, 0, 0, 0, 0, 0, 4652348691271214684339384579109421056, 4652348691271214684339384579109421056, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[7, 9, 10, 26, 31, 33], [1, 3, 4, 6, 7, 9, 10, 22, 24, 26, 29, 32, 33, 35, 37, 39, 40, 42, 43, 61, 63, 73, 75, 79, 81, 91, 92, 93, 98, 99, 100, 102, 103, 110, 111, 116, 117, 119, 120], #[0, 2, 0, 8, 1099511627792, 0, 64, 8796093022336, 0, 14717814490, 9814672530, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 9814671360, 0, 166154133298452377159539588115464192, 0, 0, 1267650600228229401497240076288, 0, 0, 14717812736, 9814671360, 0, 34359738368, 0, 137438953472, 0, 549755813888, 1099511627776, 0, 13194139533312, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3894230071541367962894567710130184, 0, 2596153381027580179158384615882760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249231199947669121006343642849214464, 0, 166154133298452377159539588115464192, 0, 0, 0, 1993857205487598862657565673551560704, 0, 1329238136992135550378248842011213824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 2596153381027570955786347761106944, 1277554120542512443695896199168, 0, 0, 0, 0, 316912650057057350374175801344, 166154133298414598227676630886645760, 1267650600228229401496703205376, 0, 1993857205484576548108528550858981376, 1329238136989717698739019033905987584, 0, 0, 0, 0, 0, 0, 3894230071541356433679521641660416, 2596153381027570955786347761106944, 0, 0, 0, 0, 249231199947621897341514946329968640, 166154133298414598227676630886645760, 0, 1993857205484576548108528550858981376, 1329238136989717698739019033905987584, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 14).take 1

theorem originalWitnessesChecked014To015 :
    (originalWitnessWindow014To015).all originalWitnessChecker = true :=
  OriginalBitwiseWitness014.archivedCoordinatePassed

#print axioms originalWitnessesChecked014To015

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 7, 9, 11, 19, 26, 29], [1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 24, 29, 32, 33, 35, 37, 38, 39, 40, 42, 44, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 91, 92, 93, 95, 96, 98, 100, 110, 111, 113, 114], #[0, 2, 4, 8, 1099511627792, 0, 64, 0, 17592186044672, 512, 1024, 4796153459164485519360, 4096, 0, 1064960, 5017514388049000169472, 20769266662302415074269937566547968, 0, 0, 524288, 1048576, 4722366482869647310848, 4194304, 0, 8606711808, 0, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 12884901888, 8589934592, 0, 34359738368, 0, 1236950581248, 17867063951360, 1649267441664, 1099511627776, 0, 21990232555520, 0, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 149879795598890110976, 5095913050362265763840, 23365415091569838111907222585933824, 0, 7194230188746727751680, 4796153459164485517312, 147573952589676417024, 5017514388049000169472, 20769266662302415074269937566547968, 0, 7083549724304470441984, 4722366482869647310848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 23365420043329395734245926621937664, 1277554120542512443695896199168, 0, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35048122637353857889087240538161152, 23365415091569238592724827025440768, 0, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 15).take 1

theorem originalWitnessesChecked015To016 :
    (originalWitnessWindow015To016).all originalWitnessChecker = true :=
  OriginalBitwiseWitness015.archivedCoordinatePassed

#print axioms originalWitnessesChecked015To016

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[1, 7, 11, 19, 26, 33], [1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 22, 24, 29, 32, 33, 35, 38, 39, 42, 44, 61, 62, 63, 65, 66, 67, 68, 71, 72, 79, 81, 91, 92, 93, 98, 100, 102, 103, 110, 111, 119, 120], #[0, 2, 4, 8, 131088, 0, 64, 0, 17592186044672, 512, 8589935616, 4796153459164485519360, 4096, 0, 147456, 5017514388049000169472, 196608, 131072, 0, 7083549724304470441984, 0, 4722366482869647310848, 4194304, 0, 8606711808, 0, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 12884901888, 8589934592, 0, 34359738368, 0, 0, 17867063951360, 1329238136992135550378248842011213824, 0, 0, 21990232555520, 0, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2305843009213693952, 5095913050362263633920, 1331824144216601147580673603649142784, 0, 7194230188746725130240, 4796153459164483420160, 7526271582073497059328, 5017514388048998039552, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 0, 0, 0, 0, 1993841993680396123904747163357282304, 0, 1329227995787333724543036318629756928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 1331834290370745269694805381667094528, 1277554120542512443695896199168, 0, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 1993857205484576548108528550858981376, 1329238136989717698739019033905987584, 0, 0, 0, 0, 0, 0, 1997736216321274930077108462667431936, 1331824144214183286718072308444954624, 0, 0, 0, 0, 0, 0, 0, 1993841993677373809355710590420516864, 1329227995784915872903807060280344576, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[7, 10, 26, 34], [1, 6, 7, 9, 10, 22, 24, 29, 32, 33, 35, 37, 42, 43, 45, 61, 65, 79, 83, 91, 93, 94, 98, 100, 102, 105, 110, 112, 119, 121], #[0, 2, 0, 0, 0, 0, 64, 8796093022336, 0, 512, 8589935616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 8606711808, 0, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 12884901888, 8589934592, 0, 34359738368, 0, 8933531975680, 0, 0, 0, 0, 13194139533312, 8796093022208, 0, 2658496556398710455705414232832999424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3329606018250263048856570323961643520, 0, 0, 0, 2663688873064285948793517274967310848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3323115624894173767984731098733084672, 0, 0, 0, 2658496556398710455705414232832999424, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 0, 1277554120542512443695896199168, 2663688873054614505343076909778468864, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 3323115624883897898517971532016254976, 0, 0, 2658496556389039049148462015063261184, 0, 0, 0, 0, 3329606018239987140190479600612016128, 0, 2663688873054614505343076909778468864, 0, 0, 0, 0, 0, 0, 3323115624883897898517971532016254976, 0, 2658496556389039049148462015063261184, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 23, 27, 32], [2, 6, 8, 9, 11, 22, 25, 29, 31, 32, 35, 38, 42, 45, 47, 61, 62, 65, 66, 73, 77, 79, 80, 83, 84, 91, 93, 94, 98, 101, 102, 104, 110, 112, 116, 118], #[0, 0, 4, 0, 0, 0, 64, 0, 2147483904, 48422703193487573512, 0, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 0, 0, 0, 2684354560, 0, 2147483648, 581540417282599604361199860091715584, 0, 0, 34359738368, 0, 0, 25387442212050424058347520, 0, 0, 0, 20282409603651670428345297797120, 0, 0, 38081163318039489642758144, 0, 25387442212050149180440576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48422703193487573512, 25387539057456536155588640, 0, 0, 48422703193487573512, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 0, 0, 581540417282599604361199860091715584, 0, 38081163318039489642758144, 25387442212050149180440576, 0, 0, 38081163318039489642758144, 25387442212050149180440576, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 0, 20292313123965953466146444279808, 590626961543637999026453197189283840, 0, 0, 0, 581540734195051322026269704806465536, 0, 0, 581540417282401264968919330630664192, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 590626961543637999026453197189283840, 0, 590626961543637999026453197189283840, 0, 0, 0, 581540417282401264968919330630664192, 0, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 7, 10, 23], [1, 2, 6, 7, 8, 9, 10, 11, 22, 24, 25, 29, 31, 32, 33, 35, 37, 38, 42, 43, 45, 47, 61, 62, 65, 66, 79, 80, 83, 84], #[0, 2, 4, 0, 0, 0, 64, 8796093022336, 2147483904, 512, 8589935616, 19342886900951099121862656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 8606711808, 2181038080, 0, 0, 0, 2684354560, 0, 2147483648, 12884901888, 8589934592, 0, 34359738368, 0, 8933531975680, 20551738933589708336267264, 0, 0, 0, 13194139533312, 8796093022208, 0, 29014219670927022053392384, 0, 19342813113974804283654144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30827725998342744951491076, 20551817332252021601863684, 0, 0, 29014330351391464310704640, 19342886900951099121862656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30827608400349275053096960, 20551738933589708336267264, 0, 0, 29014219670927022053392384, 19342813113974804283654144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[16, 23, 27, 36], [2, 6, 8, 9, 11, 35, 38, 42, 45, 47, 48, 51, 55, 57, 58, 61, 62, 65, 66, 79, 80, 83, 84, 85, 89, 91, 93, 94, 102, 104, 106, 109, 110, 112, 122, 124], #[0, 0, 4, 0, 0, 0, 64, 0, 144115188075856128, 48422703193487573512, 0, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 25387442212050424058347520, 0, 0, 0, 20282409603651670428345297797120, 0, 0, 38081163318039489642758144, 0, 25387442212050149180440576, 281474976710656, 0, 0, 146366987889541120, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 37219195179174188659197320359082721280, 0, 0, 48422703193487573512, 25387539057456536155588640, 0, 0, 48422703193487573512, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38081163318039489642758144, 25387442212050149180440576, 0, 0, 38081163318039489642758144, 25387442212050149180440576, 37219195179174188659197320359082721280, 0, 0, 0, 37219195179174188659197320359082721280, 0, 2475880078570760549798248448, 0, 20292313123965953466146444279808, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 37219276308000205114805251366906232832, 0, 0, 37219195178361790508123555577901088768, 37228281722623027242181089444459708416, 0, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219195178361790508123555577901088768, 0, 37219195178361790508123555577901088768]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[7, 15, 26, 36], [1, 6, 7, 9, 10, 22, 24, 29, 32, 33, 48, 50, 55, 56, 58, 61, 65, 85, 89, 91, 93, 94, 98, 100, 106, 109, 110, 112, 122, 124], #[0, 2, 0, 0, 0, 0, 64, 72057594037928064, 0, 512, 8589935616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 8606711808, 0, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 12884901888, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 73183493944770560, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 21268296970284940839845399790127939584, 0, 0, 26591780476457793845242112654050329088, 0, 0, 0, 21273489286950516332933502832262251008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26585290083101704564370273428821770240, 0, 0, 0, 21268296970284940839845399790127939584, 0, 2475880078570760549798248448, 0, 1277554120542512443695896199168, 21273489286331546276109094171241873408, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 26585290082444048918211403306653188096, 0, 0, 21268296969665970819914479276526665728, 26591780475800138159883911375248949248, 0, 21273489286331546276109094171241873408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26585290082444048918211403306653188096, 0, 21268296969665970819914479276526665728]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 9, 29, 34], [1, 3, 4, 9, 10, 12, 14, 16, 19, 20, 35, 37, 39, 40, 45, 61, 63, 65, 67, 69, 79, 83, 91, 92, 94, 95, 96, 102, 105, 110, 111, 112, 113, 114, 119, 121], #[0, 2, 0, 8, 1099511627792, 0, 0, 0, 0, 512, 1049600, 0, 4096, 0, 1064960, 0, 20769266662303595665890654978113536, 0, 0, 1572864, 1048576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 0, 1649267441664, 1099511627776, 0, 0, 0, 0, 2658496556418053268819389037116653568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 0, 23365420043331194291793113303482400, 0, 2663688873083628835694433189717084160, 0, 31153899993454950776978213437734912, 0, 20769266662303595665890654978048000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3323115624914725506918285588337524736, 0, 0, 0, 2658496556418053268819353852744564736, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 23365420043331194291793113303482400, 0, 2663688873083628835694433189717084160, 31153899993454950776978213437734912, 20769266662303595665890654978048000, 0, 0, 0, 0, 0, 3323115624914725506918285588337524736, 0, 0, 2658496556418053268819353852744564736, 0, 0, 0, 0, 1298076690513792395422201521635332, 23365420043331194291793113303482400, 2663688873083628835694433189717084160, 31153899993454950776978213437734912, 20769266662303595665890654978048000, 0, 0, 0, 0, 3323115624914725506918285588337524736, 0, 2658496556418053268819353852744564736, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[12, 15, 27, 36], [1, 6, 7, 9, 10, 35, 37, 42, 45, 46, 48, 50, 55, 56, 58, 61, 65, 85, 89, 91, 93, 94, 102, 104, 106, 109, 110, 112, 122, 124], #[0, 2, 0, 0, 0, 0, 64, 72057594037928064, 0, 512, 70368744178688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 70506183131136, 0, 0, 0, 0, 20282409603651670428345297797120, 0, 0, 105553116266496, 70368744177664, 0, 281474976710656, 0, 73183493944770560, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 21268296970284940839845399790127939584, 0, 0, 26591780476457793845242112654050329088, 0, 0, 0, 21273489286950516332933502832262251008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26585290083101704564370273428821770240, 0, 0, 0, 21268296970284940839845399790127939584, 0, 2475880078570760549798248448, 0, 20292313123965953466146444279808, 21273489286331546276109094171241873408, 0, 0, 0, 0, 0, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 26585290082444048918211403306653188096, 0, 0, 21268296969665970819914479276526665728, 26591780475800138159883911375248949248, 0, 21273489286331546276109094171241873408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26585290082444048918211403306653188096, 0, 21268296969665970819914479276526665728]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 22, 27, 31], [2, 3, 5, 6, 8, 22, 25, 26, 29, 31, 35, 38, 39, 41, 42, 61, 62, 63, 64, 73, 75, 79, 80, 81, 82, 91, 92, 93, 98, 99, 102, 104, 110, 111, 116, 117], #[0, 0, 4, 48422703193487573512, 0, 25387539057456536155588640, 64, 0, 2147483904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 581540417282599604361199860091715584, 0, 0, 2684354560, 0, 2147483648, 0, 0, 0, 34359738368, 0, 0, 25387442212050424058347520, 38081163318039489642758144, 0, 25387442212050149180440576, 20282409603651670428345297797120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48422703193487573512, 25387539057456536155588640, 48422703193487573512, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 581540417282599604361199860091715584, 0, 0, 0, 38081163318039489642758144, 25387442212050149180440576, 38081163318039489642758144, 25387442212050149180440576, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 590626961543637999026453197189283840, 20292313123965953466146444279808, 0, 0, 0, 0, 581540734195051322026269704806465536, 581540417282401264968919330630664192, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 590626961543637999026453197189283840, 590626961543637999026453197189283840, 0, 0, 0, 0, 581540417282401264968919330630664192, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[5, 9, 27, 31], [1, 3, 4, 6, 7, 22, 24, 26, 29, 30, 35, 37, 39, 40, 42, 61, 63, 73, 75, 91, 92, 93, 98, 99, 102, 104, 110, 111, 116, 117], #[0, 2, 0, 8, 1099511627792, 0, 64, 1073741952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 0, 166154133298452377159539588115464192, 0, 0, 1610612736, 1073741824, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 0, 1649267441664, 1099511627776, 0, 20282409603651670428345297797120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 253125430019210488969238210563538952, 0, 168750286679479957338697972731346952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249231199947669121006343642853408768, 0, 166154133298452377159539588115464192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 168750286679442169183462978647752704, 20292313123965953466146444279808, 0, 0, 0, 0, 249231199947621897341514946329968640, 166154133298414598227676630886645760, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 253125430019163253775194467971629056, 168750286679442169183462978647752704, 0, 0, 0, 0, 249231199947621897341514946329968640, 166154133298414598227676630886645760, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 9, 23, 29], [1, 2, 3, 4, 9, 10, 11, 12, 14, 16, 19, 20, 35, 37, 38, 39, 40, 45, 47, 61, 62, 63, 65, 66, 67, 69, 79, 80, 83, 84, 91, 92, 95, 96, 110, 111, 113, 114], #[0, 2, 3329606018270814866188822345563507204, 8, 1099511627792, 0, 0, 0, 0, 512, 1049600, 2663688873083628835694468374089173504, 4096, 0, 1064960, 0, 20769266662303595665890654978113536, 0, 0, 1572864, 1048576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 3323115624914725506918320807069351936, 1649267441664, 1099511627776, 0, 0, 0, 0, 2658496556418053268819389037116653568, 0, 2658496556418053268819389037116653568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 3329606018270814866188787126831679492, 23365420043331194291793113303482400, 0, 2663688873083628835694433189717084160, 2663688873083628835694433189717084160, 31153899993454950776978213437734912, 0, 20769266662303595665890654978048000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3323115624914725506918285588337524736, 3323115624914725506918285588337524736, 0, 0, 2658496556418053268819353852744564736, 2658496556418053268819353852744564736, 0, 0, 0, 0, 0, 0, 35048130064996341798302873284874284, 23365420043331194291793113303547944, 0, 0, 31153899993454950776978213437804544, 20769266662303595665890654978113536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35048130064996341798302873284804644, 23365420043331194291793113303482400, 0, 31153899993454950776978213437734912, 20769266662303595665890654978048000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[5, 7, 12, 26, 27, 30], [1, 6, 7, 9, 10, 12, 19, 22, 24, 29, 30, 32, 33, 35, 37, 42, 45, 46, 61, 65, 67, 71, 91, 93, 94, 95, 97, 98, 100, 102, 104, 110, 112, 113, 115], #[0, 2, 0, 0, 0, 0, 64, 1073741952, 0, 512, 1024, 0, 30382205868904521968189197370591285760, 0, 0, 0, 0, 0, 0, 24305833910921413339791284249058345472, 0, 0, 4194304, 0, 16777216, 0, 0, 0, 0, 536870912, 1073741824, 0, 12884901888, 8589934592, 0, 34359738368, 0, 70506183131136, 0, 0, 0, 0, 20282409603651670428345297797120, 0, 0, 105553116266496, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30382205868904521968189197370591285760, 0, 0, 0, 24305833910921413339791284249058345472, 0, 30382205868904521968189197370591285760, 0, 0, 0, 24305833910921413339791284249058345472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 0, 9903520314283042199192993792, 24305833910292618399499230102503292928, 30382205868236427344146624928337100800, 0, 24305833910292618399499230102503292928, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 30382205868236427344146624928337100800, 0, 24305833910292618399499230102503292928, 30382205868236427344146624928337100800, 0, 24305833910292618399499230102503292928, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 9, 10, 26, 27, 29], [1, 3, 4, 6, 7, 12, 16, 22, 24, 26, 27, 29, 35, 37, 39, 40, 42, 43, 61, 63, 67, 69, 91, 92, 93, 95, 96, 98, 100, 102, 104, 110, 111, 113, 114], #[0, 2, 0, 8, 16, 0, 64, 8796093022336, 0, 0, 0, 0, 18229115874027925252698154068084854792, 0, 0, 0, 12152743916044816624300240946551914504, 0, 0, 0, 0, 0, 4194304, 0, 150994944, 0, 201326592, 134217728, 0, 1267650600228229401497240076288, 0, 0, 0, 0, 0, 34359738368, 0, 137438953472, 0, 1649267441664, 1099511627776, 0, 4398046511104, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18229115874027925252698154068084854792, 0, 12152743916044816624300240946551914504, 0, 0, 0, 18229115874027925252698154068084854792, 0, 12152743916044816624300240946551914504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 12152743915887617889294789651667615744, 9903520314283042199192993792, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[11, 21, 26, 34], [2, 6, 8, 9, 11, 22, 25, 29, 32, 34, 35, 38, 42, 44, 45, 61, 62, 65, 66, 73, 74, 77, 78, 79, 83, 91, 93, 94, 98, 100, 102, 105, 110, 112, 119, 121], #[0, 0, 4, 0, 0, 0, 64, 0, 17592186044672, 48422703193487573512, 0, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 396678784561067679809536, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 595018176841597107306496, 0, 396678784561067646255104, 34359738368, 0, 0, 17867063951360, 0, 0, 0, 21990232555520, 0, 17592186044416, 4652348691283908405445373919571738624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48422703193487573512, 396775629967454621403168, 0, 0, 48422703193487573512, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 595018176841597107306496, 396678784561067646255104, 0, 0, 595018176841597107306496, 396678784561067646255104, 4652348691283908405445373919571738624, 0, 0, 0, 4652348691283908405445373919571738624, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 0, 1277554120542512443695896199168, 4661435235532451418396918445668040704, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 4652353761873615597256990565922242560, 0, 0, 4652348691271214684339384579109421056, 0, 0, 0, 0, 4661435235532451418396918445668040704, 0, 4661435235532451418396918445668040704, 0, 0, 0, 0, 0, 0, 4652348691271214684339384579109421056, 0, 4652348691271214684339384579109421056, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[5, 11, 12, 21], [1, 2, 6, 7, 8, 9, 10, 11, 22, 24, 25, 29, 30, 32, 34, 35, 37, 38, 42, 44, 45, 46, 61, 62, 65, 66, 73, 74, 77, 78], #[0, 2, 4, 0, 0, 0, 64, 1073741952, 17592186044672, 512, 70368744178688, 302305241879969311754240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 321120920835153087954944, 0, 0, 0, 1610612736, 1073741824, 0, 453347182355507415351296, 0, 302231454903674473545728, 34359738368, 0, 70506183131136, 17867063951360, 0, 0, 0, 21990232555520, 0, 17592186044416, 105553116266496, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 481798979246195222776324, 321199319497466353551364, 0, 0, 453457862819949672663552, 302305241879969311754240, 0, 0, 0, 0, 0, 0, 481681381252725324382208, 321120920835153087954944, 0, 0, 453347182355507415351296, 302231454903674473545728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[1, 12, 30, 33], [1, 3, 4, 9, 10, 12, 14, 16, 17, 19, 35, 37, 39, 45, 46, 61, 63, 65, 67, 71, 79, 81, 91, 92, 94, 95, 97, 102, 103, 110, 111, 112, 113, 115, 119, 120], #[0, 2, 0, 8, 131088, 0, 0, 0, 0, 512, 70368744178688, 0, 4096, 0, 147456, 0, 196608, 131072, 0, 41538533324610733106643462192103424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 70506183131136, 0, 1329238136996971253656709557733294080, 0, 0, 0, 0, 0, 105553116266496, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 0, 1331834290377998852282611466302914592, 0, 46730849990186299981722799164098560, 0, 51923166655762088217731020651266048, 0, 0, 0, 41538533324610733106643462191579136, 0, 0, 0, 0, 0, 0, 0, 1993857205493643491755640743570440192, 0, 1329238136996971253656709007977480192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 1331834290377998852282611466302914592, 0, 46730849990186299981722799164098560, 51923166655762088217731020651266048, 0, 41538533324610733106643462191579136, 0, 0, 0, 0, 1993857205493643491755640743570440192, 1329238136996971253656709007977480192, 0, 0, 0, 0, 0, 0, 1298076690513792395422201521635332, 1331834290377998852282611466302914592, 46730849990186299981722799164098560, 51923166655762088217731020651266048, 0, 41538533324610733106643462191579136, 0, 0, 0, 1993857205493643491755640743570440192, 1329238136996971253656709007977480192, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 15, 26, 35], [1, 3, 4, 6, 7, 22, 24, 26, 27, 29, 48, 50, 52, 55, 56, 61, 63, 85, 87, 91, 92, 93, 98, 100, 106, 107, 110, 111, 122, 123], #[0, 2, 0, 8, 134217744, 0, 64, 72057594037928064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 150994944, 0, 201326592, 134217728, 0, 1267650600228229401497240076288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 73183493944770560, 0, 10633986225710898701509024194242805760, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 15954873568599203793996792400646766600, 0, 10636582379091926281688182578858688520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15950979338527662426033897832936636416, 0, 10633986225710898701509024194242805760, 0, 0, 0, 2475880078570760549798248448, 10636582378937183767549634408014151680, 1277554120542512443695896199168, 0, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 15950979338334234294890772090379567104, 10633986225556156196593848060253044736, 0, 0, 15954873568405775651324451612021227520, 10636582378937183767549634408014151680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15950979338334234294890772090379567104, 10633986225556156196593848060253044736, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146
