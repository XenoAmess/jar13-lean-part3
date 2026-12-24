module

public import R865MarkedCore183Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial183MaskPermissionsTreeWindow009
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial183MaskPermissionsClauseBinding

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 33 := ⟨[8, 11, 18, 24, 25, 27], [1, 2, 3, 4, 5, 9, 11, 16, 19, 20, 22, 26, 29, 31, 32, 33, 34, 39, 41, 55, 56, 57, 58, 63, 64, 65, 66, 81, 82, 84, 86, 87, 89, 90, 93, 98, 99, 102, 103], #[0, 286180805543950165521972284359166, 4, 756604737398243400, 286179565186059240912432056500728, 388894835022734819616, 0, 0, 0, 512, 0, 2199023257600, 0, 0, 0, 0, 65536, 0, 0, 387381625547938856960, 193690812773959729152, 0, 387381625547938332672, 0, 0, 0, 618970019642690137516670976, 0, 0, 536870912, 0, 283962400068587019650332413132800, 2203318222848, 283961162128547734270050534686720, 283961162128547734270050534686720, 0, 0, 0, 0, 549755813888, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194447417511358038088, 388894835022735343904, 194447417511357972552, 388894835022734819616, 0, 0, 0, 0, 193690812773959794688, 387381625547938856960, 193690812773959729152, 387381625547938332672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2417851639229258349412352, 37713084091414392087680104005632, 0, 19342813113834066795298816, 0, 77371252455336267181195264, 35494681033905155259510776922112, 0, 618970019642690137449562112, 11141460353568422474092118016, 0, 0, 9903520314283042199192993792, 0, 0, 0, 0, 37713161462666847423947285200896, 37713084091414392087680104005632, 0, 0, 35494758405157610595777958117376, 35494681033905155259510776922112, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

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
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 33 := ⟨[6, 21, 25, 28], [2, 6, 8, 9, 11, 16, 19, 23, 26, 28, 29, 32, 36, 38, 39, 55, 56, 59, 60, 63, 67, 69, 70, 73, 74, 81, 83, 84, 86, 88, 90, 93, 98, 100, 102, 104], #[0, 0, 4, 0, 0, 0, 756604737398243400, 0, 24793937244849671504160, 512, 0, 268437504, 0, 0, 0, 0, 65536, 0, 0, 268959744, 0, 0, 0, 35494681034098846072284736651264, 0, 0, 335544320, 0, 268435456, 536870912, 0, 0, 24792424035379169984512, 0, 0, 0, 37188636052985003114496, 0, 24792424035374875017216, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 756604737398243400, 24793937244849671504160, 0, 0, 756604737398243400, 24793937244849671504160, 0, 0, 35494681034098846072284736651264, 0, 0, 0, 35494681034098846072284736651264, 0, 37188636052985003114496, 24792424035374875017216, 0, 0, 37188636052985003114496, 24792424035374875017216, 0, 0, 0, 0, 0, 0, 2417851639229258349412352, 0, 37713084091414392087680104005632, 9922863127396876265988292608, 0, 35494758405157610595777958117376, 0, 35494681033905155259510776922112, 0, 11141460353568422474092118016, 0, 0, 9903520314283042199192993792, 0, 0, 0, 0, 37713084091414392087680104005632, 0, 37713084091414392087680104005632, 0, 35494681033905155259510776922112, 0, 35494681033905155259510776922112, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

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
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 33 := ⟨[5, 11, 18, 25, 28, 30], [1, 2, 3, 5, 6, 9, 10, 11, 16, 18, 19, 20, 22, 23, 26, 27, 29, 32, 36, 39, 41, 55, 56, 57, 58, 59, 63, 64, 65, 66, 67, 69, 73, 81, 83, 84, 86, 88, 90, 92, 93, 98, 100, 102, 104, 105, 107], #[0, 718101936851089730246086150, 4, 583342252534093381996, 0, 388894835022735343908, 2218405475361632662165074739272, 0, 0, 512, 638312832756524204714626560, 2199023257600, 0, 0, 0, 0, 65536, 0, 696341272098026405101371392, 387381625547938856960, 581072438321898651648, 0, 387381625547938856960, 35494758405351301408551917846528, 0, 0, 618970019642690137919324160, 618970019642690137919324160, 0, 536870912, 0, 0, 2203318222848, 0, 0, 0, 283962400043794595614795939971072, 0, 0, 549755813888, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 756604737398243400, 388894835022734819616, 583342252534092792168, 388894835022734819616, 2218403057509993432906725326920, 0, 0, 0, 193690812773959729152, 387381625547938332672, 581072438321898061824, 387381625547938332672, 35494681034098846072284736651264, 0, 283961162103755310234521040846848, 0, 0, 0, 283961162103755310234521040846848, 0, 0, 0, 0, 0, 0, 0, 2417851639229258349412352, 0, 2218405475360876057427676495872, 9922863127396876265988292608, 0, 35494758405157610595777958117376, 0, 35494758405157610595777958117376, 0, 1237940039285380274899124224, 0, 283962400031398383597185811873792, 9903520314283042199192993792, 0, 0, 0, 0, 2218403057509236828169327083520, 0, 2218403057509236828169327083520, 0, 35494681033905155259510776922112, 0, 35494681033905155259510776922112, 283961162091359098216910912749568, 0, 283961162091359098216910912749568, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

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
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 111 33 := ⟨[4, 8, 27, 30], [1, 3, 4, 6, 7, 16, 18, 20, 23, 24, 29, 31, 33, 34, 36, 55, 57, 59, 63, 65, 69, 73, 81, 82, 83, 86, 87, 90, 92, 98, 99, 100, 102, 103, 105, 107], #[0, 2, 0, 8, 17179869200, 0, 64, 16777344, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 17039360, 0, 10141359544441426348950250586112, 0, 0, 25165824, 16777216, 0, 0, 0, 0, 536870912, 0, 19327352832, 0, 25769803776, 17179869184, 0, 162264228617704703810239075450880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316915067908804666023582105604, 0, 10775189680259251853779527532576, 0, 163531888889341219510957367099648, 0, 0, 0, 15212039316634469407314808406016, 0, 10141359544441426348950249537536, 0, 0, 0, 202830285766818217469420169592832, 0, 0, 0, 162264228617704703810170355974144, 0, 0, 0, 0, 0, 0, 0, 316915067908804666023582105604, 10775189680259251853779527532576, 163531888889341219510957367099648, 0, 0, 15212039316634469407314808406016, 10141359544441426348950249537536, 0, 0, 202830285766818217469420169592832, 0, 162264228617704703810170355974144, 0, 0, 0, 0, 0, 316915067908804666023582105604, 10775189680259251853779527532576, 163531888889341219510957367099648, 0, 15212039316634469407314808406016, 10141359544441426348950249537536, 0, 202830285766818217469420169592832, 0, 162264228617704703810170355974144, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 111) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 111).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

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
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow027To051 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 27).take 24

theorem originalWitnessesChecked027To051 :
    (originalWitnessWindow027To051).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked027To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow051To075 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 51).take 24

theorem originalWitnessesChecked051To075 :
    (originalWitnessWindow051To075).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked051To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow075To099 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 75).take 24

theorem originalWitnessesChecked075To099 :
    (originalWitnessWindow075To099).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked075To099

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow099To123 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 99).take 24

theorem originalWitnessesChecked099To123 :
    (originalWitnessWindow099To123).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked099To123

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow123To147 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 123).take 24

theorem originalWitnessesChecked123To147 :
    (originalWitnessWindow123To147).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked123To147

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow147To171 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 147).take 24

theorem originalWitnessesChecked147To171 :
    (originalWitnessWindow147To171).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked147To171

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow171To195 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 171).take 24

theorem originalWitnessesChecked171To195 :
    (originalWitnessWindow171To195).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked171To195

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow195To219 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 195).take 24

theorem originalWitnessesChecked195To219 :
    (originalWitnessWindow195To219).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked195To219

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow219To243 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 219).take 24

theorem originalWitnessesChecked219To243 :
    (originalWitnessWindow219To243).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked219To243

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow243To267 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 243).take 24

theorem originalWitnessesChecked243To267 :
    (originalWitnessWindow243To267).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked243To267

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow267To291 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 267).take 24

theorem originalWitnessesChecked267To291 :
    (originalWitnessWindow267To291).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked267To291

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow291To315 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 291).take 24

theorem originalWitnessesChecked291To315 :
    (originalWitnessWindow291To315).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked291To315

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow315To327 :
    List (BaseCocycleCoordinateWitness 12 111 33) :=
  (certificate.witnesses.toList.drop 315).take 12

theorem originalWitnessesChecked315To327 :
    (originalWitnessWindow315To327).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked315To327

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183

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
      originalWitnessWindow027To051 ++
      originalWitnessWindow051To075 ++
      originalWitnessWindow075To099 ++
      originalWitnessWindow099To123 ++
      originalWitnessWindow123To147 ++
      originalWitnessWindow147To171 ++
      originalWitnessWindow171To195 ++
      originalWitnessWindow195To219 ++
      originalWitnessWindow219To243 ++
      originalWitnessWindow243To267 ++
      originalWitnessWindow267To291 ++
      originalWitnessWindow291To315 ++
      originalWitnessWindow315To327 := by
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
      originalWitnessesChecked027To051,
      originalWitnessesChecked051To075,
      originalWitnessesChecked075To099,
      originalWitnessesChecked099To123,
      originalWitnessesChecked123To147,
      originalWitnessesChecked147To171,
      originalWitnessesChecked171To195,
      originalWitnessesChecked195To219,
      originalWitnessesChecked219To243,
      originalWitnessesChecked243To267,
      originalWitnessesChecked267To291,
      originalWitnessesChecked291To315,
      originalWitnessesChecked315To327, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 33
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial183
