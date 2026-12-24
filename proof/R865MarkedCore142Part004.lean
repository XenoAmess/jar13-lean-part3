module

public import R865MarkedCore142Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[17, 21, 23, 31, 32, 33], [2, 3, 4, 6, 8, 10, 11, 12, 15, 16, 21, 23, 51, 54, 55, 56, 58, 60, 63, 64, 66, 67, 68, 70, 72, 74, 75, 76, 78, 88, 89, 90, 91, 92, 93, 100, 102, 103, 104, 105, 106, 107, 108], #[0, 0, 4, 8, 3803880255720297401387831002452, 0, 2535920170481019423923944555588, 0, 256, 0, 77674664501860710614041600, 9223372036854777856, 1213666632841572563030016, 0, 0, 4854666531366290386354176, 2961320943525305492008672197410816, 0, 0, 0, 0, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 2535301200461376733786494992384, 36028797018963968, 3802951800690833366181656657920, 0, 2535301200461376733786494992384, 0, 10376293541461622784, 0, 0, 9223372036854775808, 1213666632841572563030016, 0, 4854666531366290386354176, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 1213666632841572563030016, 0, 4854666531366290386354176, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 1480661085878005857328183161913344, 1237940039285380274899124224, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 0, 0, 0, 0, 0, 0, 6338253001141147007483516026880, 0, 5070602400912917605986812821504, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006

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
    ((certificate.witnesses.toList.drop 6).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 6).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness006

def originalWitnessWindow006To007 :
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[13, 24, 29, 32], [2, 3, 8, 10, 11, 12, 15, 16, 21, 24, 38, 41, 42, 47, 49, 64, 66, 67, 68, 71, 72, 74, 75, 76, 79, 88, 89, 90, 91, 92, 97, 99, 103, 104, 106, 107], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 562949953422336, 155349329003721421228083200, 1213666632841572563030016, 0, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 0, 0, 0, 0, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 565148976676864, 633825300114114705146398113792, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 1480661085878005857328183161913344, 635063240153400081023250726912, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0, 792281625142643375935439503360, 0, 633825300114114700748351602688, 0, 0, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness007
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007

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
    ((certificate.witnesses.toList.drop 7).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 7).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness007

def originalWitnessWindow007To008 :
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 7).take 1

theorem originalWitnessesChecked007To008 :
    (originalWitnessWindow007To008).all originalWitnessChecker = true :=
  OriginalBitwiseWitness007.archivedCoordinatePassed

#print axioms originalWitnessesChecked007To008

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness008
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[3, 9, 19, 23, 28, 31], [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 16, 17, 20, 21, 23, 38, 40, 41, 43, 44, 51, 53, 55, 60, 61, 64, 66, 68, 70, 72, 74, 76, 78, 88, 89, 90, 97, 98, 100, 102], #[0, 2, 4, 8, 16, 17592186044448, 0, 1048704, 256, 2305843009213694464, 303412046524374713369600, 0, 4096, 0, 0, 321120920835135882952704, 1114112, 1179648, 0, 0, 1048576, 377789318629571627581440, 0, 302231454903657302065152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 18691697672192, 316912650057057352573199056896, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 2314850208468434944, 0, 5070602400912953634783831785472, 0, 0, 0, 0, 3458764513820540928, 2305843009213693952, 0, 0, 402969124290185165575428, 0, 322375299432148132463620, 0, 379265058155468391712000, 0, 303412046524374713369600, 0, 401401151043919853686784, 0, 321120920835135882952704, 0, 377789318629571627581440, 0, 302231454903657302065152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 317531620076700040511625363456, 5071840340952202986261711945728, 0, 0, 0, 0, 0, 0, 475368975085586025561263702016, 316912650057057350374175801344, 0, 6338253001141147007483516026880, 0, 5070602400912917605986812821504, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[8]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness008
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness008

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
    ((certificate.witnesses.toList.drop 8).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 8).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness008

def originalWitnessWindow008To009 :
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 8).take 1

theorem originalWitnessesChecked008To009 :
    (originalWitnessWindow008To009).all originalWitnessChecker = true :=
  OriginalBitwiseWitness008.archivedCoordinatePassed

#print axioms originalWitnessesChecked008To009

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness009
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 13, 24, 28, 32, 33], [2, 3, 4, 7, 8, 10, 11, 12, 15, 16, 21, 24, 38, 41, 42, 43, 46, 47, 49, 64, 66, 67, 68, 71, 72, 74, 75, 76, 79, 88, 89, 90, 91, 92, 93, 97, 98, 103, 104, 105, 106, 107, 108], #[0, 0, 4, 8, 793829050191751451754220226968, 0, 0, 635063240153401281689948260488, 256, 0, 562949953422336, 155349329003721421228083200, 1213666632841572563030016, 0, 0, 1480660471762652746004336098705408, 9709333062732580772708352, 0, 0, 0, 0, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 2199023255552, 633825300114115901415049134080, 792281625142644726410596319232, 0, 0, 633825300114115901415049134080, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 9709333062732580772708352, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 9709333062732580772708352, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 618970019642690137449562112, 2961322171756011714656366323826688, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 0, 0, 0, 475368975085586025561263702016, 316912650057057350374175801344, 0, 0, 0, 0, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[9]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness009
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 9).take 1

theorem originalWitnessesChecked009To010 :
    (originalWitnessWindow009To010).all originalWitnessChecker = true :=
  OriginalBitwiseWitness009.archivedCoordinatePassed

#print axioms originalWitnessesChecked009To010

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness010
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[2, 9, 19, 21, 22, 28, 29, 31], [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 38, 40, 41, 42, 43, 44, 51, 53, 55, 60, 61, 63, 64, 65, 68, 69, 72, 73, 76, 77, 88, 89, 90, 97, 98, 99, 100, 102], #[0, 2, 4, 8, 16, 17592186044448, 524352, 0, 256, 512, 0, 9223372036854777856, 4096, 0, 160560460417567941476352, 557056, 0, 655360, 0, 524288, 0, 226673591177742976548864, 151115727451828651032576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 18691697672192, 316912650057057352573199056896, 633825300114114705146398113792, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 2314850208468434944, 0, 36028797018963968, 0, 0, 0, 0, 1152921504606846976, 2305843009213693952, 0, 9223372036854775808, 241781474574111099343618, 161187649716074066231810, 0, 0, 227559034893281035027200, 151706023262187356684800, 0, 0, 240840690626351912210432, 160560460417567941476352, 0, 0, 226673591177742976548864, 151115727451828651032576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 317531620076700040511625363456, 1237940039285380274899124224, 0, 0, 0, 0, 0, 0, 158456325028528675187087900672, 316912650057057350374175801344, 633825300114114700748351602688, 6338253001141147007483516026880, 0, 5070602400912917605986812821504, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[10]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness010
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 10).take 1

theorem originalWitnessesChecked010To011 :
    (originalWitnessWindow010To011).all originalWitnessChecker = true :=
  OriginalBitwiseWitness010.archivedCoordinatePassed

#print axioms originalWitnessesChecked010To011

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[1, 11, 12, 24], [1, 3, 4, 5, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 24, 38, 40, 42, 43, 46, 47, 48, 64, 67, 68, 71, 72, 75, 76, 79], #[0, 2, 0, 8, 16, 262176, 0, 70368744177792, 256, 281474976711168, 0, 606824093048749426739200, 4096, 0, 278528, 0, 642241841670271765905408, 393216, 262144, 0, 0, 680020773533228929646592, 0, 0, 604462909807314604130304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 282574488338432, 0, 74766790688768, 79164837199872, 0, 0, 70368744177664, 422212465065984, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 725344423722333298039048, 0, 0, 644750598864296264927240, 682677104679843105081600, 0, 0, 606824093048749426739200, 722522071879055736639488, 0, 0, 642241841670271765905408, 680020773533228929646592, 0, 0, 604462909807314604130304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 17, 28, 31], [2, 3, 4, 6, 7, 38, 41, 42, 43, 46, 51, 54, 55, 56, 58, 88, 89, 90, 97, 98, 100, 102], #[0, 0, 4, 8, 16, 0, 288230376151711808, 70368744177792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 316912650057057352573199056896, 74766790688768, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 2251799813685248, 0, 0, 306244774661193728, 5070602400912953634783831785472, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 317531620076700040511625363456, 5071840340952202986261711945728, 0, 0, 0, 0, 0, 0, 475368975085586025561263702016, 316912650057057350374175801344, 0, 6338253001141147007483516026880, 0, 5070602400912917605986812821504, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 13, 17, 21], [2, 3, 4, 6, 7, 8, 10, 11, 38, 41, 42, 43, 46, 47, 49, 51, 54, 55, 56, 58, 60, 63], #[0, 0, 4, 8, 16, 0, 288230376151711808, 70368744177792, 256, 0, 562949953422336, 9223372036854777856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 565148976676864, 74766790688768, 79164837199872, 0, 0, 70368744177664, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 0, 306244774661193728, 9259400833873739776, 360287970189639680, 0, 288230376151711744, 0, 10376293541461622784, 0, 0, 9223372036854775808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness013
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[10, 12, 16, 20], [1, 2, 4, 5, 6, 8, 9, 10, 38, 40, 41, 43, 45, 47, 48, 51, 53, 54, 56, 57, 60, 62], #[0, 2, 4, 0, 16, 144115188075855904, 35184372088896, 0, 256, 281474976711168, 4611686018427388928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 282574488338432, 37383395344384, 0, 43980465111040, 0, 35184372088832, 0, 422212465065984, 281474976710656, 0, 0, 2251799813685248, 0, 153122387330596864, 4629700416936869888, 0, 216172782113783808, 144115188075855872, 0, 0, 5764607523034234880, 0, 4611686018427387904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness014
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 14).take 1

theorem originalWitnessesChecked014To015 :
    (originalWitnessWindow014To015).all originalWitnessChecker = true :=
  OriginalBitwiseWitness014.archivedCoordinatePassed

#print axioms originalWitnessesChecked014To015

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[9, 13, 17, 19], [1, 2, 4, 5, 6, 8, 9, 10, 38, 40, 41, 43, 44, 47, 49, 51, 53, 54, 56, 58, 60, 61], #[0, 2, 4, 0, 16, 17592186044448, 288230376151711808, 0, 256, 2305843009213694464, 562949953422336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 18691697672192, 565148976676864, 0, 26388279066624, 17592186044416, 0, 0, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 2314850208468434944, 306244774661193728, 0, 360287970189639680, 0, 288230376151711744, 0, 3458764513820540928, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[15]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness015
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 15).take 1

theorem originalWitnessesChecked015To016 :
    (originalWitnessWindow015To016).all originalWitnessChecker = true :=
  OriginalBitwiseWitness015.archivedCoordinatePassed

#print axioms originalWitnessesChecked015To016

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[14, 23, 28, 33], [2, 3, 8, 10, 11, 12, 15, 16, 21, 23, 38, 41, 42, 47, 50, 64, 66, 67, 68, 70, 72, 74, 75, 76, 78, 88, 89, 90, 91, 93, 97, 98, 103, 105, 106, 108], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 77674664501860710614041600, 1125899906844672, 1213666632841572563030016, 0, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 0, 0, 0, 0, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 316912650057057352573199056896, 1130297953353728, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 1213666632841572563030016, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 317531620076700040511625363456, 2961322171756011714656366323826688, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 0, 0, 0, 475368975085586025561263702016, 316912650057057350374175801344, 0, 0, 0, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[16]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness016
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[3, 10, 14, 23], [2, 3, 4, 6, 7, 8, 10, 11, 12, 15, 16, 17, 20, 21, 23, 38, 41, 42, 43, 45, 47, 50, 64, 66, 68, 70, 72, 74, 76, 78], #[0, 0, 4, 8, 16, 0, 35184372088896, 1048704, 256, 0, 303412046524374713369600, 1125899906844672, 4096, 0, 0, 321120920835135882952704, 1114112, 1179648, 0, 0, 1048576, 377789318629571627581440, 0, 302231454903657302065152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 37383395344384, 1130297953353728, 43980465111040, 0, 35184372088832, 0, 1266637395197952, 0, 0, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 402969124290185165575428, 0, 322375299432148132463620, 0, 379265058155468391712000, 0, 303412046524374713369600, 0, 401401151043919853686784, 0, 321120920835135882952704, 0, 377789318629571627581440, 0, 302231454903657302065152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[3, 9, 14, 22], [1, 3, 4, 5, 7, 8, 9, 11, 12, 14, 16, 17, 20, 21, 22, 38, 40, 42, 43, 44, 47, 50, 64, 65, 68, 69, 72, 73, 76, 77], #[0, 2, 0, 8, 16, 17592186044448, 0, 1048704, 256, 151706023262187356684800, 0, 1125899906844672, 4096, 0, 160560460417567941476352, 0, 1114112, 1179648, 0, 0, 1048576, 226673591177742976548864, 151115727451828651032576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 18691697672192, 0, 1130297953353728, 26388279066624, 17592186044416, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 241781474574111099343618, 161187649716074066231810, 0, 0, 227559034893281035027200, 151706023262187356684800, 0, 0, 240840690626351912210432, 160560460417567941476352, 0, 0, 226673591177742976548864, 151115727451828651032576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[20, 24, 31, 32], [2, 3, 8, 10, 11, 12, 15, 16, 21, 24, 51, 54, 55, 60, 62, 64, 66, 67, 68, 71, 72, 74, 75, 76, 79, 88, 89, 90, 91, 92, 100, 102, 103, 104, 106, 107], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 4611686018427388928, 155349329003721421228083200, 1213666632841572563030016, 0, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 0, 0, 0, 0, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 4629700416936869888, 5070602400912953634783831785472, 0, 0, 0, 0, 5764607523034234880, 0, 4611686018427387904, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 1480661085878005857328183161913344, 5071840340952202986261711945728, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0, 0, 0, 0, 6338253001141147007483516026880, 0, 5070602400912917605986812821504, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 13, 17, 18, 20, 24], [2, 3, 4, 6, 7, 8, 10, 11, 12, 16, 21, 24, 38, 41, 42, 43, 46, 47, 49, 51, 54, 55, 56, 58, 59, 60, 62, 64, 67, 68, 71, 72, 75, 76, 79], #[0, 0, 4, 8, 16, 0, 288230376151711808, 128, 256, 0, 1024, 155349338228219357989701632, 185691005240606200831219976, 0, 0, 0, 165058671326985133827885064, 0, 0, 0, 0, 174768005506746777738414336, 0, 0, 155349338228219357989701632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 565148976676864, 74766790688768, 79164837199872, 0, 0, 70368744177664, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 0, 18014398509481984, 612489549322387456, 72057594037927936, 0, 288230376151711744, 576460752303423488, 5764607523034234880, 0, 4611686018427387904, 0, 185691005240606200831219976, 0, 0, 165058671326985133827885064, 174768005506746777738414336, 0, 0, 155349338228219357989701632, 185691005240606200831219976, 0, 0, 165058671326985133827885064, 174768005506746777738414336, 0, 0, 155349338228219357989701632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 17, 18, 28, 30, 33], [2, 3, 4, 6, 7, 12, 16, 38, 41, 42, 43, 46, 51, 54, 55, 56, 58, 59, 64, 67, 72, 75, 88, 89, 90, 91, 93, 97, 98, 100, 101, 103, 105, 106, 108], #[0, 0, 4, 8, 16, 0, 288230376151711808, 128, 0, 0, 0, 0, 3708783260244298167563299953119240, 0, 0, 0, 2967026609166371845728877326434312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 316912650057057352573199056896, 74766790688768, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 2251799813685248, 0, 0, 18014398509481984, 612489549322387456, 72057594037927936, 0, 288230376151711744, 576460752303423488, 0, 0, 0, 0, 3708783260244298167563299953119240, 0, 0, 2967026609166371845728877326434312, 0, 0, 0, 0, 3708783260244298167563299953119240, 0, 0, 2967026609166371845728877326434312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 618970019642690137449562112, 2967026599457038746963101488250880, 3708783249321298433703876860313600, 0, 2967026599457038746963101488250880, 0, 0, 0, 475368975085586025561263702016, 316912650057057350374175801344, 0, 3802951800684688204490109616128, 2535301200456458802993406410752, 0, 3708783249321298433703876860313600, 0, 2967026599457038746963101488250880, 3708783249321298433703876860313600, 0, 2967026599457038746963101488250880, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[21, 26, 30, 35], [2, 3, 8, 10, 11, 25, 28, 29, 34, 36, 51, 54, 55, 60, 63, 64, 66, 67, 68, 70, 80, 82, 83, 84, 86, 88, 89, 90, 94, 96, 100, 101, 103, 105, 109, 111], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 77674664501860710614041600, 9223372036854777856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 0, 0, 0, 0, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 2535301200456476817391915892736, 9259400833873739776, 0, 0, 0, 0, 10376293541461622784, 0, 0, 9223372036854775808, 1213666632841572563030016, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 309485009821345068724781056, 2535920170476101493130855972864, 2961322171756011714656366323826688, 0, 0, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 0, 0, 0, 3802951800684688204490109616128, 2535301200456458802993406410752, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 0, 0, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 12, 16, 21], [1, 3, 4, 5, 7, 8, 9, 11, 38, 40, 42, 43, 46, 47, 48, 51, 53, 55, 56, 57, 60, 63], #[0, 2, 0, 8, 16, 144115188075855904, 0, 70368744177792, 256, 281474976711168, 0, 9223372036854777856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 282574488338432, 0, 74766790688768, 79164837199872, 0, 0, 70368744177664, 422212465065984, 281474976710656, 0, 0, 2251799813685248, 0, 153122387330596864, 0, 9259400833873739776, 216172782113783808, 144115188075855872, 0, 0, 10376293541461622784, 0, 0, 9223372036854775808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[10, 18, 29, 30], [2, 3, 4, 6, 7, 38, 41, 42, 43, 45, 51, 54, 55, 56, 59, 88, 89, 90, 97, 99, 100, 101], #[0, 0, 4, 8, 16, 0, 35184372088896, 576460752303423616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 37383395344384, 633825300114114705146398113792, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 2535301200456476817391915892736, 612489549322387456, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 2535920170476101493130855972864, 635063240153400081023250726912, 0, 0, 0, 0, 0, 0, 792281625142643375935439503360, 0, 633825300114114700748351602688, 3802951800684688204490109616128, 2535301200456458802993406410752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[2, 11, 12, 13, 16, 22], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 19, 21, 22, 38, 40, 41, 42, 43, 46, 47, 48, 49, 51, 53, 56, 57, 64, 65, 68, 69, 72, 73, 76, 77], #[0, 2, 4, 139912854634750, 16, 144132782409646112, 524352, 131941395333360, 256, 512, 562949953422336, 0, 4096, 0, 160560460417567941476352, 557056, 0, 655360, 0, 524288, 0, 226673591177742976548864, 151115727451828651032576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 282574488338432, 565148976676864, 139912854634496, 131941395333120, 0, 0, 131941395333120, 140737488355328, 281474976710656, 562949953421312, 0, 227459547240222770, 0, 153141081310248994, 0, 0, 216199173614469168, 144132782409646112, 0, 0, 0, 0, 0, 0, 241781474574111099343618, 161187649716074066231810, 0, 0, 227559034893281035027200, 151706023262187356684800, 0, 0, 240840690626351912210432, 160560460417567941476352, 0, 0, 226673591177742976548864, 151115727451828651032576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[20, 27, 31, 34], [2, 3, 8, 10, 11, 25, 28, 29, 34, 37, 51, 54, 55, 60, 62, 64, 66, 67, 68, 71, 80, 82, 83, 84, 87, 88, 89, 90, 94, 95, 100, 102, 103, 104, 109, 110], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 4611686018427388928, 155349329003721421228083200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 0, 0, 0, 0, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 4629700416936869888, 5070602400912953634783831785472, 0, 0, 0, 0, 5764607523034234880, 0, 4611686018427387904, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 309485009821345068724781056, 1480661085878005857328183161913344, 5071840340952202986261711945728, 0, 0, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0, 6338253001141147007483516026880, 0, 5070602400912917605986812821504, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[3, 21, 23, 30, 31, 32], [2, 3, 4, 7, 8, 10, 11, 12, 15, 16, 17, 20, 21, 23, 51, 54, 55, 60, 63, 64, 66, 68, 70, 72, 74, 76, 78, 88, 89, 90, 91, 92, 100, 101, 102, 103, 104, 106, 107], #[0, 0, 4, 8, 3701652900386009468081219786971544, 0, 0, 2961322336814673781110376915601544, 256, 0, 77674664501860710614041600, 9223372036854777856, 1213666632841572563030016, 0, 0, 4854666531366290386354176, 2961321098874634495730102016475136, 3701651352960960361355876163063808, 0, 0, 2961321098874634495730102016475136, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 2535301200456476817391915892736, 36028797018963968, 0, 0, 0, 0, 10376293541461622784, 0, 0, 9223372036854775808, 6068333164207862949384196, 0, 4854666531366290386354180, 0, 97093330627325888267551744, 0, 77674664501860710614041600, 0, 6068333164207862949384192, 0, 4854666531366290386354176, 0, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 309485009821345068724781056, 618970019642690137449562112, 5071840340952202986261711945728, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0, 0, 0, 0, 1267650600228229401496703205376, 2535301200456458802993406410752, 5070602400912917605986812821504, 2220991319331998964647206018088960, 1480661085878005857328183161913344, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[13, 27, 29, 34], [2, 3, 8, 10, 11, 25, 28, 29, 34, 37, 38, 41, 42, 47, 49, 64, 66, 67, 68, 71, 80, 82, 83, 84, 87, 88, 89, 90, 94, 95, 97, 99, 103, 104, 109, 110], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 562949953422336, 155349329003721421228083200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 0, 0, 0, 0, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 274877906944, 0, 0, 565148976676864, 633825300114114705146398113792, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 165058662066454002000789504, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 309485009821345068724781056, 1480661085878005857328183161913344, 635063240153400081023250726912, 0, 0, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 792281625142643375935439503360, 0, 633825300114114700748351602688, 0, 0, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0, 0, 0, 0, 2220990700361979321957068568526848, 1480660466907986214638045712351232, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[14, 26, 28, 35], [2, 3, 8, 10, 11, 25, 28, 29, 34, 36, 38, 41, 42, 47, 50, 64, 66, 67, 68, 70, 80, 82, 83, 84, 86, 88, 89, 90, 94, 96, 97, 98, 103, 105, 109, 111], #[0, 0, 4, 8, 0, 0, 0, 0, 256, 0, 77674664501860710614041600, 1125899906844672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 0, 0, 0, 0, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 274877906944, 0, 0, 316912650057057352573199056896, 1130297953353728, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 82529331033227001000394752, 2961320943525305492008672197410816, 97093330627325888267550720, 0, 77674664501860710614040576, 0, 309485009821345068724781056, 317531620076700040511625363456, 2961322171756011714656366323826688, 0, 0, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 475368975085586025561263702016, 316912650057057350374175801344, 0, 0, 0, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464, 0, 0, 0, 3701651167269965536595114280878080, 0, 2961320933815972429276091424702464]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 112 36 := ⟨[11, 13, 27, 28, 34, 35], [2, 3, 4, 7, 8, 10, 11, 25, 28, 29, 34, 37, 38, 41, 42, 43, 46, 47, 49, 64, 66, 67, 68, 71, 80, 82, 83, 84, 87, 88, 89, 90, 94, 95, 96, 97, 98, 103, 104, 105, 109, 110, 111], #[0, 0, 4, 8, 793829050191751451754220226968, 0, 0, 635063240153401281689948260488, 256, 0, 562949953422336, 155349329003721421228083200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 0, 1480660471762652746004336098705408, 9709333062732580772708352, 0, 0, 0, 0, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 274877906944, 0, 0, 2199023255552, 633825300114115901415049134080, 792281625142644726410596319232, 0, 0, 633825300114115901415049134080, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 9709333062732580772708352, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 0, 0, 0, 0, 0, 0, 0, 0, 1213666632841572563030016, 0, 1480660471762652746004336098705408, 9709333062732580772708352, 174767995129186598881591296, 0, 0, 155349329003721421228081152, 309485009821345068724781056, 618970019642690137449562112, 2961322171756011714656366323826688, 0, 0, 0, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 475368975085586025561263702016, 316912650057057350374175801344, 0, 0, 0, 0, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464, 0, 0, 0, 740330233453993107319022856175616, 1480660466907986214638045712351232, 2961320933815972429276091424702464]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 112) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 112).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142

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
    List (BaseCocycleCoordinateWitness 12 112 36) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial142
