module

public import R865MarkedCore195Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial195MaskPermissionsTreeWindow010
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 15, 18, 26], [2, 3, 4, 5, 6, 11, 13, 14, 19, 22, 23, 24, 25, 31, 34, 51, 54, 55, 56, 58, 63, 65, 91, 93, 95, 96, 98, 100, 102, 103], #[0, 0, 4, 8, 16, 10220432964340099549567203147808, 288230376151711808, 0, 0, 0, 0, 2048, 0, 36893488147419111424, 17179885568, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 17188257792, 15211807202738752817960488796160, 10141204801825835211973659197440, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 36911502545928585216, 324259173170675712, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16927592097188289878970679689268, 0, 11497987084882611993263103541284, 0, 15330649446510149324350804721712, 10220432964340099549567203147808, 0, 16796370453024039569831372521472, 0, 11408855402054064613470366597120, 0, 15211807202738752817960488796160, 10141204801825835211973659197440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[4, 7, 18, 25], [2, 3, 7, 9, 10, 11, 13, 14, 19, 22, 23, 27, 29, 31, 34, 51, 54, 55, 59, 62, 63, 65, 67, 69, 70, 72, 85, 87, 88, 90], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 536871424, 1237944766263549162971726848, 2048, 0, 36893488147419111424, 17179885568, 0, 0, 0, 0, 524288, 0, 0, 541065216, 17188257792, 0, 0, 0, 671088640, 0, 536870912, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 36911502545928585216, 1392682548843767624707866624, 0, 0, 0, 1547425054294872114354716672, 0, 0, 1237940043897066293326512128, 46116860184273879040, 0, 36893488147419103232, 0, 1740859826299359914578936968, 0, 1392687861506060853058733064, 1547430957252975701411234944, 0, 1237944766263549162971726848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1740853185471493379140354048, 0, 1392682548843767624707866624, 1547425054294872114354716672, 0, 1237940043897066293326512128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[12, 15, 17, 24, 32, 33], [1, 3, 4, 6, 7, 8, 11, 12, 14, 35, 37, 39, 47, 50, 51, 53, 55, 56, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 79, 80, 81, 85, 86, 88, 89, 91, 92, 94, 105, 106, 108, 112, 113, 114, 118, 119, 120], #[0, 2, 0, 8, 1740859909669996216461577432, 0, 1392687935581267524048667720, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 18446744073709555712, 0, 1125899906859008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 664695127541752875510148711342669824, 0, 549755813888, 0, 0, 0, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 2251799813685248, 0, 9007199254740992, 0, 1392682622918974295697784832, 1740853268842129681022976000, 0, 1392682622918974295697784832, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716480, 2656331146614175432960, 1349997183240821160833355967836980224, 1044515894373141785119555968, 696343929582094523413037312, 0, 0, 0, 0, 0, 0, 0, 332306998951669134414226392449286144, 664613997903338268828452784898572288, 1329227995806676537656940754169233408, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 337539863105292672119938674526781568, 675079726210585344239877417773039872, 0, 1350321721601520216126224071999357952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 332347563770876437755074321311596544, 664695127541752875510148711342669824, 0, 1329552514360334964383724459945623552, 0, 0, 0, 337499295810205290208330195866222720, 674998591620410580416660391732445440, 1349997183240821160833355967836980224, 0, 0, 0, 332306998951669134414226392449286144, 664613997903338268828452784898572288, 1329227995806676537656940754169233408]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[6, 16, 17, 20], [1, 2, 7, 8, 9, 11, 12, 13, 19, 21, 22, 27, 28, 31, 33, 51, 53, 54, 59, 61, 63, 64, 67, 68, 70, 71, 73, 74, 76, 77], #[0, 2, 4, 0, 0, 0, 0, 128, 153476910693263737880832, 2305843009213694464, 0, 2048, 18446744073709555712, 8589942784, 0, 0, 0, 0, 0, 524288, 0, 170005193383307498225664, 8594128896, 0, 0, 0, 0, 226673591177743372910592, 151115727451828915273728, 0, 0, 10737418240, 0, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 18455751272964292608, 2323857407723175936, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 27670116110564327424, 18446744073709551616, 0, 0, 258992286794882509963650, 172661524529921673658626, 0, 230215366039895606821248, 153476910693263737880832, 0, 255007790074961246814208, 170005193383307498225664, 0, 226673591177743372910592, 151115727451828915273728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[14, 16, 21, 25, 26, 27], [2, 3, 4, 5, 6, 7, 9, 10, 19, 22, 23, 24, 25, 26, 27, 30, 51, 54, 55, 56, 57, 59, 61, 62, 67, 69, 70, 72, 73, 75, 76, 78, 85, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104], #[0, 0, 4, 8, 16, 32, 20440865928680199099134406295616, 128, 0, 2305843009213694464, 4722366482869645214720, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 8388608, 5070602400912917605986829598720, 10141204801825835211973659197440, 20282409603651670423947318394880, 377789318629572825055232, 0, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 18014398509481984, 1392682548843767624707866624, 216172782113783808, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 1237940043897066293326512128, 0, 0, 0, 0, 6640827866535438582920, 0, 5312662293228350866440, 5902958103587056518272, 0, 4722366482869645214720, 425012983458269285580800, 0, 340010386766615537516544, 377789318629572825055232, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 1740853185469241579326668800, 0, 1392682548843767624707866624, 1547425054294872114354716672, 0, 1237940043897066293326512128, 5429605012305677885707576147984, 0, 11497987084882611993263103541280, 22995974169765223986526207082560, 5110216482170049774783601573904, 10220432964340099549567203147808, 20440865928680199099134406295616, 5387515050969974956361005924352, 0, 11408855402054064613470366597120, 22817710804108129226940733194240, 5070602400912917605986829598720, 10141204801825835211973659197440, 20282409603651670423947318394880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[4, 5, 18, 24], [1, 2, 7, 8, 9, 11, 12, 13, 19, 21, 22, 27, 29, 31, 32, 51, 53, 54, 59, 60, 63, 65, 67, 68, 70, 71, 85, 86, 88, 89], #[0, 2, 4, 0, 0, 0, 0, 128, 618972381978853076879016192, 536871424, 0, 2048, 4294971392, 36893488147419111424, 0, 0, 0, 0, 0, 524288, 0, 4297064448, 541065216, 0, 0, 0, 0, 671088640, 0, 536870912, 0, 6442450944, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 36911502545928585216, 0, 0, 0, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 1044515894384400784187982210, 696343929591101722667778306, 0, 928458572968279615318524288, 618972381978853076879016192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511909887680862924832768, 696341273259955108492345344, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 10, 20, 33], [1, 3, 7, 8, 11, 12, 14, 19, 21, 23, 27, 28, 31, 34, 35, 37, 39, 47, 48, 67, 68, 69, 70, 71, 73, 74, 76, 77, 79, 81, 91, 94, 105, 108, 112, 114, 118, 120], #[0, 2, 0, 8, 0, 0, 0, 140192973346289745141451055321055618, 93461982230859830094300703547719938, 0, 0, 2048, 281474976714752, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 17188257792, 0, 0, 0, 124616075343041042046857995675500544, 83077383562027361364571997117349888, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 281612415664128, 0, 1332148662789602378197994106156744704, 0, 0, 0, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5192299334416234364864353215185024, 93461982230859830094300703545622784, 1352918028487112658469163957496054784, 140192973346289745141451055318434176, 93461982230859830094300703545622784, 0, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1691106968313803441174843788149916888, 0, 0, 1352918028487112658469168905298379848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1665145263667795669406635839021121536, 0, 0, 1332148662789602378197994106156744704, 0, 0, 0, 1691106968313803441174837706476225664, 0, 1352918028487112658469163957496054784, 0, 0, 0, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 11, 12, 26, 28, 31], [2, 3, 4, 5, 11, 13, 14, 19, 22, 23, 24, 25, 31, 34, 35, 38, 39, 40, 41, 47, 49, 50, 67, 69, 73, 75, 91, 93, 94, 95, 96, 98, 100, 101, 102, 103, 105, 107, 109, 110, 112, 114, 115, 117], #[0, 0, 4, 8, 131221644164250309139307167796, 89131682828547379792736944164, 0, 0, 0, 0, 0, 2048, 0, 562949953429504, 16384, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 8388608, 16796370453024039569831371997184, 11408855402054064613470366597120, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 0, 274877906944, 1126449662656512, 2149935417987077064941982049107968, 1460333491462920270526675993755648, 0, 0, 0, 0, 0, 140737488355328, 0, 562949953421312, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 233681784213297275720336213432336472, 0, 186945682881461929078757709926367304, 0, 0, 0, 207720079567295406910231851360059392, 0, 166176317183956371174065780429946880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 0, 89131682828547379792736944160, 186945682881423559851084394050617408, 131221644164250309139307167792, 89131682828547379792736944160, 0, 5387515050969974956361005400064, 0, 11408855402054064613470362402816, 166176317183918592242202823259848704, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 2149935417987077064941707171201024, 0, 1460333491462920270526401115848704, 0, 2149935417987077064941707171201024, 1460333491462920270526401115848704, 0, 233681784213249314185744568589221968, 0, 186945682881423559851084394050617408, 207720079567248183245403154899009536, 0, 166176317183918592242202823259848704, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 15, 17, 24, 30, 31], [1, 3, 4, 6, 7, 8, 11, 12, 14, 19, 21, 23, 31, 34, 51, 53, 55, 56, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 75, 85, 86, 88, 89, 91, 92, 94, 98, 99, 101, 112, 113, 114, 115, 116, 117], #[0, 2, 0, 8, 1740859909669996216461577432, 0, 1392687935581267524048667720, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 18446744073709555712, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 8388608, 0, 0, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 9007199254740992, 0, 1392682622918974295697784832, 1740853268842129681022976000, 0, 1392682622918974295697784832, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716480, 2656331146614175432960, 186922686907599117676157711731917824, 1044515894373141785119555968, 696343929582094523413037312, 0, 41538374868363623624935624381825024, 83076749736727247249871248763650048, 166153499473454494499742498064171008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 46730991115429915047150351773335680, 93461982230859830094300703547719936, 0, 186925242015840202701045103532704768, 0, 0, 0, 41538691781013680682285998558150656, 83077383562027361364571997117349888, 0, 166156034774654950958545491478970368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46730671726899779419039427798761600, 93461343453799558838078855597523200, 186922686907599117676157711731917824, 41538374868363623624935624381825024, 83076749736727247249871248763650048, 166153499473454494499742498064171008, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 10, 29, 30], [1, 3, 4, 6, 11, 12, 14, 19, 21, 23, 31, 34, 35, 37, 39, 40, 42, 47, 48, 67, 68, 73, 74, 91, 92, 94, 95, 97, 98, 99, 105, 108, 109, 111, 112, 113, 115, 116], #[0, 2, 0, 8, 1691106968313803441174843788149916888, 0, 1352918028487112658469168905298379848, 0, 0, 0, 0, 2048, 281474976714752, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 17188257792, 0, 0, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 281612415664128, 0, 1332148662789602378197994106156744704, 1665145263667795669406635839021121536, 0, 1332148662789602378197994106156744704, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140192973346289745141451055321055618, 93461982230859830094300703547719938, 0, 0, 0, 0, 124616075343041042046857995675500544, 83077383562027361364571997117349888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5192299334416234364864353215185024, 93461982230859830094300703545622784, 0, 1352918028487112658469163957496054784, 1691106968313803441174837706476225664, 0, 1352918028487112658469163957496054784, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 0, 0, 0, 0, 1665145263667795669406629757347430400, 0, 0, 1332148662789602378197989158354419712, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712, 140192973346289745141451055318434176, 93461982230859830094300703545622784, 0, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 10, 23, 30], [1, 3, 7, 10, 11, 12, 14, 19, 21, 23, 31, 34, 35, 37, 39, 43, 46, 47, 48, 67, 68, 69, 70, 72, 73, 74, 79, 81, 82, 84, 91, 92, 98, 99, 112, 113, 115, 116], #[0, 2, 0, 8, 0, 0, 0, 1691106968313803441174843788149916888, 0, 0, 1352918028487112658469168905298379848, 2048, 281474976714752, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 17188257792, 0, 0, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 281612415664128, 0, 1332148662789602378197994106156744704, 0, 0, 0, 1665145263667795669406635839021121536, 0, 0, 1332148662789602378197994106156744704, 422212465065984, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5192299334416234364864353215185024, 93461982230859830094300703545622784, 1352918028487112658469163957496054784, 1691106968313803441174837706476225664, 0, 1352918028487112658469163957496054784, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 0, 0, 0, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712, 0, 0, 0, 0, 0, 0, 140192973346289745141451055321055618, 93461982230859830094300703547719938, 0, 0, 0, 0, 0, 124616075343041042046857995675500544, 83077383562027361364571997117349888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140192973346289745141451055318434176, 93461982230859830094300703545622784, 0, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 10, 12, 28, 30, 31], [1, 2, 3, 4, 5, 11, 12, 14, 19, 21, 23, 31, 34, 35, 37, 38, 39, 40, 41, 47, 48, 50, 67, 68, 69, 73, 74, 75, 91, 92, 93, 94, 95, 96, 98, 99, 101, 105, 107, 109, 110, 112, 113, 114, 115, 116, 117], #[0, 2, 2367647117147534534232662859025745918, 8, 2367647117147534534232662859025745918, 2367647117147534534232662859025745918, 0, 0, 0, 0, 0, 2048, 281474976714752, 0, 16384, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 8388608, 0, 0, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 281612415664128, 2331300724701011465187346410729635840, 1126449662656512, 2331300724701011465187346410729635840, 2331300724701011465187346410729635840, 0, 0, 0, 0, 0, 140737488355328, 281474976710656, 0, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46730991115429915047150351773335680, 93461982230859830094300703547719936, 186945682881768882900144237939000320, 0, 0, 0, 41538691781013680682285998558150656, 83077383562027361364571997117349888, 166176317184258602628969438797365248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5192299334416234364864353215185024, 93461982230859830094300703545622784, 2367647117147534534232654166011938688, 186945682881768882900144237863502848, 2367647117147534534232654166011938688, 2367647117147534534232654166011938688, 0, 41538691781013680682285998557626368, 83077383562027361364571997115252736, 0, 166176317184258602628969438721867776, 0, 0, 0, 2331300724701011465187337717715828736, 0, 2331300724701011465187337717715828736, 0, 2331300724701011465187337717715828736, 2331300724701011465187337717715828736, 0, 46730991115429915047150351772811392, 93461982230859830094300703545622784, 186945682881768882900144237863502848, 41538691781013680682285998557626368, 83077383562027361364571997115252736, 166176317184258602628969438721867776, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[5, 11, 26, 32], [1, 2, 4, 5, 11, 12, 13, 19, 21, 22, 24, 25, 31, 32, 35, 37, 38, 47, 49, 67, 68, 79, 80, 91, 92, 93, 95, 96, 98, 100, 102, 103, 105, 106, 112, 113, 118, 119], #[0, 2, 4, 0, 16927592097188289878970679689268, 11497987084882611993263103541284, 0, 0, 0, 0, 0, 2048, 4294971392, 562949953429504, 0, 0, 0, 0, 0, 524288, 0, 4297064448, 11408855402054064613470366597120, 0, 16796370453024039569831372521472, 11408855402054064613470366597120, 0, 0, 0, 0, 0, 6442450944, 4294967296, 0, 0, 34359738368, 0, 664695127532081468953214085758976000, 563224831328256, 0, 0, 0, 0, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1012619589301367364749552001690370050, 675079726200911576499701357366738946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 997042691298122203429821094278725632, 664695127532081468953214085758976000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 675079726199702355532181411400253440, 11497987084882611993263065792512, 0, 16927592097188289878970624638976, 11497987084882611993263065792512, 0, 16796370453024039569831317471232, 0, 11408855402054064613470328848384, 0, 16796370453024039569831317471232, 11408855402054064613470328848384, 0, 997042691296308814700398978717974528, 664695127530872543133599319145316352, 0, 0, 0, 0, 0, 1012619589299553533298272117100380160, 675079726199702355532181411400253440, 0, 0, 0, 0, 997042691296308814700398978717974528, 664695127530872543133599319145316352, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow031To055 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 31).take 24

theorem originalWitnessesChecked031To055 :
    (originalWitnessWindow031To055).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked031To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow055To079 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 55).take 24

theorem originalWitnessesChecked055To079 :
    (originalWitnessWindow055To079).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked055To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow079To103 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 79).take 24

theorem originalWitnessesChecked079To103 :
    (originalWitnessWindow079To103).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked079To103

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow103To127 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 103).take 24

theorem originalWitnessesChecked103To127 :
    (originalWitnessWindow103To127).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked103To127

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow127To151 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 127).take 24

theorem originalWitnessesChecked127To151 :
    (originalWitnessWindow127To151).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked127To151

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow151To175 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 151).take 24

theorem originalWitnessesChecked151To175 :
    (originalWitnessWindow151To175).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked151To175

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow175To199 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 175).take 24

theorem originalWitnessesChecked175To199 :
    (originalWitnessWindow175To199).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked175To199

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow199To223 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 199).take 24

theorem originalWitnessesChecked199To223 :
    (originalWitnessWindow199To223).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked199To223

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow223To247 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 223).take 24

theorem originalWitnessesChecked223To247 :
    (originalWitnessWindow223To247).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked223To247

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow247To271 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 247).take 24

theorem originalWitnessesChecked247To271 :
    (originalWitnessWindow247To271).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked247To271

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow271To295 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 271).take 24

theorem originalWitnessesChecked271To295 :
    (originalWitnessWindow271To295).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked271To295

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow295To319 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 295).take 24

theorem originalWitnessesChecked295To319 :
    (originalWitnessWindow295To319).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked295To319

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow319To334 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 319).take 15

theorem originalWitnessesChecked319To334 :
    (originalWitnessWindow319To334).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked319To334

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195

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
      originalWitnessWindow031To055 ++
      originalWitnessWindow055To079 ++
      originalWitnessWindow079To103 ++
      originalWitnessWindow103To127 ++
      originalWitnessWindow127To151 ++
      originalWitnessWindow151To175 ++
      originalWitnessWindow175To199 ++
      originalWitnessWindow199To223 ++
      originalWitnessWindow223To247 ++
      originalWitnessWindow247To271 ++
      originalWitnessWindow271To295 ++
      originalWitnessWindow295To319 ++
      originalWitnessWindow319To334 := by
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
      originalWitnessesChecked031To055,
      originalWitnessesChecked055To079,
      originalWitnessesChecked079To103,
      originalWitnessesChecked103To127,
      originalWitnessesChecked127To151,
      originalWitnessesChecked151To175,
      originalWitnessesChecked175To199,
      originalWitnessesChecked199To223,
      originalWitnessesChecked223To247,
      originalWitnessesChecked247To271,
      originalWitnessesChecked271To295,
      originalWitnessesChecked295To319,
      originalWitnessesChecked319To334, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 34
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial195
