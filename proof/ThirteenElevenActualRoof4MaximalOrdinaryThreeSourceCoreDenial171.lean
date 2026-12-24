module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial171MaskPermissionsCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial171MaskPermissionsTreeWindow010
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore171Part004

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[6, 14, 19, 27], [2, 3, 4, 5, 6, 11, 13, 14, 19, 22, 23, 24, 26, 31, 33, 51, 54, 55, 56, 57, 63, 66, 91, 94, 95, 97, 98, 101, 102, 104], #[0, 0, 4, 8, 16, 144115188075855904, 20440865928680199099134406295616, 0, 0, 0, 0, 2048, 0, 8589942784, 73786976294838222848, 0, 0, 0, 0, 524288, 0, 0, 8594128896, 22817710804108129226940733194240, 25353012004564588029934147993600, 0, 20282409603651670423947318394880, 0, 0, 0, 0, 10737418240, 0, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 162129586585337856, 73823005091857170432, 216172782113783808, 144115188075855872, 0, 0, 0, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28425579182070901872233783230552, 0, 0, 22995974169765223986526207082568, 25551082410850248873918007869520, 0, 20440865928680199099134406295616, 28205225855078104183301739118592, 0, 0, 22817710804108129226940733194240, 25353012004564588029934147993600, 0, 20282409603651670423947318394880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[6, 12, 28, 31], [2, 3, 4, 5, 11, 13, 14, 19, 22, 23, 31, 33, 35, 38, 39, 40, 41, 47, 50, 67, 69, 73, 75, 91, 93, 94, 95, 96, 98, 101, 105, 107, 109, 110, 112, 114, 115, 117], #[0, 0, 4, 8, 2150066639631241315251155716014132, 1460422623145748817906468730699812, 0, 0, 0, 0, 0, 2048, 0, 8589942784, 1125899906859008, 0, 0, 0, 0, 524288, 0, 0, 8594128896, 166176317183956371174065780429946880, 0, 0, 0, 0, 0, 0, 0, 10737418240, 0, 8589934592, 0, 34359738368, 0, 0, 1460333491462920270526675993755648, 1126449662656512, 2149935417987077064942016408846336, 1460333491462920270526675993755648, 0, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 233681784213297275720336213432336472, 0, 186945682881461929078757709926367304, 0, 0, 0, 207720079567295406910231851360059392, 0, 166176317183956371174065780429946880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 0, 1460422623145748817906193852792864, 186945682881423559851084394050617408, 2150066639631241315250846478368816, 1460422623145748817906193852792864, 0, 207720079567248183245403154899009536, 0, 0, 166176317183918592242202823259848704, 0, 0, 0, 2149935417987077064941707171201024, 0, 1460333491462920270526401115848704, 0, 2149935417987077064941707171201024, 1460333491462920270526401115848704, 0, 233681784213249314185744568589221968, 0, 186945682881423559851084394050617408, 207720079567248183245403154899009536, 0, 166176317183918592242202823259848704, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[5, 19, 24, 31], [1, 3, 7, 8, 11, 12, 14, 19, 21, 23, 31, 32, 51, 53, 55, 59, 60, 63, 66, 67, 68, 69, 70, 71, 73, 75, 85, 86, 88, 89, 91, 94, 98, 101, 112, 114, 115, 117], #[0, 2, 0, 8, 0, 0, 0, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 4294971392, 0, 73786976294838222848, 0, 0, 0, 0, 524288, 0, 4297064448, 0, 166156034774654950958545491478970368, 0, 0, 0, 0, 0, 0, 0, 6442450944, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 0, 73823005091857170432, 0, 0, 0, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 1328165573307087716480, 696343929582094523413037312, 186922686907599117676157711731917824, 1044515894373141785119555968, 696343929582094523413037312, 0, 207691874341818118124678122445996032, 0, 166153499473454494499742498064171008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 233656233131270117748195455306040456, 0, 0, 186925242015840202701045103532704776, 0, 0, 0, 207694726555668631640831490037121024, 0, 0, 166156034774654950958545491478970368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 233653358634498897095197139530679424, 0, 186922686907599117676157711731917824, 207691874341818118124678122445996032, 0, 166153499473454494499742498064171008, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[15, 16, 21, 26], [2, 3, 4, 5, 6, 7, 9, 10, 19, 22, 23, 24, 25, 27, 30, 51, 54, 55, 56, 58, 59, 61, 67, 69, 70, 72, 73, 75, 76, 78, 91, 93, 95, 96, 98, 100, 102, 103], #[0, 0, 4, 8, 16, 10220432964340099549567203147808, 288230376151711808, 128, 0, 2305843009213694464, 306953821386528012633088, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 340010386766615537516544, 15211807202738752817960488796160, 10141204801825835211973659197440, 0, 377789318629572825055232, 0, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 2323857407723175936, 324259173170675712, 360287970189639680, 0, 288230376151711744, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 431653811324804724688008, 0, 345323049059843888382984, 383692276733159881573504, 0, 306953821386528012633088, 425012983458269286105088, 0, 340010386766615537516544, 377789318629572825055232, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16927592097188289878970679689268, 0, 11497987084882611993263103541284, 0, 15330649446510149324350804721712, 10220432964340099549567203147808, 0, 16796370453024039569831372521472, 0, 11408855402054064613470366597120, 0, 15211807202738752817960488796160, 10141204801825835211973659197440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[9, 21, 26, 33], [2, 3, 4, 5, 7, 9, 10, 19, 22, 23, 24, 25, 27, 30, 35, 38, 39, 43, 45, 67, 69, 70, 72, 73, 75, 76, 78, 79, 81, 91, 93, 94, 95, 96, 98, 100, 102, 103, 105, 108, 112, 114, 118, 120], #[0, 0, 4, 1033017668127734890506, 16927592097188289878970679689268, 11497987084882611993263103541284, 0, 128, 0, 35184372089344, 537169187426423485236480, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 595018176841576649588736, 16796370453024039569831372521472, 11408855402054064613470366597120, 0, 528905046081401740328960, 0, 0, 528905046081401606111232, 0, 0, 0, 0, 34359738368, 0, 0, 35459249995776, 2329150789249174465173062836033683456, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1033017668127734890506, 0, 1033017668127734890506, 537169187426423485236480, 0, 537169187426423485236480, 595018176841576649588736, 0, 595018176841576649588736, 528905046081401606111232, 0, 528905046081401606111232, 2329150789249174465173062836033683456, 0, 2329150789249174465173062836033683456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 0, 11497987084882611993263099346976, 2365497050469812832440405106102370368, 16927592097188289878970674970672, 11497987084882611993263099346976, 0, 16796370453024039569831367802880, 0, 11408855402054064613470362402816, 0, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 2329840391171467381598826252782796800, 0, 0, 2329150789244943224804410946727444480, 0, 0, 0, 2365497050469812832440405106102370368, 0, 2365497050469812832440405106102370368, 0, 0, 0, 2329150789244943224804410946727444480, 0, 2329150789244943224804410946727444480]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 10, 20, 33], [1, 3, 7, 8, 11, 12, 14, 19, 21, 23, 27, 28, 31, 34, 35, 37, 39, 47, 48, 67, 68, 69, 70, 71, 73, 74, 76, 77, 79, 81, 91, 94, 105, 108, 112, 114, 118, 120], #[0, 2, 0, 8, 0, 0, 0, 140192973346289745141451055321055618, 93461982230859830094300703547719938, 0, 0, 2048, 281474976714752, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 17188257792, 0, 0, 0, 124616075343041042046857995675500544, 83077383562027361364571997117349888, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 281612415664128, 0, 1332148662789602378197994106156744704, 0, 0, 0, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5192299334416234364864353215185024, 93461982230859830094300703545622784, 1352918028487112658469163957496054784, 140192973346289745141451055318434176, 93461982230859830094300703545622784, 0, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 124616075343041042046857995672879104, 83077383562027361364571997115252736, 0, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1691106968313803441174843788149916888, 0, 0, 1352918028487112658469168905298379848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1665145263667795669406635839021121536, 0, 0, 1332148662789602378197994106156744704, 0, 0, 0, 1691106968313803441174837706476225664, 0, 1352918028487112658469163957496054784, 0, 0, 0, 1665145263667795669406629757347430400, 0, 1332148662789602378197989158354419712]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow030To054 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 30).take 24

theorem originalWitnessesChecked030To054 :
    (originalWitnessWindow030To054).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked030To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow054To078 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 54).take 24

theorem originalWitnessesChecked054To078 :
    (originalWitnessWindow054To078).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked054To078

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow078To102 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 78).take 24

theorem originalWitnessesChecked078To102 :
    (originalWitnessWindow078To102).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked078To102

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow102To126 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 102).take 24

theorem originalWitnessesChecked102To126 :
    (originalWitnessWindow102To126).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked102To126

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow126To150 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 126).take 24

theorem originalWitnessesChecked126To150 :
    (originalWitnessWindow126To150).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked126To150

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow150To174 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 150).take 24

theorem originalWitnessesChecked150To174 :
    (originalWitnessWindow150To174).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked150To174

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow174To198 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 174).take 24

theorem originalWitnessesChecked174To198 :
    (originalWitnessWindow174To198).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked174To198

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow198To222 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 198).take 24

theorem originalWitnessesChecked198To222 :
    (originalWitnessWindow198To222).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked198To222

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow222To246 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 222).take 24

theorem originalWitnessesChecked222To246 :
    (originalWitnessWindow222To246).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked222To246

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow246To270 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 246).take 24

theorem originalWitnessesChecked246To270 :
    (originalWitnessWindow246To270).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked246To270

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow270To294 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 270).take 24

theorem originalWitnessesChecked270To294 :
    (originalWitnessWindow270To294).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked270To294

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow294To318 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 294).take 24

theorem originalWitnessesChecked294To318 :
    (originalWitnessWindow294To318).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked294To318

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow318To342 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 318).take 24

theorem originalWitnessesChecked318To342 :
    (originalWitnessWindow318To342).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked318To342

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow342To343 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 342).take 1

theorem originalWitnessesChecked342To343 :
    (originalWitnessWindow342To343).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked342To343

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
      originalWitnessWindow030To054 ++
      originalWitnessWindow054To078 ++
      originalWitnessWindow078To102 ++
      originalWitnessWindow102To126 ++
      originalWitnessWindow126To150 ++
      originalWitnessWindow150To174 ++
      originalWitnessWindow174To198 ++
      originalWitnessWindow198To222 ++
      originalWitnessWindow222To246 ++
      originalWitnessWindow246To270 ++
      originalWitnessWindow270To294 ++
      originalWitnessWindow294To318 ++
      originalWitnessWindow318To342 ++
      originalWitnessWindow342To343 := by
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
      originalWitnessesChecked030To054,
      originalWitnessesChecked054To078,
      originalWitnessesChecked078To102,
      originalWitnessesChecked102To126,
      originalWitnessesChecked126To150,
      originalWitnessesChecked150To174,
      originalWitnessesChecked174To198,
      originalWitnessesChecked198To222,
      originalWitnessesChecked222To246,
      originalWitnessesChecked246To270,
      originalWitnessesChecked270To294,
      originalWitnessesChecked294To318,
      originalWitnessesChecked318To342,
      originalWitnessesChecked342To343, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 34
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171
