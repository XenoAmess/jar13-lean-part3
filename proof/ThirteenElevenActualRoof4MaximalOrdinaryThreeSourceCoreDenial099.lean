module

public import R865MarkedCore099Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial099MaskPermissionsTreeWindow009
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[9, 17, 23, 31], [3, 4, 5, 7, 9, 12, 13, 19, 23, 24, 25, 27, 29, 33, 34, 38, 39, 44, 47, 64, 66, 67, 69, 70, 72, 73, 75, 76, 78, 88, 91, 92, 93, 95, 97, 100, 102, 104, 106, 110, 115, 117, 121, 123], #[0, 0, 0, 8, 129127208515966861330, 26831421896481153423232519897256, 0, 21592150165215602754790667321480, 0, 512, 0, 0, 140737488359424, 67146148428312431567872, 0, 0, 0, 0, 0, 524288, 0, 0, 0, 21550060203879899825444097097728, 74377272105206594666496, 26779118929821346106618031898624, 0, 21550060203879899825444097097728, 0, 66113130760185233539072, 0, 0, 0, 66113130760184696668160, 17179869184, 0, 0, 0, 141012366262272, 18631421461914953356484035846166544384, 0, 0, 0, 0, 158329674399744, 0, 0, 140737488355328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129127208515966861330, 0, 129127208515966861330, 67146148428312431567872, 0, 67146148428312431567872, 74377272105206594666496, 0, 74377272105206594666496, 66113130760184696668160, 0, 66113130760184696668160, 18631421461914953356484035846166544384, 0, 18631421461914953356484035846166544384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10213005324104387267917774880, 0, 0, 21592150165215602754790658932864, 18922190170791267489684210452453654784, 26831421896481153423232510984352, 0, 21592150165215602754790658932864, 0, 26779118929821346106618022985728, 0, 0, 21550060203879899825444088709120, 0, 26779118929821346106618022985728, 0, 21550060203879899825444088709120, 0, 18634098739982106471933915964108701696, 0, 0, 0, 18631421461914424451437953827427319808, 0, 0, 0, 0, 18922190170791267489684210452453654784, 0, 18922190170791267489684210452453654784, 0, 0, 0, 18631421461914424451437953827427319808, 0, 18631421461914424451437953827427319808]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[8, 17, 22, 31], [2, 4, 5, 6, 9, 11, 13, 19, 22, 24, 25, 26, 29, 33, 34, 37, 39, 44, 46, 64, 66, 67, 69, 70, 72, 73, 75, 76, 78, 88, 90, 92, 93, 94, 97, 99, 102, 103, 106, 110, 115, 117, 121, 123], #[0, 0, 4, 0, 129127208515966861330, 16035346813873352045837186236516, 10796075082607801377395333660740, 0, 0, 512, 0, 70368744179712, 0, 67146148428312431567872, 0, 0, 0, 0, 0, 524288, 0, 0, 10775030101939949912722048548864, 0, 74377272105206594666496, 16004088827881396193895983349760, 10775030101939949912722048548864, 0, 0, 66113130760185233539072, 0, 0, 0, 66113130760184696668160, 17179869184, 0, 0, 70506183131136, 0, 18631421461914953356484035846166544384, 0, 0, 0, 0, 87960930222080, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129127208515966861330, 0, 129127208515966861330, 67146148428312431567872, 0, 67146148428312431567872, 74377272105206594666496, 0, 74377272105206594666496, 66113130760184696668160, 0, 66113130760184696668160, 18631421461914953356484035846166544384, 0, 18631421461914953356484035846166544384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10213005324104387267917774880, 0, 10796075082607801377395329466432, 0, 18922190170791267489684210452453654784, 16035346813873352045837181517920, 10796075082607801377395329466432, 0, 0, 16004088827881396193895978631168, 0, 10775030101939949912722044354560, 0, 0, 16004088827881396193895978631168, 10775030101939949912722044354560, 0, 0, 18634098739982106471933915964108701696, 0, 0, 0, 18631421461914424451437953827427319808, 0, 0, 0, 0, 18922190170791267489684210452453654784, 0, 18922190170791267489684210452453654784, 0, 0, 0, 18631421461914424451437953827427319808, 0, 18631421461914424451437953827427319808]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[9, 12, 14, 25], [2, 3, 5, 6, 7, 9, 11, 12, 34, 37, 38, 40, 41, 44, 47, 49, 52, 53, 55, 57, 59, 61, 88, 90, 93, 94, 106, 108, 111, 112], #[0, 0, 4, 8, 0, 32, 5192316665575456194617093738463296, 144115188075856000, 0, 512, 0, 2305843009213696000, 140737488359424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17179869184, 0, 0, 5516815412193254355315988812005376, 141012366262272, 0, 7788445287802241442799043028713472, 5192296858534827628532695352475648, 0, 0, 158329674399744, 0, 0, 140737488355328, 0, 562949953421312, 0, 0, 2310346608841064448, 153122387330596864, 0, 180143985094819840, 0, 144115188075855872, 0, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8194124737861266807130083876143204, 0, 5516836457173922206780662097117252, 0, 0, 7788474998363184291925640607694944, 5192316665575456194617093738463296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8194093479875274851278142673256448, 0, 5516815412193254355315988812005376, 0, 0, 7788445287802241442799043028713472, 5192296858534827628532695352475648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness013
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow014To038 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 14).take 24

theorem originalWitnessesChecked014To038 :
    (originalWitnessWindow014To038).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked014To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow038To062 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 38).take 24

theorem originalWitnessesChecked038To062 :
    (originalWitnessWindow038To062).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked038To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow062To086 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 62).take 24

theorem originalWitnessesChecked062To086 :
    (originalWitnessWindow062To086).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked062To086

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow086To110 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 86).take 24

theorem originalWitnessesChecked086To110 :
    (originalWitnessWindow086To110).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked086To110

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow110To134 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 110).take 24

theorem originalWitnessesChecked110To134 :
    (originalWitnessWindow110To134).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked110To134

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow134To158 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 134).take 24

theorem originalWitnessesChecked134To158 :
    (originalWitnessWindow134To158).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked134To158

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow158To182 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 158).take 24

theorem originalWitnessesChecked158To182 :
    (originalWitnessWindow158To182).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked158To182

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow182To206 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 182).take 24

theorem originalWitnessesChecked182To206 :
    (originalWitnessWindow182To206).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked182To206

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow206To230 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 206).take 24

theorem originalWitnessesChecked206To230 :
    (originalWitnessWindow206To230).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked206To230

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow230To254 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 230).take 24

theorem originalWitnessesChecked230To254 :
    (originalWitnessWindow230To254).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked230To254

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow254To278 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 254).take 24

theorem originalWitnessesChecked254To278 :
    (originalWitnessWindow254To278).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked254To278

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow278To302 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 278).take 24

theorem originalWitnessesChecked278To302 :
    (originalWitnessWindow278To302).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked278To302

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow302To326 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 302).take 24

theorem originalWitnessesChecked302To326 :
    (originalWitnessWindow302To326).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked302To326

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow326To350 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 326).take 24

theorem originalWitnessesChecked326To350 :
    (originalWitnessWindow326To350).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked326To350

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow350To359 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 350).take 9

theorem originalWitnessesChecked350To359 :
    (originalWitnessWindow350To359).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked350To359

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099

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
      originalWitnessWindow014To038 ++
      originalWitnessWindow038To062 ++
      originalWitnessWindow062To086 ++
      originalWitnessWindow086To110 ++
      originalWitnessWindow110To134 ++
      originalWitnessWindow134To158 ++
      originalWitnessWindow158To182 ++
      originalWitnessWindow182To206 ++
      originalWitnessWindow206To230 ++
      originalWitnessWindow230To254 ++
      originalWitnessWindow254To278 ++
      originalWitnessWindow278To302 ++
      originalWitnessWindow302To326 ++
      originalWitnessWindow326To350 ++
      originalWitnessWindow350To359 := by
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
      originalWitnessesChecked014To038,
      originalWitnessesChecked038To062,
      originalWitnessesChecked062To086,
      originalWitnessesChecked086To110,
      originalWitnessesChecked110To134,
      originalWitnessesChecked134To158,
      originalWitnessesChecked158To182,
      originalWitnessesChecked182To206,
      originalWitnessesChecked206To230,
      originalWitnessesChecked230To254,
      originalWitnessesChecked254To278,
      originalWitnessesChecked278To302,
      originalWitnessesChecked302To326,
      originalWitnessesChecked326To350,
      originalWitnessesChecked350To359, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 32
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial099
