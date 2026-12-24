module

public import R865MarkedCore141Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 13, 30, 33], [2, 3, 4, 5, 6, 11, 13, 14, 28, 31, 32, 33, 34, 40, 43, 44, 47, 48, 49, 51, 56, 58, 106, 108, 109, 110, 111, 112, 113, 115, 117, 118, 120, 123, 124, 126], #[0, 0, 4, 8, 1379203853048313588828413087449104, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 0, 0, 0, 0, 2048, 0, 288230376151719936, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 8800387989504, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 17592186044416, 0, 0, 288371113640067072, 43651847381655865428675290730474850222080, 54563479998975011666828378832197631606784, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 0, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 1379203853048313588828413087449104, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 550383467004691728624232636667133952, 0, 373845373814507589254195752883716096, 0, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 54563479998975011666828378832197631606784, 0, 0, 43651847381576637266161026111406329561088, 54563479998975011666828378832197631606784, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 17, 20, 30], [2, 3, 4, 5, 6, 11, 13, 14, 28, 31, 32, 33, 34, 40, 43, 60, 63, 64, 65, 67, 72, 74, 106, 108, 110, 111, 113, 115, 117, 118], #[0, 0, 4, 8, 16, 334903147375496382040217030414565408, 147573952589676412992, 0, 0, 0, 0, 2048, 0, 18889465931478580862976, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 8800387989504, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 18898689303515435630592, 166020696663385964544, 184467440737095516160, 0, 147573952589676412928, 0, 0, 0, 0, 23611832414348226068480, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 554683337840665882754109456355688500, 0, 376766040797433429795244159216386084, 0, 502354721063244573060325545621848112, 334903147375496382040217030414565408, 0, 550383467004691728624232639083053056, 0, 373845373814507589254195755031199744, 0, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[1, 4, 13, 25, 30, 33], [2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 22, 24, 27, 28, 31, 32, 33, 34, 36, 39, 44, 47, 48, 49, 51, 56, 58, 76, 78, 79, 81, 88, 90, 91, 93, 106, 108, 109, 110, 111, 112, 113, 115, 117, 118, 120, 123, 124, 126], #[0, 0, 4, 8, 1379203853048313588828413087449104, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 128, 0, 4194816, 9905938165922272007298221056, 2048, 0, 288230376151719936, 134234112, 32768, 0, 0, 4456448, 134742016, 5242880, 0, 4194304, 0, 150994944, 0, 0, 134217728, 268435456, 0, 0, 373845373814507589254195755031199744, 11141460353568423028142899200, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 0, 0, 0, 0, 17592186044416, 0, 0, 288371113640067072, 43651847381655865428675290730474850222080, 54563479998975011666828378832197631606784, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 0, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13930225545828194860207703176, 0, 11144180436662555943785989128, 12382422707402839940403299456, 0, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 13926825441960528715653840896, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 1379203853048313588828413087449104, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 550383467004691728624232636667133952, 0, 373845373814507589254195752883716096, 0, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 54563479998975011666828378832197631606784, 0, 0, 43651847381576637266161026111406329561088, 54563479998975011666828378832197631606784, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 12, 33, 34], [1, 3, 4, 6, 11, 12, 14, 28, 30, 32, 40, 43, 44, 46, 48, 49, 51, 56, 57, 76, 77, 88, 89, 106, 107, 109, 110, 112, 113, 114, 120, 123, 124, 126, 127, 128, 130, 131], #[0, 2, 0, 8, 55414193137706496953870868571534242350296, 0, 44332417957465536227480366904607770674248, 0, 0, 0, 0, 2048, 144115188075859968, 0, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 2722279704560512577194295192815021326336, 0, 8800387989504, 0, 0, 0, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 17592186044416, 0, 144185556820033536, 0, 43651847382289690728789441460020220788736, 54563479999866328495113893461588810137600, 0, 43651847382289690728789441460020220788736, 0, 0, 0, 0, 216172782113783808, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4593843350611093844868870387423663620482, 3062562233740729229912580258282621370626, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4083419556840768865791442789222263554048, 2722279704560512577194295192815021326336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 3062562233740729229912580258281547628800, 0, 44332417957465536227480364371332980278272, 55414193137706496953870865457717312488576, 0, 44332417957465536227480364371332980278272, 4083419556840768865791442789220921376768, 2722279704560512577194295192813947584512, 0, 0, 0, 0, 0, 54563479999866328495113890347771880275968, 0, 0, 43651847382289690728789438926745430392832, 54563479999866328495113890347771880275968, 0, 43651847382289690728789438926745430392832, 4593843350611093844868870387422321443200, 3062562233740729229912580258281547628800, 0, 4083419556840768865791442789220921376768, 2722279704560512577194295192813947584512, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[6, 26, 32, 35], [1, 2, 3, 4, 5, 7, 8, 9, 28, 31, 32, 36, 38, 44, 46, 47, 49, 50, 52, 53, 76, 77, 78, 79, 80, 88, 90, 94, 95, 97, 98, 106, 108, 109, 110, 111, 113, 116, 120, 122, 124, 125, 127, 129, 130, 132], #[0, 1247848319745127958732500632970, 4, 10719846938837077590906522498162009047130, 70453383647436515418033498191665561652, 47855128515239897265079369211672789028, 0, 128, 1109198506440118917107627853184, 274877907456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 277025390592, 9528851271816696710671630973951088263168, 0, 0, 0, 343597383680, 0, 274877906944, 0, 0, 0, 0, 0, 17592186044416, 0, 1247843559599713226130125225984, 47852207848256971424538320807487602688, 0, 70449083776600541263903621374392926208, 47852207848256971424538320807487602688, 0, 1109194275199750265905516380160, 1109194275199750265905516380160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 528905046081400263933962, 1247848319745123437540687217930, 10719669021540034358453563632864869744714, 1109198506440114413508000482560, 1109198506440114413508000482560, 0, 0, 0, 0, 0, 0, 0, 9528674733723506526532260937067036409856, 0, 9528674733723506526532260937067036409856, 0, 0, 0, 1247843559599708704938311811072, 1247843559599708704938311811072, 0, 1109194275199745762305889009664, 1109194275199745762305889009664, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 47855128515239897265079228474184433696, 10719846938834910666932727001275034501200, 70453383647436515418033339861991161904, 47855128515239897265079228474184433696, 0, 9528851271814530315602881558464377651200, 0, 0, 9528851271814530315602881558464377651200, 0, 0, 0, 70449083776600541263903463044718526464, 0, 47852207848256971424538180069999247360, 0, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 10719669021537867434479768135978163634240, 0, 10719669021537867434479768135978163634240, 9528674733721340131463511521580594233344, 0, 9528674733721340131463511521580594233344, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 14, 23, 36], [1, 3, 7, 10, 11, 12, 14, 15, 17, 19, 20, 23, 24, 25, 44, 46, 48, 56, 59, 76, 77, 78, 79, 81, 82, 84, 85, 87, 94, 95, 106, 107, 120, 121, 127, 128, 133, 134], #[0, 2, 0, 8, 0, 0, 0, 221006751398299396010968200, 0, 0, 176805401118639516809692168, 2048, 33558528, 0, 576460752303439872, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251457105920, 0, 0, 174085318024506601166602240, 50331648, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 21780729939288158224715981086492672917504, 0, 576742227280134144, 0, 0, 0, 0, 0, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 22118353850217528216475095075892957806848, 176805401118639516809167872, 221006751398299396010411136, 0, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 0, 0, 0, 0, 0, 0, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33181518702702562316151399210348223398274, 22121012468468374877434266151960272961794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32671094908932237337073971612146823331840, 21780729939288158224715981086492672917504, 0, 0, 0, 0, 0, 33177530775326292324712642613839436710272, 22118353850217528216475095075892957806848, 0, 0, 0, 0, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 14, 23, 26], [1, 3, 7, 8, 10, 11, 12, 14, 15, 17, 19, 20, 23, 24, 25, 44, 46, 48, 52, 53, 56, 59, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 94, 95, 97, 98], #[0, 2, 0, 8, 0, 0, 0, 680020773533228910772352, 22118353850217528216475095075892957806848, 0, 176805401118639516809167872, 2048, 33558528, 0, 576460752303439872, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251456548864, 0, 0, 174085318024506601166077952, 50331648, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 21780729939288158224715981086492672917504, 0, 576742227280134144, 0, 0, 0, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 22118353850217528216475095075892957806848, 176805401118639516809167872, 680020773533228910772352, 22118353850217528216475095075892957806848, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 0, 0, 0, 0, 0, 0, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 4, 13, 23, 26, 37], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 24, 25, 27, 44, 46, 47, 48, 52, 53, 56, 58, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 94, 95, 96, 97, 98, 106, 109, 120, 123, 127, 129, 133, 135], #[0, 2, 1081374083964237838, 8, 0, 0, 0, 680020773533228910772352, 22118353850217528216475095075892957806848, 0, 176805401118639516809167872, 2048, 33558528, 1080863910568949760, 134234112, 32768, 0, 33685504, 0, 524288, 217606647530633251456548864, 0, 0, 174085318024506601166077952, 16777216, 33554432, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 21780729939288158224715981086492672917504, 1081374083964207104, 43566776790559456112923595556362465050624, 0, 0, 0, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0, 0, 1080863910568919040, 0, 1080863910568919040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 22118353850217528216475095075892957806848, 2720083094132915643089920, 680020773533228910772352, 22118353850217528216475095075892957806848, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 0, 0, 0, 0, 0, 0, 10889035741648294196485086701001684025344, 21778071483296588392970173402003368050688, 43556142966593176785940364818405245583360, 32667107224944882589455260103005052076032, 21778071483296588392970173402003368050688, 0, 0, 0, 0, 0, 0, 0, 55307848407672630515504025528841636152456, 0, 0, 44247342173438443076786892470453685715976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54457141760203535225281586082016615464960, 0, 0, 43566776790559456112923595556362465050624, 0, 0, 0, 55295884625543820541187755704130903999616, 0, 44236707700435056432950208166184425096192, 0, 0, 0, 54445178708241470982425451519406929608704, 0, 43556142966593176785940364818405245583360]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 17, 20, 23, 32, 36], [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 17, 19, 20, 23, 24, 25, 44, 46, 47, 49, 50, 60, 63, 64, 65, 67, 72, 74, 76, 77, 78, 79, 81, 82, 84, 85, 87, 94, 95, 106, 107, 108, 110, 111, 120, 121, 122, 124, 125, 127, 128, 133, 134], #[0, 2, 4, 8, 16, 42870199012492804314963168859292434464, 147573952589676412992, 221006751398299396010968200, 0, 0, 176805401118639516809692168, 2048, 33558528, 18889465931478580862976, 0, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251457105920, 0, 0, 174085318024506601166602240, 50331648, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 0, 24843292173028886094587014278317472743424, 48228973889054404854333564966703988736, 0, 64305298518739206472444753288938651648, 42870199012492804314963168859292434432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 18898689303515435630592, 166020696663385964544, 184467440737095516160, 0, 147573952589676412928, 0, 0, 0, 0, 23611832414348226068480, 0, 18889465931478580854784, 0, 680020773533228910772352, 24840612785590606654358876146721588510976, 176805401118639516809167872, 221006751398299396010411136, 0, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 0, 0, 0, 0, 0, 0, 37260919178385907941475993620395650449408, 24840612785590605294317329080263766966272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 24843292173028886094587014278317472743424, 48228973889054404854333564966703988736, 0, 64305298518739206472444753288938651648, 42870199012492804314963168859292434432, 0, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 24843292173028886094587014278317472743424, 48228973889054404854333564966703988736, 0, 64305298518739206472444753288938651648, 42870199012492804314963168859292434432, 0, 37260919178385907941475993620395650449408, 24840612785590605294317329080263766966272, 0, 0, 0, 0, 37260919178385907941475993620395650449408, 24840612785590605294317329080263766966272, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[1, 4, 20, 29], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 22, 24, 27, 60, 63, 64, 68, 71, 72, 74, 76, 78, 79, 81, 100, 102, 103, 105], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 4194816, 40564821627516163318587674592256, 2048, 0, 18889465931478580862976, 134234112, 32768, 0, 0, 4456448, 134742016, 5242880, 0, 4194304, 0, 150994944, 0, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 18898689303515435630592, 45635421610595888439389847552000, 0, 0, 0, 50706024011785507206482303647744, 0, 0, 40564819209664524089329325178880, 23611832414348226068480, 0, 18889465931478580854784, 0, 57044280413050121545688689935496, 0, 45635424330678982572305490641928, 50706027034100056243055240414336, 0, 40564821627516163318587674592256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57044277012946253879544136073216, 0, 45635421610595888439389847552000, 50706024011785507206482303647744, 0, 40564819209664524089329325178880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 13, 14, 30, 31, 32], [2, 3, 4, 5, 6, 11, 13, 14, 28, 31, 32, 33, 34, 35, 40, 43, 44, 47, 48, 49, 50, 56, 58, 59, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 122, 124, 125], #[0, 0, 4, 8, 1379203853048313588828413087449104, 2920666982925840541048404185186336, 6125836136658487209200333422085965611072, 0, 0, 0, 0, 2048, 0, 288230376151719936, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 4294967296, 176538093190184139370036883783417856, 373845373814507589254195752883716096, 5445265561482644430592502110414058815488, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 17592186044416, 0, 0, 140737488355328, 576742227280134144, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 0, 0, 0, 0, 72057594037927936, 0, 288230376151711744, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 2920666982925840541048404185186336, 6125836136658487209200333422085965611072, 1379203853048313588828413087449104, 2920666982925840541048404185186336, 6125836136658487209200333422085965611072, 176538093190184139370036883783417856, 0, 373845373814507589254195752883716096, 5445265561482644430592502110414058815488, 176538093190184139370036883783417856, 373845373814507589254195752883716096, 5445265561482644430592502110414058815488, 70449083776600541263903463044718526464, 0, 47852207848256971424538180069999247360, 0, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[6, 7, 11, 12, 13, 22], [1, 2, 7, 8, 9, 11, 12, 13, 15, 17, 20, 21, 28, 30, 31, 36, 38, 40, 41, 44, 46, 47, 52, 54, 56, 57, 58, 76, 77, 79, 80, 82, 83, 85, 86], #[0, 2, 4, 0, 0, 0, 0, 128, 20604352594634449064012780929280, 512, 0, 2048, 4096, 288230376151719936, 0, 34769845003340715337688986845570, 0, 23179896668894578851190698803458, 0, 0, 30906528891951673596019171393920, 20604352594634449064012780929280, 0, 0, 0, 0, 0, 0, 268435456, 0, 2200096997376, 277025390592, 0, 0, 0, 0, 343597383680, 0, 274877906944, 0, 3298534883328, 2199023255552, 0, 0, 17592186044416, 0, 144185556820033536, 140737488355328, 0, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 72057594037927936, 144115188075855872, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34769845003340715337688986845570, 23179896668894578851190698803458, 0, 30906528891951673596019171393920, 20604352594634449064012780929280, 0, 34769845003340715337688986845570, 23179896668894578851190698803458, 0, 30906528891951673596019171393920, 20604352594634449064012780929280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[6, 9, 13, 27], [2, 3, 7, 9, 10, 11, 13, 14, 28, 31, 32, 36, 38, 40, 43, 44, 47, 48, 52, 55, 56, 58, 76, 78, 79, 81, 94, 96, 97, 99], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 274877907456, 633827717965789958803719980032, 2048, 0, 288230376151719936, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 277025390592, 8800387989504, 0, 0, 0, 343597383680, 0, 274877906944, 0, 9895604649984, 0, 0, 8796093022208, 17592186044416, 0, 0, 288371113640067072, 713053462628415348613891227648, 0, 0, 0, 792281625142683908332085837824, 0, 0, 633825300114150729545370566656, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 891320228389382295535732393096, 0, 713056182711509481529534317576, 792284647457232944905022604416, 0, 633827717965789958803719980032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 891316828285514629391178530816, 0, 713053462628415348613891227648, 792281625142683908332085837824, 0, 633825300114150729545370566656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[31]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness031
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[6, 11, 23, 31, 32, 37], [2, 3, 4, 5, 6, 7, 9, 10, 15, 19, 20, 23, 28, 31, 32, 33, 35, 36, 38, 44, 47, 48, 49, 50, 52, 54, 76, 78, 79, 81, 82, 84, 85, 87, 94, 96, 106, 108, 109, 110, 111, 112, 113, 116, 117, 119, 120, 122, 123, 124, 125, 127, 129, 133, 135], #[0, 0, 4, 528905046081400263933962, 1379203853048313588828413087449104, 47855128515239897265079228474184433696, 10719669021537867434479768135978163634240, 128, 0, 512, 72115234082106028950587835417856, 0, 0, 0, 0, 81129638342319706188237678216586, 0, 0, 0, 81129638342023400840292916135178, 72115234082401181359435536139648, 0, 0, 72115234082106028950587835417856, 0, 0, 0, 0, 268435456, 0, 0, 277025390592, 9528674733723506526532260937067036409856, 9528851271814530315602881558464377651200, 0, 9528674733721340131463511521580594233344, 343597383680, 0, 274877906944, 0, 0, 0, 0, 0, 17592186044416, 0, 0, 140737488355328, 76321613062116948874790758981609061351424, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138649813305009041624872779786, 0, 138649813305009024032686735370, 72115234082106033454187462788352, 0, 72115234082106028950587835417856, 81129638342023405361484729550090, 0, 81129638342023400840292916135178, 72115234082106033454187462788352, 0, 72115234082106028950587835417856, 0, 0, 0, 0, 0, 0, 76344209938045292444630124282175966674944, 0, 76321613062116948874790758981609061351424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 47855128515239897265079228474184433696, 1190994287816527303016256614397569400896, 1379203853048313588828413087449104, 47855128515239897265079228474184433696, 10719669021537867434479768135978163634240, 9528851271814530315602881558464377651200, 0, 0, 9528674733721340131463511521580594233344, 9528851271814530315602881558464377651200, 0, 9528674733721340131463511521580594233344, 22596875928343569839365282974719279104, 0, 47852207848256971424538180069999247360, 76321613061978299590390796038976638550016, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 77535204225723170463246417936348927230016, 0, 77512607349794826893407052653374207950912, 0, 0, 0, 76344209937906643160230161321951357829120, 0, 76321613061978299590390796038976638550016]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[4, 6, 7, 9, 22, 23], [1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 23, 24, 27, 28, 30, 31, 32, 36, 38, 40, 41, 43, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87], #[0, 2, 10719009680985974241741785931669611480974, 8, 0, 0, 0, 680020773533228910772352, 88402700559319758402486528, 10718894558029063914860459607063527425920, 176805401118639516809167872, 2048, 2199023259648, 0, 16384, 32768, 0, 87042659012253300581072896, 0, 524288, 43521329506126650290470912, 87042659012253300580941824, 0, 174085318024506601166077952, 150994944, 0, 0, 134217728, 268435456, 0, 2200096997376, 9528020504336662298801061419376990748672, 8800387989504, 0, 0, 0, 9527906273805774532593233748449963278336, 0, 9527906273805774532593233748449963278336, 0, 1099511627776, 2199023255552, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44201350279659879201276032, 88402700559319758402617600, 176805401118639516809692160, 44201350279659879201243264, 88402700559319758402486528, 176805401118639516809167872, 43521329506126650290503680, 87042659012253300581072896, 174085318024506601166602240, 43521329506126650290470912, 87042659012253300580941824, 174085318024506601166077952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[33]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness033
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[7, 12, 13, 30, 32, 34], [1, 2, 4, 5, 11, 12, 13, 28, 30, 31, 33, 34, 40, 41, 44, 46, 47, 49, 50, 56, 57, 58, 76, 77, 88, 89, 106, 107, 108, 110, 111, 113, 114, 115, 117, 118, 120, 122, 124, 125, 127, 128, 130, 131], #[0, 2, 4, 0, 4299870835974154129876817272635444, 2920666982925840541048404185186340, 0, 0, 0, 0, 0, 2048, 4096, 288230376151719936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 1073741824, 373845373814507589254195755031199744, 0, 550383467004691728624232638814617600, 373845373814507589254195755031199744, 0, 0, 0, 0, 0, 3298534883328, 2199023255552, 0, 0, 17592186044416, 0, 144185556820033536, 140737488355328, 0, 70449083776600541263903603782206881792, 47852207848256971424538320807487602688, 0, 0, 0, 0, 0, 72057594037927936, 144115188075855872, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4593843350603664391244428683624348385282, 3062562233735776260829619122416411213826, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4083419556833341225555730507366710378496, 2722279704555560817037153671577985875968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81129638414606681695789005144064, 3062562233735157139694248980449241071616, 2920666982925840541048404185186304, 0, 4299870835974154129876817272635392, 2920666982925840541048404185186304, 0, 10384593717069655257060992658440192, 2722279704554941847017510981439462572032, 373845373814507589254195735703846912, 0, 550383467004691728624232610897330176, 373845373814507589254195735703846912, 0, 70449083776600541263901774194858262528, 0, 47852207848256971424537054170092404736, 0, 70449083776600541263901774194858262528, 47852207848256971424537054170092404736, 0, 4593843350602735709541373470673861607424, 3062562233735157139694248980449241071616, 0, 4083419556832412770526266472159193858048, 2722279704554941847017510981439462572032, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 6, 9, 23], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 26, 28, 31, 32, 36, 38, 40, 43, 76, 78, 79, 81, 82, 84, 85, 87], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 274877907456, 157160356549901792720192512, 2048, 0, 67117056, 8796093038592, 32768, 0, 0, 67371008, 174085318024506601166602240, 193428131138340667962425344, 0, 0, 154742504910672534370779136, 83886080, 0, 67108864, 0, 268435456, 0, 0, 277025390592, 8800387989504, 0, 0, 0, 343597383680, 0, 274877906944, 0, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 221006751398299396010968200, 0, 176805401118639516809692168, 196450445687377240899191936, 0, 157160356549901792720192512, 217606647530633251457105920, 0, 174085318024506601166602240, 193428131138340667962425344, 0, 154742504910672534370779136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[7, 14, 35, 36], [1, 3, 11, 12, 14, 28, 30, 32, 40, 41, 44, 46, 48, 56, 59, 76, 77, 78, 88, 90, 94, 95, 106, 107, 109, 113, 116, 120, 121, 127, 128, 129, 130, 132, 133, 134], #[0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2048, 2199023259648, 0, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 2200096997376, 0, 5445265561493785890946070533442201714688, 0, 0, 0, 0, 0, 0, 0, 3298534883328, 2199023255552, 0, 0, 17592186044416, 0, 21780729939288158224715981086492672917504, 0, 576742227280134144, 0, 0, 0, 0, 0, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 22121012468468374877434266081591528784128, 6125836136669631389636995977991096894464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6806571567273515294027331105693055844352, 0, 5445265561493785890946070533403547009024, 0, 0, 0, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 22121012468468374877434266081591528784128, 0, 6125836136669631389636995977991096894464, 0, 0, 0, 6806571567273515294027331105693055844352, 0, 0, 5445265561493785890946070533403547009024, 0, 0, 0, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 22121012468468374877434266081591528784128, 6125836136669631389636995977991096894464, 6806571567273515294027331105693055844352, 0, 5445265561493785890946070533403547009024, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[7, 14, 26, 35], [1, 3, 7, 8, 11, 12, 14, 28, 30, 32, 40, 41, 44, 46, 48, 52, 53, 56, 59, 76, 77, 78, 79, 80, 88, 90, 94, 95, 97, 98, 106, 109, 113, 116, 127, 129, 130, 132], #[0, 2, 0, 8, 0, 0, 0, 33181518702702562316151399210348223398274, 22121012468468374877434266151960272961794, 0, 0, 2048, 2199023259648, 0, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 2200096997376, 0, 5445265561493785890946070533442201714688, 0, 0, 0, 0, 0, 0, 0, 3298534883328, 2199023255552, 0, 0, 17592186044416, 0, 21780729939288158224715981086492672917504, 0, 576742227280134144, 0, 0, 0, 32671094908932237337073971612146823331840, 21780729939288158224715981086492672917504, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 22121012468468374877434266081591528784128, 6125836136669631389636995977991096894464, 33181518702702562316151399122387293176192, 22121012468468374877434266081591528784128, 0, 0, 0, 0, 0, 0, 0, 6806571567273515294027331105693055844352, 0, 5445265561493785890946070533403547009024, 0, 0, 0, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0, 0, 0, 0, 0, 0, 0, 7657284705113683752784306215686001132760, 0, 0, 6125836136669631389636995978029751600200, 0, 0, 0, 6806571567273515294027331105740568920064, 0, 0, 5445265561493785890946070533442201714688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7657284705113683752784306215638488056960, 0, 6125836136669631389636995977991096894464, 6806571567273515294027331105693055844352, 0, 5445265561493785890946070533403547009024, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 18, 20, 21, 25, 30], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 28, 31, 32, 33, 34, 36, 39, 40, 43, 60, 63, 64, 68, 70, 72, 74, 75, 76, 78, 79, 81, 88, 90, 91, 93, 106, 108, 110, 111, 113, 115, 117, 118], #[0, 0, 4, 8, 554683337840665882754115297511221940, 376766040797433429795248832140812836, 0, 128, 0, 1180591620717411303936, 9905938165922272007298221056, 2048, 0, 18889465931478580862976, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254200427955617792, 4294967296, 550383467004691728624238480238575616, 373845373814507589254200427955617792, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 9223372036854775808, 37797378607030871261184, 0, 0, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 4722366482869645213696, 0, 18889465931478580854784, 37778931862957161709568, 13930225545828194860207703176, 0, 11144180436662555943785989128, 12382422707402839940403299456, 0, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 13926825441960528715653840896, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 554683337840665882754115297511221940, 0, 376766040797433429795248832140812836, 0, 554683337840665882754115297511221940, 376766040797433429795248832140812836, 0, 550383467004691728624238480238575616, 0, 373845373814507589254200427955617792, 0, 550383467004691728624238480238575616, 373845373814507589254200427955617792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[17, 18, 25, 30], [2, 3, 4, 5, 6, 7, 9, 10, 28, 31, 32, 33, 34, 36, 39, 60, 63, 64, 65, 67, 68, 70, 76, 78, 79, 81, 88, 90, 91, 93, 106, 108, 110, 111, 113, 115, 117, 118], #[0, 0, 4, 8, 16, 334903147375496382040217030414565408, 147573952589676412992, 128, 0, 1180591620717411303936, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 11141460353568423028142899200, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 1189814992754266079232, 166020696663385964544, 184467440737095516160, 0, 147573952589676412928, 1475739525896764129280, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 13930225545828194860207703176, 0, 11144180436662555943785989128, 12382422707402839940403299456, 0, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 13926825441960528715653840896, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 554683337840665882754109456355688500, 0, 376766040797433429795244159216386084, 0, 502354721063244573060325545621848112, 334903147375496382040217030414565408, 0, 550383467004691728624232639083053056, 0, 373845373814507589254195755031199744, 0, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 18, 21, 25], [2, 3, 7, 9, 10, 11, 13, 14, 28, 31, 32, 36, 39, 40, 42, 60, 63, 64, 68, 70, 72, 75, 76, 78, 79, 81, 88, 90, 91, 93], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 1180591620717411303936, 9905938165922272007298221056, 2048, 0, 4398046519296, 37778931862957161725952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 4400193994752, 11141460353568423028142899200, 0, 0, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 5497558138880, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 1189814992754266079232, 37797378607030871261184, 0, 0, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 42501298345826806923264, 0, 0, 37778931862957161709568, 13930225545828194860207703176, 0, 11144180436662555943785989128, 12382422707402839940403299456, 0, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 13926825441960528715653840896, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 18, 20, 25, 29, 30], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 28, 31, 32, 33, 34, 36, 39, 40, 43, 60, 63, 64, 68, 70, 71, 72, 74, 76, 78, 79, 81, 88, 90, 91, 93, 100, 102, 103, 105, 106, 108, 110, 111, 113, 115, 117, 118], #[0, 0, 4, 8, 554683337840665882754115297511221940, 376766040797433429795248832140812836, 0, 128, 0, 1180591620717411303936, 2417851639229258349413376, 2048, 0, 18889465931478580862976, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254200427955617792, 4294967296, 550383467004691728624238480238575616, 373845373814507589254200427955617792, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 9223372036854775808, 45635421610595888439389847552000, 0, 0, 0, 295147905179352825856, 0, 1180591620717411303424, 40564819209664524089329325178880, 23611832414348226068480, 0, 18889465931478580854784, 0, 3400103867666144553862280, 0, 2720083094132915643089928, 3022314549036572936766592, 0, 2417851639229258349413376, 0, 0, 0, 0, 0, 0, 13926825441960528715385405440, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 57044277012945100958039529226240, 0, 45635421610595888439389847552000, 50706024011785507206482303647744, 0, 40564819209664524089329325178880, 554683337840665882754115297511221940, 0, 376766040797433429795248832140812836, 0, 554683337840665882754115297511221940, 376766040797433429795248832140812836, 0, 550383467004691728624238480238575616, 0, 373845373814507589254200427955617792, 0, 550383467004691728624238480238575616, 373845373814507589254200427955617792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 136) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 136).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141
