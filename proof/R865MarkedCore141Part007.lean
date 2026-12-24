module

public import R865MarkedCore141Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[9, 12, 24, 37], [1, 3, 7, 8, 11, 12, 14, 28, 30, 32, 36, 37, 40, 43, 44, 46, 48, 56, 57, 76, 77, 78, 79, 80, 88, 89, 91, 92, 94, 96, 106, 109, 120, 123, 127, 129, 133, 135], #[0, 2, 0, 8, 0, 0, 0, 4593843350611093844868870387423663620482, 3062562233740729229912580258282621370626, 0, 0, 2048, 144115188075859968, 0, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 2722279704560512577194295192815021326336, 0, 8800387989504, 0, 0, 0, 4083419556840768865791442789222263554048, 2722279704560512577194295192815021326336, 0, 0, 9895604649984, 0, 0, 8796093022208, 17592186044416, 0, 144185556820033536, 0, 43651847382289690728789441460020220788736, 0, 0, 0, 0, 0, 0, 0, 216172782113783808, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 3062562233740729229912580258281547628800, 44332417957465536227480364371332980278272, 4593843350611093844868870387422321443200, 3062562233740729229912580258281547628800, 0, 0, 0, 0, 0, 0, 0, 4083419556840768865791442789220921376768, 2722279704560512577194295192813947584512, 0, 4083419556840768865791442789220921376768, 2722279704560512577194295192813947584512, 0, 54563479999866328495113890347771880275968, 0, 43651847382289690728789438926745430392832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55414193137706496953870868571534242350296, 0, 0, 44332417957465536227480366904607770674248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54563479999866328495113893461588810137600, 0, 0, 43651847382289690728789441460020220788736, 0, 0, 0, 55414193137706496953870865457717312488576, 0, 44332417957465536227480364371332980278272, 0, 0, 0, 54563479999866328495113890347771880275968, 0, 43651847382289690728789438926745430392832]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042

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
    ((certificate.witnesses.toList.drop 42).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 42).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness042

def originalWitnessWindow042To043 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 14, 31, 32], [2, 3, 4, 5, 6, 11, 13, 14, 28, 31, 32, 33, 35, 40, 42, 44, 47, 48, 49, 50, 56, 59, 106, 108, 109, 110, 111, 112, 113, 116, 117, 119, 120, 122, 124, 125], #[0, 0, 4, 8, 1379203853048313588828413087449104, 47855128515239897265079228474184433696, 6125836136658487209200333422085965611072, 0, 0, 0, 0, 2048, 0, 4398046519296, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 4400193994752, 5445265561483882370631787490693252907008, 6806571567259588468585370577024915079168, 0, 5445265561482644430592502110414058815488, 0, 0, 0, 0, 5497558138880, 0, 4398046511104, 0, 17592186044416, 0, 0, 47852207848256971424538320807487602688, 576742227280134144, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 0, 0, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 47855128515239897265079228474184433696, 6125836136658487209200333422085965611072, 1379203853048313588828413087449104, 47855128515239897265079228474184433696, 6125836136658487209200333422085965611072, 6806571567259588468585370577024915079168, 0, 0, 5445265561482644430592502110414058815488, 6806571567259588468585370577024915079168, 0, 5445265561482644430592502110414058815488, 70449083776600541263903463044718526464, 0, 47852207848256971424538180069999247360, 0, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043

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
    ((certificate.witnesses.toList.drop 43).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 43).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness043

def originalWitnessWindow043To044 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 14, 32, 35], [2, 3, 4, 5, 11, 13, 14, 28, 31, 32, 40, 42, 44, 47, 48, 49, 50, 56, 59, 76, 78, 88, 90, 106, 108, 109, 110, 111, 113, 116, 120, 122, 124, 125, 127, 129, 130, 132], #[0, 0, 4, 8, 70453383647436515418033498191665561652, 47855128515239897265079369211672789028, 0, 0, 0, 0, 0, 2048, 0, 4398046519296, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 4400193994752, 5445265561483882370631787490693252907008, 0, 0, 0, 0, 0, 0, 0, 5497558138880, 0, 4398046511104, 0, 17592186044416, 0, 0, 47852207848256971424538320807487602688, 576742227280134144, 70449083776600541263903621374392926208, 47852207848256971424538320807487602688, 0, 0, 0, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7657284705101301330076903375745597833304, 0, 6125836136659725451471073706022453379144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6806571567261135893634477302373102387200, 0, 5445265561483882370631787490693252907008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 47855128515239897265079228474184433696, 6125836136658487209200333422085965611072, 70453383647436515418033339861991161904, 47855128515239897265079228474184433696, 0, 6806571567259588468585370577024915079168, 0, 0, 5445265561482644430592502110414058815488, 0, 0, 0, 70449083776600541263903463044718526464, 0, 47852207848256971424538180069999247360, 0, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 7657284705099753527238478020825793429584, 0, 6125836136658487209200333422085965611072, 6806571567259588468585370577024915079168, 0, 5445265561482644430592502110414058815488, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044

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
    ((certificate.witnesses.toList.drop 44).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 44).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness044

def originalWitnessWindow044To045 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[7, 14, 31, 36], [1, 3, 4, 6, 11, 12, 14, 28, 30, 32, 33, 35, 40, 41, 44, 46, 48, 56, 59, 76, 77, 94, 95, 106, 107, 109, 110, 112, 113, 116, 117, 119, 120, 121, 127, 128, 133, 134], #[0, 2, 0, 8, 7657284705113683752784306215686001132760, 0, 6125836136669631389636995978029751600200, 0, 0, 0, 0, 2048, 2199023259648, 0, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 2200096997376, 0, 5445265561493785890946070533442201714688, 6806571567273515294027331105740568920064, 0, 5445265561493785890946070533442201714688, 0, 0, 0, 0, 3298534883328, 2199023255552, 0, 0, 17592186044416, 0, 21780729939288158224715981086492672917504, 0, 576742227280134144, 0, 0, 0, 0, 0, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33181518702702562316151399210348223398274, 22121012468468374877434266151960272961794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32671094908932237337073971612146823331840, 21780729939288158224715981086492672917504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170141264590108326359142532733800022144, 22121012468468374877434266081591528784128, 0, 6125836136669631389636995977991096894464, 7657284705113683752784306215638488056960, 0, 6125836136669631389636995977991096894464, 6806571567273515294027331105693055844352, 0, 0, 5445265561493785890946070533403547009024, 6806571567273515294027331105693055844352, 0, 5445265561493785890946070533403547009024, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0, 0, 0, 0, 0, 33181518702702562316151399122387293176192, 22121012468468374877434266081591528784128, 0, 0, 0, 0, 32671094908932237337073971524185893109760, 21780729939288158224715981016123928739840, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045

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
    ((certificate.witnesses.toList.drop 45).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 45).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness045

def originalWitnessWindow045To046 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[11, 24, 30, 37], [1, 2, 3, 4, 5, 7, 8, 9, 28, 30, 31, 33, 34, 36, 37, 44, 47, 48, 52, 54, 76, 77, 78, 79, 80, 88, 89, 91, 92, 94, 96, 106, 108, 109, 110, 111, 113, 115, 117, 118, 120, 123, 127, 129, 133, 135], #[0, 19502315764159472693588002186, 4, 77535205605065673324865015806386887458906, 554683337840665882754109456355688500, 376766040797433429795244159216386084, 0, 128, 17335391790363975806613456256, 18014398509482496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 19497555618744740091212595200, 373845373814507589254195755031199744, 0, 550383467004691728624232639083053056, 373845373814507589254195755031199744, 0, 17331160549995324604501983232, 17331160549995324604501983232, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 0, 18155135997837312, 76344209938045292444630124282175966674944, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 528905046081400263933962, 19502315764159472624600089866, 77512607349933476706712061677406894686282, 17335391790363975737893979392, 17335391790363975737893979392, 0, 0, 0, 0, 0, 0, 0, 19497555618744740022224683008, 19497555618744740022224683008, 0, 17331160549995324535782506496, 17331160549995324535782506496, 0, 76321613062116948874790758981609061351424, 0, 76321613062116948874790758981609061351424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 376766040797433429795244157068902432, 77535205604927023511560006764762014679120, 554683337840665882754109453939769392, 376766040797433429795244157068902432, 0, 550383467004691728624232636667133952, 0, 373845373814507589254195752883716096, 0, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 76344209937906643160230161321951357829120, 0, 0, 76344209937906643160230161321951357829120, 0, 0, 0, 77512607349794826893407052653374207950912, 0, 77512607349794826893407052653374207950912, 0, 0, 0, 76321613061978299590390796038976638550016, 0, 76321613061978299590390796038976638550016]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046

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
    ((certificate.witnesses.toList.drop 46).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 46).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness046

def originalWitnessWindow046To047 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[4, 7, 11, 22, 30, 37], [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 21, 24, 27, 28, 30, 31, 33, 34, 40, 41, 44, 47, 48, 52, 54, 76, 77, 78, 79, 80, 82, 83, 85, 86, 94, 96, 106, 108, 109, 110, 111, 113, 115, 117, 118, 120, 123, 127, 129, 133, 135], #[0, 2, 4, 8, 554683337840665882754109456355688500, 376766040797433429795244159216386084, 0, 128, 78580178274950896357998848, 18014398509482496, 0, 2048, 2199023259648, 0, 134234112, 32768, 0, 87042659012253300581072896, 0, 134742016, 116056878683004400774938624, 77371252455336267183292416, 0, 0, 150994944, 0, 0, 134217728, 268435456, 0, 2200096997376, 373845373814507589254195755031199744, 0, 550383467004691728624232639083053056, 373845373814507589254195755031199744, 0, 0, 0, 0, 0, 3298534883328, 2199023255552, 0, 0, 17592186044416, 0, 0, 18155135997837312, 43566776789925630812809444826817094483968, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75557863725914323419136, 88402700559319758400389120, 44236707699801228714984418207380705116160, 117870267412426344533852160, 78580178274950896355901440, 0, 130563988518379950868267008, 87042659012253300578844672, 0, 116056878683004400771792896, 77371252455336267181195264, 0, 0, 0, 0, 0, 0, 0, 54445178707449189357282767611074843770880, 0, 43556142965959351485826214088859875016704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81129638414606681695789005144064, 0, 376766040797433429795244139889033216, 44247342172725386894075382988924151398400, 554683337840665882754109428169965568, 376766040797433429795244139889033216, 0, 550383467004691728624232610897330176, 0, 373845373814507589254195735703846912, 0, 550383467004691728624232610897330176, 373845373814507589254195735703846912, 0, 54457141759312218396996071452625436934144, 0, 0, 43566776789846402650295180207748573822976, 0, 0, 0, 55295884624652500312798373707662334361600, 0, 44236707699722000250238698966129867489280, 0, 0, 0, 54445178707350154154139937189082913832960, 0, 43556142965880123323311949751266331066368]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047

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
    ((certificate.witnesses.toList.drop 47).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 47).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness047

def originalWitnessWindow047To048 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 9, 11, 23, 30, 37], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 26, 28, 31, 32, 33, 34, 40, 43, 44, 47, 48, 52, 54, 76, 78, 79, 81, 82, 84, 85, 87, 94, 96, 106, 108, 109, 110, 111, 113, 115, 117, 118, 120, 123, 127, 129, 133, 135], #[0, 0, 4, 8, 554683337840665882754109456355688500, 376766040797433429795244159216386084, 0, 128, 0, 18014398509482496, 157160356549901792720192512, 2048, 0, 67117056, 8796093038592, 32768, 0, 0, 67371008, 174085318024506601166602240, 193428131138340667962425344, 0, 0, 154742504910672534370779136, 83886080, 0, 67108864, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 8800387989504, 550383467004691728624232639083053056, 373845373814507589254195755031199744, 0, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 17592186044416, 0, 0, 18155135997837312, 43651847381655865428675290730474850222080, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 377789318629571617095688, 0, 302231454903657293676552, 196450445687377240898143232, 0, 157160356549901792720192512, 217606647530633251456024576, 0, 174085318024506601166602240, 193428131138340667961376768, 0, 154742504910672534370779136, 0, 0, 0, 0, 0, 0, 54540883123145703300131844252689818976256, 0, 43651847381655865428675290730474850222080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 376766040797433429795244157068902432, 44332417956752480044768857423078236356672, 554683337840665882754109453939769392, 376766040797433429795244157068902432, 0, 550383467004691728624232636667133952, 0, 373845373814507589254195752883716096, 0, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 54563479998975011666828378832197631606784, 0, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 55391594881682980107328532164610703228992, 0, 44332417956752480044768857423078236356672, 0, 0, 0, 54540883123046668096989013549222912327680, 0, 43651847381576637266161026111406329561088]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048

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
    ((certificate.witnesses.toList.drop 48).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 48).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness048

def originalWitnessWindow048To049 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[11, 25, 30, 36], [1, 2, 3, 4, 5, 7, 9, 10, 28, 31, 32, 33, 34, 36, 39, 44, 46, 47, 52, 54, 76, 77, 78, 79, 81, 88, 90, 91, 93, 94, 95, 106, 107, 108, 110, 111, 113, 115, 117, 118, 120, 121, 127, 128, 133, 134], #[0, 77535205605065673324865015806386887458906, 4, 19502315764159472693588002186, 554683337840665882754109456355688500, 376766040797433429795244159216386084, 0, 128, 0, 18014398509482496, 17335391790363975806613456256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 19497555618744740091212595200, 550383467004691728624232639083053056, 373845373814507589254195755031199744, 0, 17331160549995324604501983232, 0, 0, 17331160549995324604501983232, 0, 0, 0, 0, 17592186044416, 0, 76344209938045292444630124282175966674944, 18155135997837312, 0, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 528905046081400263933962, 77512607349933476706712061677406894686282, 19502315764159472624600089866, 17335391790363975737893979392, 0, 17335391790363975737893979392, 0, 0, 0, 0, 0, 0, 19497555618744740022224683008, 0, 19497555618744740022224683008, 17331160549995324535782506496, 0, 17331160549995324535782506496, 76321613062116948874790758981609061351424, 76321613062116948874790758981609061351424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 77535205604927023511560006764762014679120, 376766040797433429795244157068902432, 0, 554683337840665882754109453939769392, 376766040797433429795244157068902432, 0, 550383467004691728624232636667133952, 0, 373845373814507589254195752883716096, 0, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 76344209937906643160230161321951357829120, 76344209937906643160230161321951357829120, 0, 0, 0, 0, 0, 77512607349794826893407052653374207950912, 77512607349794826893407052653374207950912, 0, 0, 0, 0, 76321613061978299590390796038976638550016, 76321613061978299590390796038976638550016, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049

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
    ((certificate.witnesses.toList.drop 49).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 49).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness049

def originalWitnessWindow049To050 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[4, 7, 22, 35], [1, 3, 7, 8, 11, 12, 14, 15, 17, 19, 20, 21, 24, 27, 28, 30, 32, 40, 41, 76, 77, 78, 79, 80, 82, 83, 85, 86, 88, 90, 106, 109, 113, 116, 127, 129, 130, 132], #[0, 2, 0, 8, 0, 0, 0, 132604050838979637603893634, 88402700559319758402617602, 0, 0, 2048, 2199023259648, 0, 134234112, 32768, 0, 87042659012253300581072896, 0, 134742016, 130563988518379950871576576, 87042659012253300581072896, 0, 0, 150994944, 0, 0, 134217728, 268435456, 0, 2200096997376, 0, 5444600947495893433009618629877701804032, 0, 0, 0, 0, 0, 0, 0, 3298534883328, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 88402700559319758402486528, 6125082604588036522777405489711318828032, 132604050838979637603729792, 88402700559319758402486528, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 6805647338432696094709452677346454667264, 0, 5444517870746156875767562141932139315200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7656447447245245011829205673109964719240, 0, 0, 6125166330374880396872915543968922469384, 0, 0, 0, 6805740799776149721606766226284944031744, 0, 0, 5444600947495893433009618629877701804032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7656353255735045653471756862070429058176, 0, 6125082604588036522777405489711318828032, 6805647338432696094709452677346454667264, 0, 5444517870746156875767562141932139315200, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050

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
    ((certificate.witnesses.toList.drop 50).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 50).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness050

def originalWitnessWindow050To051 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 18, 21, 23], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 26, 60, 63, 64, 68, 70, 72, 75, 76, 78, 79, 81, 82, 84, 85, 87], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 1180591620717411303936, 157160356549901792720192512, 2048, 0, 67117056, 37778931862957161725952, 32768, 0, 0, 67371008, 174085318024506601166602240, 193428131138340667962425344, 0, 0, 154742504910672534370779136, 83886080, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 1189814992754266079232, 37797378607030871261184, 0, 0, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 42501298345826806923264, 0, 0, 37778931862957161709568, 221006751398299396010968200, 0, 176805401118639516809692168, 196450445687377240899191936, 0, 157160356549901792720192512, 217606647530633251457105920, 0, 174085318024506601166602240, 193428131138340667962425344, 0, 154742504910672534370779136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051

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
    ((certificate.witnesses.toList.drop 51).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 51).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness051

def originalWitnessWindow051To052 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[6, 17, 20, 23, 28, 30, 35], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 19, 20, 23, 28, 31, 32, 33, 34, 36, 38, 60, 62, 63, 64, 65, 67, 68, 69, 72, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 90, 100, 101, 103, 104, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 127, 129, 130, 132], #[0, 79861992578984520328218568296334, 4, 8, 16, 334903147375496382040217030414565408, 147573952589676412992, 128, 70988437848448433712707783362432, 274877907456, 41208705190449507763416364745728, 25208628698228709141172, 0, 20153067900527685149220, 0, 57949741673425127337046979413128, 0, 0, 0, 46359793338978990850548691371016, 51510881487766732295422755210368, 0, 0, 41208705190449507763416364745728, 0, 0, 0, 0, 268435456, 0, 0, 2147483648, 5445265561493785890946070542238294736896, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 343597383680, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 79861987818839105595616192888832, 20153067900527685140480, 166020696663385964544, 184467440737095516160, 0, 147573952589676412928, 70988433617208065061505671888896, 70988433617208065061505671888896, 0, 0, 25208628698228709130240, 0, 20153067900527685140480, 0, 3400103867666144553862280, 79861992578969532348658679285640, 11144180436662555943785989128, 50706027034100056243055240414336, 70988437848448433712707783362432, 41208705190449507763416364745728, 57949741673423974397949918053512, 0, 46359793338978990850548691371016, 51510881487766732295422755210368, 0, 41208705190449507763416364745728, 6806395029180325109887961077652610088960, 0, 5445265561493785890946070542238294736896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79861987818824117616056303878144, 79861987818824117616056303878144, 0, 70988433617208065061505671888896, 70988433617208065061505671888896, 0, 177917297043232452958865297139302416, 0, 376766040797433429795244159216386080, 6125836136669628669553901853910201532480, 502354721063244573060325545621848112, 334903147375496382040217030414565408, 0, 176538093190184139370036884051853312, 0, 373845373814507589254195755031199744, 5445265561493785890946070542238294736896, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 7657106787816637120227479693040400990272, 0, 6125836136669628669553901853910201532480, 6806395029180325109887961077652610088960, 0, 5445265561493785890946070542238294736896, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052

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
    ((certificate.witnesses.toList.drop 52).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 52).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness052

def originalWitnessWindow052To053 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[4, 17, 19, 20, 22, 30, 35], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 19, 20, 21, 24, 27, 28, 31, 32, 33, 34, 60, 62, 63, 64, 65, 67, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 88, 90, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 127, 129, 130, 132], #[0, 2, 4, 8, 16, 42870199012492804314963168859292434464, 147573952589676412992, 132604050838979637603893634, 88402700559319758402617602, 0, 0, 2048, 9444732965739290431488, 18889465931478580862976, 134234112, 32768, 0, 87042659012253300581072896, 0, 134742016, 130563988518379950871576576, 87042659012253300581072896, 0, 0, 150994944, 0, 0, 134217728, 1339693719140400134842581434398408704, 0, 0, 48228973889054404854333564966703988736, 49691943120934333789713416967415744430080, 64305298518739206472444753288938651648, 42870199012492804314963168859292434432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 9449344651757717815296, 18898689303515435630592, 166020696663385964544, 184467440737095516160, 0, 147573952589676412928, 0, 0, 0, 0, 4722366482869645213696, 9444732965739290427392, 18889465931478580854784, 0, 680020773533228910772352, 88402700559319758402486528, 49681225571181213308717770308116564411392, 132604050838979637603729792, 88402700559319758402486528, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 62101531963976513235793340715332804804608, 0, 49681225571181210588634676175200921321472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 0, 48228973889054404854333564966703988736, 49691943120934333789713416967415744430080, 64305298518739206472444753288938651648, 42870199012492804314963168859292434432, 0, 1339693719140400134842581434398408704, 0, 48228973889054404854333564966703988736, 49691943120934333789713416967415744430080, 64305298518739206472444753288938651648, 42870199012492804314963168859292434432, 0, 0, 0, 0, 0, 0, 0, 0, 62101531963976513235793340715332804804608, 0, 49681225571181210588634676175200921321472, 62101531963976513235793340715332804804608, 0, 49681225571181210588634676175200921321472, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053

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
    ((certificate.witnesses.toList.drop 53).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 53).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness053

def originalWitnessWindow053To054 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[17, 18, 24, 29, 30, 35], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 28, 30, 31, 32, 33, 34, 36, 37, 60, 63, 64, 65, 67, 68, 70, 71, 76, 77, 78, 79, 80, 81, 88, 89, 90, 91, 92, 100, 102, 103, 105, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 127, 129, 130, 132], #[0, 19502315764159472970613393294, 4, 8, 16, 334903147375496382040217030414565408, 147573952589676412992, 128, 17335391790363976081491363712, 1180591620717411303936, 40564821627516163318587674592256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 19497555618744740368237985792, 373845373814507589254195755031199744, 5445265561493785890946070542238294736896, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 17331160549995324879379890176, 17331160549995324879379890176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 1189814992754266079232, 18446744073709551616, 184467440737095516160, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 40564819209664524089329325178880, 0, 0, 0, 0, 3400103867666144553862280, 19502315764159472967123732360, 2720083094132915643089928, 3022314549036572936766592, 17335391790363976081491363712, 40564821627516163318587674592256, 0, 0, 0, 0, 0, 0, 13926825441960528715385405440, 19497555618744740364748324864, 5445265561493785890946070542238294736896, 17331160549995324879379890176, 17331160549995324879379890176, 0, 0, 0, 0, 0, 0, 0, 57044277012945100958039529226240, 0, 45635421610595888439389847552000, 50706024011785507206482303647744, 0, 40564819209664524089329325178880, 177917297043232452958865297139302416, 0, 376766040797433429795244159216386080, 6125836136669628669553901853910201532480, 502354721063244573060325545621848112, 334903147375496382040217030414565408, 0, 176538093190184139370036884051853312, 0, 373845373814507589254195755031199744, 5445265561493785890946070542238294736896, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 7657106787816637120227479693040400990272, 0, 6125836136669628669553901853910201532480, 6806395029180325109887961077652610088960, 0, 5445265561493785890946070542238294736896, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 9, 17, 18, 23, 30], [2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 26, 28, 31, 32, 33, 34, 40, 43, 60, 63, 64, 65, 67, 68, 70, 76, 78, 79, 81, 82, 84, 85, 87, 106, 108, 110, 111, 113, 115, 117, 118], #[0, 0, 4, 8, 16, 334903147375496382040217030414565408, 147573952589676412992, 128, 0, 1180591620717411303936, 157160356549901792720192512, 2048, 0, 67117056, 8796093038592, 32768, 0, 0, 67371008, 174085318024506601166602240, 193428131138340667962425344, 0, 0, 154742504910672534370779136, 83886080, 0, 67108864, 0, 268435456, 0, 0, 373845373814507589254195755031199744, 8800387989504, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 1189814992754266079232, 166020696663385964544, 184467440737095516160, 0, 147573952589676412928, 1475739525896764129280, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 221006751398299396010968200, 0, 176805401118639516809692168, 196450445687377240899191936, 0, 157160356549901792720192512, 217606647530633251457105920, 0, 174085318024506601166602240, 193428131138340667962425344, 0, 154742504910672534370779136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 554683337840665882754109456355688500, 0, 376766040797433429795244159216386084, 0, 502354721063244573060325545621848112, 334903147375496382040217030414565408, 0, 550383467004691728624232639083053056, 0, 373845373814507589254195755031199744, 0, 498460498419343452338927673374932992, 332306998946228968225951782249955328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[1, 4, 9, 13, 25, 30], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 22, 24, 27, 28, 31, 32, 33, 34, 36, 39, 40, 43, 44, 47, 56, 58, 76, 78, 79, 81, 88, 90, 91, 93, 106, 108, 110, 111, 113, 115, 117, 118], #[0, 0, 4, 8, 554683337840665882754115297511221940, 376766040797433429795248832140812836, 0, 128, 0, 4194816, 9905938165922272007298221056, 2048, 0, 18889754166252846194688, 16384, 32768, 0, 0, 4456448, 134742016, 5242880, 0, 4194304, 0, 150994944, 0, 0, 134217728, 268435456, 0, 0, 373845373814507589254200427955617792, 4294967296, 550383467004691728624238480238575616, 373845373814507589254200427955617792, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 9895604649984, 0, 0, 8796093022208, 23622569159689609979908, 0, 0, 18898977679029337071620, 0, 0, 0, 0, 0, 0, 0, 0, 23612192707816057743360, 0, 18889754166252846194688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13930225545828194860207703176, 0, 11144180436662555943785989128, 12382422707402839940403299456, 0, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 13926825441960528715653840896, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 554683337840665882754115297511221940, 0, 376766040797433429795248832140812836, 0, 554683337840665882754115297511221940, 376766040797433429795248832140812836, 0, 550383467004691728624238480238575616, 0, 373845373814507589254200427955617792, 0, 550383467004691728624238480238575616, 373845373814507589254200427955617792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[4, 9, 12, 22, 24, 25], [1, 3, 7, 8, 10, 11, 12, 14, 15, 17, 19, 20, 21, 24, 27, 28, 30, 32, 36, 37, 39, 40, 43, 44, 46, 56, 57, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93], #[0, 2, 0, 8, 0, 0, 0, 680020773533228910772352, 1360041547066457821544704, 0, 6125082604588036522777405489711318828032, 2048, 9444877083126423097344, 0, 16384, 32768, 0, 87042659012253300581072896, 0, 134742016, 130563988518379950871412736, 87042659012253300580941824, 0, 0, 150994944, 0, 0, 134217728, 268435456, 0, 2722279704560512577194295192815021326336, 0, 4294967296, 0, 0, 0, 1361129467686539218941890535414315352064, 2722258935373078437883781070828630704128, 0, 5444517870746156875767562141932139315200, 9895604649984, 0, 0, 8796093022208, 14173080320174941444098, 0, 9449488839514668535810, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14167315624689634646016, 9444877083126423097344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 1360041547066457821544704, 6125082604588036522777405489711318828032, 680020773533228910772352, 1360041547066457821544704, 6125082604588036522777405489711318828032, 130563988518379950871412736, 87042659012253300580941824, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 1361129467686539218941890535414315352064, 2722258935373078437883781070828630704128, 5444517870746156875767562141932139315200, 1361129467686539218941890535414315352064, 2722258935373078437883781070828630704128, 5444517870746156875767562141932139315200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[11, 16, 29, 33], [2, 3, 4, 5, 6, 7, 9, 10, 44, 47, 48, 49, 51, 52, 54, 60, 63, 64, 65, 66, 68, 71, 76, 78, 79, 81, 100, 102, 103, 105, 106, 109, 110, 112, 120, 123, 124, 126], #[0, 0, 4, 8, 16, 73786976294838206496, 85075784027093150693474434154084958272, 128, 0, 18014398509482496, 40564821627516163318587674592256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 0, 18155135997837312, 95704415696513942849076641614975205376, 106338239662793269832307379572194672640, 0, 85070591730234615865845903657755738112, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 1152921504606846976, 0, 0, 83010348331692982272, 45635421610595888439389847552000, 110680464442257309696, 73786976294838206464, 0, 50706024011785507206482303647744, 0, 0, 40564819209664524089329325178880, 0, 0, 0, 0, 57044280413050121545688689935496, 0, 45635424330678982572305490641928, 50706027034100056243055240414336, 0, 40564821627516163318587674592256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57044277012946253879544136073216, 0, 45635421610595888439389847552000, 50706024011785507206482303647744, 0, 40564819209664524089329325178880, 118308512162676412683112867403338350680, 0, 0, 95710257030479794530158738423345578056, 106344730033866438366843042692606197840, 0, 85075784027093150693474434154084958272, 0, 0, 0, 0, 0, 0, 0, 118301291624857512688441942181880528896, 0, 0, 95704415696513942849076641614975205376, 106338239662793269832307379572194672640, 0, 85070591730234615865845903657755738112, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[58]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness058
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 58).take 1

theorem originalWitnessesChecked058To059 :
    (originalWitnessWindow058To059).all originalWitnessChecker = true :=
  OriginalBitwiseWitness058.archivedCoordinatePassed

#print axioms originalWitnessesChecked058To059

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[4, 16, 19, 20, 22, 32, 33, 37], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 19, 20, 21, 24, 27, 44, 47, 48, 49, 50, 51, 60, 62, 63, 65, 66, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 94, 96, 106, 108, 109, 110, 111, 112, 120, 122, 123, 124, 125, 126, 127, 129, 133, 135], #[0, 2, 4, 8, 16, 32, 85740398024985608629926337718584868928, 132604050838979637603893634, 88402700559319758402617602, 0, 0, 2048, 9444732965739290431488, 18889465931478580862976, 134234112, 32768, 0, 87042659012253300581072896, 0, 134742016, 130563988518379950871576576, 87042659012253300581072896, 0, 0, 150994944, 0, 0, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 0, 0, 48228973889054404854333564966703988736, 10717549753123201078740792214823108608, 21435099506246402157481584429646217216, 42870199012492804314963168859292434432, 85740398024985608629926337718584868864, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 9449344651757717815296, 9223372036854775808, 0, 110680464442257309696, 73786976294838206464, 0, 0, 0, 0, 0, 4722366482869645213696, 9444732965739290427392, 18889465931478580854784, 0, 680020773533228910772352, 88402700559319758402486528, 49681225571181213308717770308116564411392, 132604050838979637603729792, 88402700559319758402486528, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 130563988518379950871412736, 87042659012253300580941824, 0, 0, 0, 0, 0, 0, 0, 62101531963976513235793340715332804804608, 0, 49681225571181210588634676175200921321472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 0, 48228973889054404854333564966703988736, 10717549753123201078740792214823108608, 21435099506246402157481584429646217216, 42870199012492804314963168859292434432, 85740398024985608629926337718584868864, 0, 0, 0, 0, 0, 0, 0, 1339693719140400134842581434398408704, 0, 48228973889054404854333564966703988736, 10717549753123201078740792214823108608, 21435099506246402157481584429646217216, 42870199012492804314963168859292434432, 85740398024985608629926337718584868864, 62101531963976513235793340715332804804608, 0, 49681225571181210588634676175200921321472, 0, 0, 0, 62101531963976513235793340715332804804608, 0, 49681225571181210588634676175200921321472]⟩

theorem originalAddress : certificate.witnesses[59]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness059
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 59).take 1

theorem originalWitnessesChecked059To060 :
    (originalWitnessWindow059To060).all originalWitnessChecker = true :=
  OriginalBitwiseWitness059.archivedCoordinatePassed

#print axioms originalWitnessesChecked059To060

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 18, 19, 22], [1, 2, 7, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 24, 26, 60, 62, 63, 68, 70, 72, 73, 76, 77, 79, 80, 82, 83, 85, 86], #[0, 2, 4, 0, 0, 0, 0, 128, 78580178274950896357998848, 1180591620717411303936, 0, 2048, 9444732965739290431488, 67117056, 0, 32768, 0, 87042659012253300581072896, 67371008, 0, 116056878683004400774938624, 77371252455336267183292416, 0, 0, 83886080, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 9449344651757717815296, 1189814992754266079232, 0, 0, 0, 0, 1475739525896764129280, 0, 1180591620717411303424, 0, 14167099448608935641088, 9444732965739290427392, 0, 0, 132604050838979637603893634, 88402700559319758402617602, 0, 117870267412426344536998272, 78580178274950896357998848, 0, 130563988518379950871576576, 87042659012253300581072896, 0, 116056878683004400774938624, 77371252455336267183292416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[60]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness060
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 60).take 1

theorem originalWitnessesChecked060To061 :
    (originalWitnessWindow060To061).all originalWitnessChecker = true :=
  OriginalBitwiseWitness060.archivedCoordinatePassed

#print axioms originalWitnessesChecked060To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 11, 14, 23], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 26, 44, 47, 48, 52, 54, 56, 59, 76, 78, 79, 81, 82, 84, 85, 87], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 18014398509482496, 157160356549901792720192512, 2048, 0, 67117056, 576460752303439872, 32768, 0, 0, 67371008, 174085318024506601166602240, 193428131138340667962425344, 0, 0, 154742504910672534370779136, 83886080, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 0, 18155135997837312, 576742227280134144, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 221006751398299396010968200, 0, 176805401118639516809692168, 196450445687377240899191936, 0, 157160356549901792720192512, 217606647530633251457105920, 0, 174085318024506601166602240, 193428131138340667962425344, 0, 154742504910672534370779136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[61]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness061
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 61).take 1

theorem originalWitnessesChecked061To062 :
    (originalWitnessWindow061To062).all originalWitnessChecker = true :=
  OriginalBitwiseWitness061.archivedCoordinatePassed

#print axioms originalWitnessesChecked061To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 8, 14, 23, 32, 34], [1, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 17, 19, 20, 23, 24, 25, 28, 30, 31, 40, 42, 44, 47, 48, 49, 50, 56, 59, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 89, 106, 107, 108, 110, 111, 113, 114, 120, 122, 124, 125, 127, 128, 130, 131], #[0, 2, 4, 8, 70453383647436515418033498191665561652, 47855128515239897265079369211672789028, 0, 221006751398299396010968200, 0, 0, 176805401118639516809692168, 2048, 33558528, 4398046519296, 576460752303439872, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251457105920, 0, 0, 174085318024506601166602240, 50331648, 33554432, 0, 0, 268435456, 0, 2722279704555560817037153671577985875968, 4400193994752, 0, 0, 0, 0, 0, 0, 0, 0, 5497558138880, 0, 4398046511104, 0, 17592186044416, 0, 0, 47852207848256971424538320807487602688, 576742227280134144, 70449083776600541263903621374392926208, 47852207848256971424538320807487602688, 0, 0, 0, 0, 0, 648518346341351424, 0, 0, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 75557863725914323419136, 3062541302289065292305741608852010303488, 176805401118639516800778240, 221006751398299396000972800, 0, 176805401118639516800778240, 217606647530633251447111680, 0, 174085318024506601157689344, 217606647530633251447111680, 0, 174085318024506601157689344, 4083388403052190016589959324387392880640, 2722258935368126677726639549591595253760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81129638414606681695789005144064, 3062562233735157139694248980449241071616, 47855128515239897265078102574277591040, 0, 70453383647436515418031651012130897920, 47855128515239897265078102574277591040, 0, 4083419556832412770526266472159193858048, 2722279704554941847017510981439462572032, 0, 0, 0, 0, 0, 70449083776600541263901774194858262528, 0, 47852207848256971424537054170092404736, 0, 70449083776600541263901774194858262528, 47852207848256971424537054170092404736, 0, 4593811953432669256755557200328870854656, 3062541302288446171170371466885913903104, 0, 4083388403051261561560495289181218537472, 2722258935367507707706996859454145691648, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[62]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness062
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 62).take 1

theorem originalWitnessesChecked062To063 :
    (originalWitnessWindow062To063).all originalWitnessChecker = true :=
  OriginalBitwiseWitness062.archivedCoordinatePassed

#print axioms originalWitnessesChecked062To063

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 9, 23, 34], [1, 3, 7, 10, 11, 12, 14, 15, 17, 19, 20, 23, 24, 25, 28, 30, 32, 40, 43, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 89, 106, 107, 113, 114, 127, 128, 130, 131], #[0, 2, 0, 8, 0, 0, 0, 221006751398299396010968200, 0, 0, 176805401118639516809692168, 2048, 33558528, 0, 8796093038592, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251457105920, 0, 0, 174085318024506601166602240, 50331648, 33554432, 0, 0, 268435456, 0, 2722279704560512577194295192815021326336, 0, 8800387989504, 0, 0, 0, 0, 0, 0, 0, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 3062541302294018261388702744718220460288, 176805401118639516809167872, 221006751398299396010411136, 0, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 4083388403059617656825671606242946056192, 2722258935373078437883781070828630704128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4593843350611093844868870387423663620482, 3062562233740729229912580258282621370626, 0, 0, 0, 0, 0, 4083419556840768865791442789222263554048, 2722279704560512577194295192815021326336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4593811953441027392083054117077330690432, 3062541302294018261388702744718220460288, 0, 4083388403059617656825671606242946056192, 2722258935373078437883781070828630704128, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[63]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness063
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 63).take 1

theorem originalWitnessesChecked063To064 :
    (originalWitnessWindow063To064).all originalWitnessChecker = true :=
  OriginalBitwiseWitness063.archivedCoordinatePassed

#print axioms originalWitnessesChecked063To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 11, 12, 22], [1, 2, 7, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 24, 26, 44, 46, 47, 52, 54, 56, 57, 76, 77, 79, 80, 82, 83, 85, 86], #[0, 2, 4, 0, 0, 0, 0, 128, 78580178274950896357998848, 18014398509482496, 0, 2048, 144115188075859968, 67117056, 0, 32768, 0, 87042659012253300581072896, 67371008, 0, 116056878683004400774938624, 77371252455336267183292416, 0, 0, 83886080, 0, 67108864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17592186044416, 0, 144185556820033536, 18155135997837312, 0, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 216172782113783808, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132604050838979637603893634, 88402700559319758402617602, 0, 117870267412426344536998272, 78580178274950896357998848, 0, 130563988518379950871576576, 87042659012253300581072896, 0, 116056878683004400774938624, 77371252455336267183292416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[64]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness064
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 64).take 1

theorem originalWitnessesChecked064To065 :
    (originalWitnessWindow064To065).all originalWitnessChecker = true :=
  OriginalBitwiseWitness064.archivedCoordinatePassed

#print axioms originalWitnessesChecked064To065

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141
