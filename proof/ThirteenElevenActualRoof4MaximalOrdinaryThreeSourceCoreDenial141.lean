module

public import R865MarkedCore141Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial141MaskPermissionsTreeWindow009
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore141Part006
public import R865MarkedCore141Part007

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 13, 14, 30, 35, 37], [2, 3, 4, 5, 11, 13, 14, 28, 31, 32, 33, 34, 40, 42, 44, 47, 48, 56, 58, 59, 76, 78, 88, 90, 94, 96, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 120, 123, 127, 129, 130, 132, 133, 135], #[0, 0, 4, 8, 554683337840665882754109456355688500, 376766040797433429795244159216386084, 0, 0, 0, 0, 0, 2048, 0, 8192, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 2147483648, 5445265561483882370631787490693252907008, 550383467004691728624232639083053056, 373845373814507589254195755031199744, 0, 0, 0, 0, 0, 5497558138880, 0, 4398046511104, 0, 17592186044416, 0, 0, 288371113640067072, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 72057594037927936, 0, 288230376151711744, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 850713137840165436442426073372495446104, 0, 680570575175843080839286215329200472136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6806571567261135893634477302372833951744, 0, 5445265561483882370631787490693252907008, 0, 0, 0, 54563479999074046869971209535664538255360, 0, 43651847381655865428675290730474850222080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 376766040797433429795244157068902432, 680570575175842778607831311671906795584, 554683337840665882754109453939769392, 376766040797433429795244157068902432, 0, 176538093190184139370036883783417856, 0, 373845373814507589254195752883716096, 5445265561482644430592502110414058815488, 550383467004691728624232636667133952, 373845373814507589254195752883716096, 0, 54563479998975011666828378832197631606784, 0, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 850713137840165058653107443800878350416, 0, 680570575175842778607831311671906795584, 6806571567259588468585370577024915079168, 0, 5445265561482644430592502110414058815488, 54563479998975011666828378832197631606784, 0, 43651847381576637266161026111406329561088]⟩

theorem originalAddress : certificate.witnesses[65]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness065
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 65).take 1

theorem originalWitnessesChecked065To066 :
    (originalWitnessWindow065To066).all originalWitnessChecker = true :=
  OriginalBitwiseWitness065.archivedCoordinatePassed

#print axioms originalWitnessesChecked065To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 13, 14, 30, 31, 37], [2, 3, 4, 5, 6, 11, 13, 14, 28, 31, 32, 33, 34, 35, 40, 42, 44, 47, 48, 56, 58, 59, 76, 78, 94, 96, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 123, 127, 129, 133, 135], #[0, 0, 4, 8, 177917297043232452958865297139302416, 376766040797433429795244159216386080, 6125836136659725149239618802365159702592, 0, 0, 0, 0, 2048, 0, 8192, 576460752303439872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 2147483648, 5445265561483882370631787490693252907008, 176538093190184139370036884051853312, 373845373814507589254195755031199744, 5445265561483882370631787490693252907008, 0, 0, 0, 0, 5497558138880, 0, 4398046511104, 0, 17592186044416, 0, 0, 288371113640067072, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 72057594037927936, 0, 288230376151711744, 576460752303423488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55414193136914212306413635626629219745880, 0, 44332417956831708509514576945804050694216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54563479999074046869971209553256724299776, 0, 43651847381655865428675290730474850222080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 376766040797433429795244157068902432, 680570575175842778607831311671906795584, 177917297043232452958865296870866960, 376766040797433429795244157068902432, 6125836136658487209200333422085965611072, 176538093190184139370036883783417856, 0, 373845373814507589254195752883716096, 5445265561482644430592502110414058815488, 176538093190184139370036883783417856, 373845373814507589254195752883716096, 5445265561482644430592502110414058815488, 54563479998975011666828378832197631606784, 0, 0, 43651847381576637266161026111406329561088, 0, 0, 0, 55414193136815176725481486275998509957200, 0, 44332417956752480044768857423078236356672, 0, 0, 0, 54563479998975011666828378832197631606784, 0, 43651847381576637266161026111406329561088]⟩

theorem originalAddress : certificate.witnesses[66]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness066
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 66).take 1

theorem originalWitnessesChecked066To067 :
    (originalWitnessWindow066To067).all originalWitnessChecker = true :=
  OriginalBitwiseWitness066.archivedCoordinatePassed

#print axioms originalWitnessesChecked066To067

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 9, 11, 13, 25, 37], [2, 3, 7, 9, 10, 11, 13, 14, 28, 31, 32, 36, 39, 40, 42, 43, 44, 47, 48, 52, 54, 56, 58, 76, 78, 79, 81, 88, 90, 91, 93, 94, 96, 106, 109, 120, 123, 127, 129, 133, 135], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 18014398509482496, 9905938165922272007298221056, 2048, 0, 8192, 8796093038592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 4400193994752, 4294967296, 0, 0, 0, 12379400392853803367466532864, 0, 0, 9903520314283042748948807680, 1099511627776, 0, 4398046511104, 8796093022208, 17592186044416, 0, 0, 140737488355328, 43651847382289690728790017920772524212224, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3400103867666144553862280, 0, 2720083094132915643089928, 12382422707402839940403299456, 0, 9905938165922272007298221056, 0, 0, 0, 0, 0, 0, 13926825441960528715385405440, 0, 11141460353568423028142899200, 12379400392853803367466532864, 0, 9903520314283042748948807680, 54540883123937984925275104621774208237568, 0, 43651847382289690728790017920772524212224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55414193137706496953871517089880583720152, 0, 0, 44332417957465536227480943365360074114120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54563479999866328495114541979935151489024, 0, 0, 43651847382289690728790017920772524212224, 0, 0, 0, 55391594882574300335718490903306553017544, 0, 44332417957465536227480943365360074114120, 0, 0, 0, 54540883123937984925275104621774208237568, 0, 43651847382289690728790017920772524212224]⟩

theorem originalAddress : certificate.witnesses[67]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness067
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 67).take 1

theorem originalWitnessesChecked067To068 :
    (originalWitnessWindow067To068).all originalWitnessChecker = true :=
  OriginalBitwiseWitness067.archivedCoordinatePassed

#print axioms originalWitnessesChecked067To068

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[3, 9, 11, 13, 23, 37], [2, 3, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 26, 28, 32, 40, 43, 44, 47, 48, 52, 54, 56, 58, 76, 78, 79, 81, 82, 84, 85, 87, 94, 96, 106, 109, 120, 123, 127, 129, 133, 135], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 18014398509482496, 157160356549901792720192512, 2048, 0, 8192, 37779508332505692389376, 32768, 0, 0, 67371008, 174085318024506601166602240, 193428131138340667962425344, 0, 0, 154742504910672534370779136, 83886080, 0, 67108864, 0, 42521546838718947051528, 0, 0, 0, 37797955358058674143240, 0, 0, 0, 0, 0, 0, 0, 42501946874068903938048, 0, 0, 37779508332505692389376, 17592186044416, 0, 0, 140737488355328, 43651847382289690728790017920772524212224, 0, 0, 0, 22517998136852480, 0, 18014398509481984, 0, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3400103867666144553862280, 0, 2720083094132915643089928, 196450445687377240899191936, 0, 157160356549901792720192512, 217606647530633251457073152, 0, 174085318024506601166602240, 193428131138340667962425344, 0, 154742504910672534370779136, 0, 0, 0, 0, 0, 0, 54540883123937984925275104621774208237568, 0, 43651847382289690728790017920772524212224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55414193137706496953871517089880583720152, 0, 0, 44332417957465536227480943365360074114120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54563479999866328495114541979935151489024, 0, 0, 43651847382289690728790017920772524212224, 0, 0, 0, 55391594882574300335718490903306553017544, 0, 44332417957465536227480943365360074114120, 0, 0, 0, 54540883123937984925275104621774208237568, 0, 43651847382289690728790017920772524212224]⟩

theorem originalAddress : certificate.witnesses[68]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness068
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 68).take 1

theorem originalWitnessesChecked068To069 :
    (originalWitnessWindow068To069).all originalWitnessChecker = true :=
  OriginalBitwiseWitness068.archivedCoordinatePassed

#print axioms originalWitnessesChecked068To069

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[8, 11, 25, 32, 35, 37], [2, 3, 4, 5, 7, 9, 10, 11, 13, 28, 31, 32, 36, 39, 40, 42, 44, 47, 48, 49, 50, 52, 54, 76, 78, 79, 81, 88, 90, 91, 93, 94, 96, 106, 108, 109, 110, 111, 113, 116, 120, 122, 123, 124, 125, 127, 129, 130, 132, 133, 135], #[0, 0, 4, 528905046081400263933962, 70453383647436515418033498191665561652, 47855128515239897265079369211672789028, 0, 128, 0, 18014398509482496, 17335391790363975737893979392, 554683337840665882754115297511221940, 0, 376766040797433429795248832140812836, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 268435456, 0, 0, 373845373814507589254200427955617792, 2166395068749415486442176512, 0, 0, 0, 17331160549995324604501983232, 0, 0, 17331160549995324535782506496, 550383467004691728624238480238575616, 0, 373845373814507589254200427955617792, 0, 17592186044416, 0, 0, 140737488355328, 76321613062116948874790758981609061351424, 70449083776600541263903621374392926208, 47852207848256971424538320807487602688, 0, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 528905046081400263933962, 0, 528905046081400263933962, 17335391790363975737893979392, 0, 17335391790363975737893979392, 0, 0, 0, 0, 0, 0, 2166395068749415486442176512, 0, 2166395068749415486442176512, 17331160549995324535782506496, 0, 17331160549995324535782506496, 76321613062116948874790758981609061351424, 0, 76321613062116948874790758981609061351424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1379203853048313588828413087449104, 0, 47855128515239897265079228474184433696, 1190994287816527303016256614397569400896, 70453383647436515418033339861991161904, 47855128515239897265079228474184433696, 0, 9528851271814530315602881558464377651200, 0, 0, 9528674733721340131463511521580594233344, 0, 0, 0, 22596875928343569839365282974719279104, 0, 47852207848256971424538180069999247360, 76321613061978299590390796038976638550016, 70449083776600541263903463044718526464, 47852207848256971424538180069999247360, 0, 1190994287816527303016256614397569400896, 0, 1190994287816527303016256614397569400896, 9528674733721340131463511521580594233344, 0, 9528674733721340131463511521580594233344, 76321613061978299590390796038976638550016, 0, 76321613061978299590390796038976638550016]⟩

theorem originalAddress : certificate.witnesses[69]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness069
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 69).take 1

theorem originalWitnessesChecked069To070 :
    (originalWitnessWindow069To070).all originalWitnessChecker = true :=
  OriginalBitwiseWitness069.archivedCoordinatePassed

#print axioms originalWitnessesChecked069To070

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 9, 23, 24], [1, 3, 7, 8, 10, 11, 12, 14, 15, 17, 19, 20, 23, 24, 25, 28, 30, 32, 36, 37, 40, 43, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 91, 92], #[0, 2, 0, 8, 0, 0, 0, 680020773533228910772352, 3062541302294018261388702744718220460288, 0, 176805401118639516809167872, 2048, 33558528, 0, 8796093038592, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251456548864, 0, 0, 174085318024506601166077952, 50331648, 33554432, 0, 0, 268435456, 0, 2722279704560512577194295192815021326336, 0, 8800387989504, 0, 0, 0, 4083388403059617656825671606242946056192, 2722258935373078437883781070828630704128, 0, 0, 9895604649984, 0, 0, 8796093022208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680020773533228910772352, 3062541302294018261388702744718220460288, 176805401118639516809167872, 680020773533228910772352, 3062541302294018261388702744718220460288, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 4083388403059617656825671606242946056192, 2722258935373078437883781070828630704128, 0, 4083388403059617656825671606242946056192, 2722258935373078437883781070828630704128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[70]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness070
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 70).take 1

theorem originalWitnessesChecked070To071 :
    (originalWitnessWindow070To071).all originalWitnessChecker = true :=
  OriginalBitwiseWitness070.archivedCoordinatePassed

#print axioms originalWitnessesChecked070To071

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 136 38 := ⟨[2, 21, 23, 28], [1, 3, 7, 8, 10, 11, 12, 14, 15, 17, 19, 20, 23, 24, 25, 60, 62, 64, 68, 69, 72, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 100, 101, 103, 104], #[0, 2, 0, 8, 0, 0, 0, 680020773533228910772352, 22817712164739972103757184893184, 0, 176805401118639516809167872, 2048, 33558528, 0, 37778931862957161725952, 32768, 0, 33685504, 0, 174085318024506601166602240, 217606647530633251456548864, 0, 0, 174085318024506601166077952, 50331648, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1152921504606846976, 0, 22817710804703036723317790736384, 0, 37797378607030871261184, 0, 0, 0, 34226566207047637555949045022720, 22817710804698425037299363348480, 0, 0, 42501298345826806923264, 0, 0, 37778931862957161709568, 680020773533228910772352, 22817712164739972103757184893184, 176805401118639516809167872, 680020773533228910772352, 22817712164739972103757184893184, 176805401118639516809167872, 217606647530633251456548864, 0, 174085318024506601166077952, 217606647530633251456548864, 0, 174085318024506601166077952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34226566207047637555949045022720, 22817710804698425037299363348480, 0, 34226566207047637555949045022720, 22817710804698425037299363348480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[71]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness071
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 71).take 1

theorem originalWitnessesChecked071To072 :
    (originalWitnessWindow071To072).all originalWitnessChecker = true :=
  OriginalBitwiseWitness071.archivedCoordinatePassed

#print axioms originalWitnessesChecked071To072

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow072To096 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 72).take 24

theorem originalWitnessesChecked072To096 :
    (originalWitnessWindow072To096).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked072To096

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow096To120 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 96).take 24

theorem originalWitnessesChecked096To120 :
    (originalWitnessWindow096To120).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked096To120

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow120To144 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 120).take 24

theorem originalWitnessesChecked120To144 :
    (originalWitnessWindow120To144).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked120To144

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow144To168 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 144).take 24

theorem originalWitnessesChecked144To168 :
    (originalWitnessWindow144To168).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked144To168

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow168To192 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 168).take 24

theorem originalWitnessesChecked168To192 :
    (originalWitnessWindow168To192).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked168To192

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow192To216 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 192).take 24

theorem originalWitnessesChecked192To216 :
    (originalWitnessWindow192To216).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked192To216

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow216To240 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 216).take 24

theorem originalWitnessesChecked216To240 :
    (originalWitnessWindow216To240).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked216To240

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow240To264 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 240).take 24

theorem originalWitnessesChecked240To264 :
    (originalWitnessWindow240To264).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked240To264

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow264To288 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 264).take 24

theorem originalWitnessesChecked264To288 :
    (originalWitnessWindow264To288).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked264To288

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow288To312 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 288).take 24

theorem originalWitnessesChecked288To312 :
    (originalWitnessWindow288To312).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked288To312

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow312To336 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 312).take 24

theorem originalWitnessesChecked312To336 :
    (originalWitnessWindow312To336).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked312To336

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow336To360 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 336).take 24

theorem originalWitnessesChecked336To360 :
    (originalWitnessWindow336To360).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked336To360

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow360To384 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 360).take 24

theorem originalWitnessesChecked360To384 :
    (originalWitnessWindow360To384).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked360To384

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow384To408 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 384).take 24

theorem originalWitnessesChecked384To408 :
    (originalWitnessWindow384To408).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked384To408

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow408To432 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 408).take 24

theorem originalWitnessesChecked408To432 :
    (originalWitnessWindow408To432).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked408To432

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow432To445 :
    List (BaseCocycleCoordinateWitness 13 136 38) :=
  (certificate.witnesses.toList.drop 432).take 13

theorem originalWitnessesChecked432To445 :
    (originalWitnessWindow432To445).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked432To445

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141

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
      originalWitnessWindow031To032 ++
      originalWitnessWindow032To033 ++
      originalWitnessWindow033To034 ++
      originalWitnessWindow034To035 ++
      originalWitnessWindow035To036 ++
      originalWitnessWindow036To037 ++
      originalWitnessWindow037To038 ++
      originalWitnessWindow038To039 ++
      originalWitnessWindow039To040 ++
      originalWitnessWindow040To041 ++
      originalWitnessWindow041To042 ++
      originalWitnessWindow042To043 ++
      originalWitnessWindow043To044 ++
      originalWitnessWindow044To045 ++
      originalWitnessWindow045To046 ++
      originalWitnessWindow046To047 ++
      originalWitnessWindow047To048 ++
      originalWitnessWindow048To049 ++
      originalWitnessWindow049To050 ++
      originalWitnessWindow050To051 ++
      originalWitnessWindow051To052 ++
      originalWitnessWindow052To053 ++
      originalWitnessWindow053To054 ++
      originalWitnessWindow054To055 ++
      originalWitnessWindow055To056 ++
      originalWitnessWindow056To057 ++
      originalWitnessWindow057To058 ++
      originalWitnessWindow058To059 ++
      originalWitnessWindow059To060 ++
      originalWitnessWindow060To061 ++
      originalWitnessWindow061To062 ++
      originalWitnessWindow062To063 ++
      originalWitnessWindow063To064 ++
      originalWitnessWindow064To065 ++
      originalWitnessWindow065To066 ++
      originalWitnessWindow066To067 ++
      originalWitnessWindow067To068 ++
      originalWitnessWindow068To069 ++
      originalWitnessWindow069To070 ++
      originalWitnessWindow070To071 ++
      originalWitnessWindow071To072 ++
      originalWitnessWindow072To096 ++
      originalWitnessWindow096To120 ++
      originalWitnessWindow120To144 ++
      originalWitnessWindow144To168 ++
      originalWitnessWindow168To192 ++
      originalWitnessWindow192To216 ++
      originalWitnessWindow216To240 ++
      originalWitnessWindow240To264 ++
      originalWitnessWindow264To288 ++
      originalWitnessWindow288To312 ++
      originalWitnessWindow312To336 ++
      originalWitnessWindow336To360 ++
      originalWitnessWindow360To384 ++
      originalWitnessWindow384To408 ++
      originalWitnessWindow408To432 ++
      originalWitnessWindow432To445 := by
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
      originalWitnessesChecked031To032,
      originalWitnessesChecked032To033,
      originalWitnessesChecked033To034,
      originalWitnessesChecked034To035,
      originalWitnessesChecked035To036,
      originalWitnessesChecked036To037,
      originalWitnessesChecked037To038,
      originalWitnessesChecked038To039,
      originalWitnessesChecked039To040,
      originalWitnessesChecked040To041,
      originalWitnessesChecked041To042,
      originalWitnessesChecked042To043,
      originalWitnessesChecked043To044,
      originalWitnessesChecked044To045,
      originalWitnessesChecked045To046,
      originalWitnessesChecked046To047,
      originalWitnessesChecked047To048,
      originalWitnessesChecked048To049,
      originalWitnessesChecked049To050,
      originalWitnessesChecked050To051,
      originalWitnessesChecked051To052,
      originalWitnessesChecked052To053,
      originalWitnessesChecked053To054,
      originalWitnessesChecked054To055,
      originalWitnessesChecked055To056,
      originalWitnessesChecked056To057,
      originalWitnessesChecked057To058,
      originalWitnessesChecked058To059,
      originalWitnessesChecked059To060,
      originalWitnessesChecked060To061,
      originalWitnessesChecked061To062,
      originalWitnessesChecked062To063,
      originalWitnessesChecked063To064,
      originalWitnessesChecked064To065,
      originalWitnessesChecked065To066,
      originalWitnessesChecked066To067,
      originalWitnessesChecked067To068,
      originalWitnessesChecked068To069,
      originalWitnessesChecked069To070,
      originalWitnessesChecked070To071,
      originalWitnessesChecked071To072,
      originalWitnessesChecked072To096,
      originalWitnessesChecked096To120,
      originalWitnessesChecked120To144,
      originalWitnessesChecked144To168,
      originalWitnessesChecked168To192,
      originalWitnessesChecked192To216,
      originalWitnessesChecked216To240,
      originalWitnessesChecked240To264,
      originalWitnessesChecked264To288,
      originalWitnessesChecked288To312,
      originalWitnessesChecked312To336,
      originalWitnessesChecked336To360,
      originalWitnessesChecked360To384,
      originalWitnessesChecked384To408,
      originalWitnessesChecked408To432,
      originalWitnessesChecked432To445, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 38
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial141
