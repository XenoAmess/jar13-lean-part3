module

public import R865MarkedCore146Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 7, 25, 26, 28, 36], [1, 2, 6, 8, 9, 10, 11, 22, 24, 25, 29, 31, 32, 33, 48, 51, 55, 58, 60, 61, 62, 65, 66, 85, 86, 89, 90, 91, 93, 94, 98, 100, 106, 108, 109, 110, 112, 122, 124], #[0, 590627280932763298099515307512041022, 4, 0, 0, 0, 64, 0, 2147483904, 48422703193487573512, 590626961544233162471404383483465272, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 581540734195646340203111310692450304, 2181038080, 0, 0, 0, 536870912, 0, 2147483648, 581540417282996283145760936462123008, 581540417282996283145760936462123008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 1624796302735249313735114752, 0, 0, 0, 324518553658426762811953039540224, 0, 0, 812398151073764781181632512, 0, 1624796302732997513921429504, 812398199496749449645916680, 1624796399580655700710262816, 0, 0, 812398199496467974669206024, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 812398151074046256158343168, 1624796302735249313735114752, 0, 0, 812398151073764781181632512, 1624796302732997513921429504, 2475880078570760549798248448, 0, 9903520314283042199192993792, 37228281722623027242181089444459708416, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 81129638414606681695789005144064, 0, 324518553658426726783156020576256, 37219195178361790508123555577901088768, 37228362852261441848862785233464852480, 0, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 0, 37219195178361790508123555577901088768]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 7, 14, 16, 19, 26, 29], [1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 24, 29, 32, 33, 48, 50, 51, 52, 53, 55, 57, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 91, 92, 93, 95, 96, 98, 100, 110, 111, 113, 114], #[0, 2, 4, 8, 9007199254741008, 0, 64, 0, 144115188075856128, 512, 1024, 4796153459164485519360, 4096, 0, 1064960, 5017514388049000169472, 20769266662302415074269937566547968, 0, 0, 524288, 1048576, 4722366482869647310848, 4194304, 0, 8606711808, 0, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 12884901888, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 10133099161583616, 146366987889541120, 13510798882111488, 9007199254740992, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 149879795598890110976, 5095913050362265763840, 23365415091569838111907222585933824, 0, 7194230188746727751680, 4796153459164485517312, 147573952589676417024, 5017514388049000169472, 20769266662302415074269937566547968, 0, 7083549724304470441984, 4722366482869647310848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 23365420043329395734245926621937664, 1277554120542512443695896199168, 0, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35048122637353857889087240538161152, 23365415091569238592724827025440768, 0, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 14, 15, 26, 28, 29], [1, 3, 4, 6, 7, 12, 16, 22, 24, 26, 27, 29, 48, 50, 52, 53, 55, 56, 61, 63, 67, 69, 91, 92, 93, 95, 96, 98, 100, 106, 108, 110, 111, 113, 114], #[0, 2, 0, 8, 16, 0, 64, 72057594037928064, 0, 0, 0, 0, 18229115874027925252698154068084854792, 0, 0, 0, 12152743916044816624300240946551914504, 0, 0, 0, 0, 0, 4194304, 0, 150994944, 0, 201326592, 134217728, 0, 1267650600228229401497240076288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 1125899906842624, 0, 13510798882111488, 9007199254740992, 0, 36028797018963968, 72057594037927936, 0, 0, 0, 0, 18229115874027925252698154068084854792, 0, 12152743916044816624300240946551914504, 0, 0, 0, 18229115874027925252698154068084854792, 0, 12152743916044816624300240946551914504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 12152743915887617889294789651667615744, 9903520314283042199192993792, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 6, 16, 18, 26, 35], [1, 2, 3, 4, 5, 6, 8, 12, 15, 16, 18, 22, 24, 25, 26, 27, 29, 31, 48, 51, 52, 55, 57, 61, 62, 63, 64, 67, 68, 69, 70, 85, 87, 91, 92, 93, 98, 100, 106, 107, 110, 111, 122, 123], #[0, 590627280932763298099515307512041022, 4, 48422703193487573512, 590626961544233162471404383483465272, 1650586718681023884134975520, 64, 0, 256, 0, 0, 0, 2475880077731299695998638636, 0, 0, 1650586718683275958860154916, 2475880077728766111932811816, 0, 1650586718681023884134975520, 0, 0, 0, 4194304, 0, 581540734195646340203111310692450304, 2181038080, 581540417282996283145760936462123008, 581540417282996283145760936462123008, 0, 536870912, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 146366987889541120, 37219195179174188659197320359082721280, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 812398199496749449645916680, 1650586718683275683948660768, 812398199496467974669206024, 1650586718681023884134975520, 0, 0, 2475880077731299386723207720, 1650586718683275683948660768, 2475880077728766111932811816, 1650586718681023884134975520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219276308812603265879297623064576000, 0, 37219195179174188659197320359082721280, 0, 0, 0, 2475880078570760549798248448, 37228281722623027242181089444459708416, 1277554120542512443695896199168, 0, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 37219195178361790508123555577901088768, 0, 0, 37228362852261441848862785233464852480, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 37219195178361790508123555577901088768, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 6, 14, 16, 18, 26, 29, 36], [1, 2, 3, 4, 5, 6, 8, 9, 12, 15, 16, 18, 22, 24, 25, 26, 27, 29, 31, 48, 50, 51, 52, 53, 55, 57, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 85, 89, 91, 92, 93, 94, 95, 96, 98, 100, 106, 109, 110, 111, 112, 113, 114, 122, 124], #[0, 9086546737116957896403996819590718, 4, 48422703193487573512, 9086544261236879325643447021342264, 1650586718681023884134975520, 64, 0, 256, 37228687384006898867976149385141551688, 0, 0, 825293359048023737138483720, 0, 0, 1650586718683275958860154912, 825293359047742227797836296, 0, 1650586718681023884134975520, 0, 0, 0, 4194304, 0, 581540734195646340203111310688256000, 2181038080, 581540417282996283145760936462123008, 581540417282996283145760936462123008, 0, 536870912, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 37219276310437399569200859313287987200, 146366987889541120, 37219195180798984962515785824562315264, 37219195180798984962515785824562315264, 0, 180143985094819840, 0, 144115188075855872, 37219600827366261692642109576104116224, 0, 0, 812398199496749449645916680, 1650586718683275683948660768, 825293359047742227797836296, 1650586718681023884134975520, 37228687371627498475122346636150309384, 0, 825293359048023702774546952, 1650586718683275683948660768, 825293359047742227797836296, 1650586718681023884134975520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219600827366261692642109576104116224, 0, 0, 0, 37219600827366261692642109576104116224, 0, 2475880078570760549798248448, 42534863224880618321081833083440726016, 1277554120542512443695896199168, 37228687383194500668443371138476670976, 42534949781648165154870654030206468096, 42534863224880618321081833083440726016, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 37219600826553863541532034522926809088, 0, 0, 37219600826553863541532034522926809088, 37228362852261441848862785233464852480, 42534863224880618321081833083440726016, 37228687370815100275589568389485428736, 42534944354519032927763528872445870080, 42534863224880618321081833083440726016, 0, 0, 0, 0, 0, 0, 0, 37219600826553863541532034522926809088, 0, 37219600826553863541532034522926809088]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[9, 15, 27, 35], [1, 3, 4, 6, 7, 35, 37, 39, 40, 42, 48, 50, 52, 55, 56, 61, 63, 85, 87, 91, 92, 93, 102, 104, 106, 107, 110, 111, 122, 123], #[0, 2, 0, 8, 1099511627792, 0, 64, 72057594037928064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 0, 1649267441664, 1099511627776, 0, 20282409603651670428345297797120, 0, 0, 0, 0, 0, 281474976710656, 0, 73183493944770560, 0, 10633986225710898701509024194242805760, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 15954873568599203793996792400646766600, 0, 10636582379091926281688182578858688520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15950979338527662426033897832936636416, 0, 10633986225710898701509024194242805760, 0, 0, 0, 2475880078570760549798248448, 10636582378937183767549634408014151680, 20292313123965953466146444279808, 0, 0, 0, 0, 0, 0, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 15950979338334234294890772090379567104, 10633986225556156196593848060253044736, 0, 0, 15954873568405775651324451612021227520, 10636582378937183767549634408014151680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15950979338334234294890772090379567104, 10633986225556156196593848060253044736, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[9, 14, 15, 27, 28, 29], [1, 3, 4, 6, 7, 12, 16, 35, 37, 39, 40, 42, 48, 50, 52, 53, 55, 56, 61, 63, 67, 69, 91, 92, 93, 95, 96, 102, 104, 106, 108, 110, 111, 113, 114], #[0, 2, 0, 8, 16, 0, 64, 72057594037928064, 0, 0, 0, 0, 18229115874027925252698154068084854792, 0, 0, 0, 12152743916044816624300240946551914504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 0, 1649267441664, 1099511627776, 0, 20282409603651670428345297797120, 0, 0, 0, 0, 0, 281474976710656, 0, 1125899906842624, 0, 13510798882111488, 9007199254740992, 0, 36028797018963968, 72057594037927936, 0, 0, 0, 0, 18229115874027925252698154068084854792, 0, 12152743916044816624300240946551914504, 0, 0, 0, 18229115874027925252698154068084854792, 0, 12152743916044816624300240946551914504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 12152743915887617889294789651667615744, 9903520314283042199192993792, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 0, 0, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 18229115873831426833942184477501423616, 12152743915887617889294789651667615744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[9, 11, 16, 18, 27, 35], [1, 2, 3, 4, 5, 6, 8, 12, 15, 16, 18, 35, 37, 38, 39, 40, 42, 44, 48, 51, 52, 55, 57, 61, 62, 63, 64, 67, 68, 69, 70, 85, 87, 91, 92, 93, 102, 104, 106, 107, 110, 111, 122, 123], #[0, 4661440308648813718471505967316995646, 4, 48422703193487573512, 4661435235570532726983138984029326904, 1650586718681023884134975520, 64, 0, 256, 0, 0, 0, 2475880077731299695998638636, 0, 0, 1650586718683275958860154916, 2475880077728766111932811816, 0, 1650586718681023884134975520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 4652353761911696760575101970497404928, 17867063951360, 4652348691309295847657495537007984640, 4652348691309295847657495537007984640, 0, 4398046511104, 0, 17592186044416, 0, 0, 0, 281474976710656, 0, 0, 146366987889541120, 37219195179174188659197320359082721280, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 812398199496749449645916680, 1650586718683275683948660768, 812398199496467974669206024, 1650586718681023884134975520, 0, 0, 2475880077731299386723207720, 1650586718683275683948660768, 2475880077728766111932811816, 1650586718681023884134975520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219276308812603265879297623064576000, 0, 37219195179174188659197320359082721280, 0, 0, 0, 2475880078570760549798248448, 37228281722623027242181089444459708416, 20292313123965953466146444279808, 0, 0, 0, 0, 0, 0, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 37219276308000205114805251366906232832, 37219195178361790508123555577901088768, 0, 0, 37228362852261441848862785233464852480, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 37219195178361790508123555577901088768, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 9, 15, 27, 29, 36], [1, 3, 4, 6, 7, 9, 10, 12, 14, 16, 19, 20, 35, 37, 39, 40, 42, 48, 50, 55, 56, 58, 61, 63, 65, 67, 69, 85, 89, 91, 92, 93, 94, 95, 96, 102, 104, 106, 109, 110, 111, 112, 113, 114, 122, 124], #[0, 2, 0, 8, 1099511627792, 0, 64, 72057594037928064, 0, 512, 1049600, 0, 4096, 0, 1064960, 0, 20769266662302415074269937566547968, 0, 0, 1572864, 1048576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 0, 1649267441664, 1099511627776, 0, 20282409603651670428345297797120, 0, 0, 0, 0, 0, 281474976710656, 0, 73183493944770560, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 21268296970284940839845399790127939584, 0, 0, 1298076690513787783736183094247424, 0, 23365420043329995253428322182365184, 0, 21273489286950516332645272456110538752, 0, 31153899993453475037452316673310720, 0, 20769266662302415074269937566482432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26585290083101704564081761577693347840, 0, 0, 0, 21268296970284940839557169413976227840, 0, 2475880078570760549798248448, 23365420043329395734245926621937664, 20292313123965953466146444279808, 21273489286331546276109094171241873408, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 0, 0, 0, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 26585290082444048918211403306653188096, 0, 0, 21268296969665970819914479276526665728, 1298076690513785477893173880553472, 23365420043329395734245926621937664, 21273489286331546276109094171241873408, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 0, 0, 0, 0, 0, 0, 26585290082444048918211403306653188096, 0, 21268296969665970819914479276526665728]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[2, 4, 15, 26, 29, 36], [1, 3, 4, 6, 7, 9, 10, 12, 14, 16, 19, 20, 22, 24, 26, 27, 29, 48, 50, 55, 56, 58, 61, 63, 65, 67, 69, 85, 89, 91, 92, 93, 94, 95, 96, 98, 100, 106, 109, 110, 111, 112, 113, 114, 122, 124], #[0, 2, 0, 8, 134217744, 0, 64, 72057594037928064, 0, 512, 1049600, 0, 4096, 0, 1064960, 0, 20769266662302415074269937566547968, 0, 0, 1572864, 1048576, 0, 4194304, 0, 150994944, 0, 201326592, 134217728, 0, 1267650600228229401497240076288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 73183493944770560, 0, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 21268296970284940839845399790127939584, 0, 0, 1298076690513787783736183094247424, 0, 23365420043329995253428322182365184, 0, 21273489286950516332645272456110538752, 0, 31153899993453475037452316673310720, 0, 20769266662302415074269937566482432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26585290083101704564081761577693347840, 0, 0, 0, 21268296970284940839557169413976227840, 0, 2475880078570760549798248448, 23365420043329395734245926621937664, 1277554120542512443695896199168, 21273489286331546276109094171241873408, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 26585290082444048918211403306653188096, 0, 0, 21268296969665970819914479276526665728, 1298076690513785477893173880553472, 23365420043329395734245926621937664, 21273489286331546276109094171241873408, 31153899993452737167689368291246080, 20769266662301824778459578860830720, 0, 0, 0, 0, 0, 0, 0, 26585290082444048918211403306653188096, 0, 21268296969665970819914479276526665728]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[16, 17, 23, 27, 28, 34], [1, 2, 6, 8, 9, 10, 11, 35, 38, 42, 45, 47, 48, 50, 51, 55, 57, 58, 59, 61, 62, 65, 66, 79, 80, 83, 84, 91, 93, 94, 102, 104, 105, 106, 108, 110, 112, 119, 121], #[0, 37228362857174516527097544785084288574, 4, 0, 0, 0, 64, 0, 144115188075856128, 48422703193487573512, 37228281725060221841841429271583657528, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 25387442212050424058347520, 0, 0, 0, 20282409603651670428345297797120, 0, 0, 12693721105989340462317568, 0, 25387442212050149180440576, 281474976710656, 0, 37219276310437399569201140788264697856, 146366987889541120, 0, 0, 0, 36028797018963968, 0, 144115188075855872, 37219195180798984962515785824562315264, 37219195180798984962515785824562315264, 0, 12693769528692568309629448, 25387539057456811033495584, 0, 0, 12693769528692533949891080, 25387539057456536155588640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12693721105989374822055936, 25387442212050424058347520, 0, 0, 12693721105989340462317568, 25387442212050149180440576, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 0, 9903520314283042199192993792, 4661435235532451418396918445668040704, 0, 0, 0, 0, 0, 0, 0, 5070602400912917605986812821504, 0, 20282409603651670423947251286016, 4652348691271214684339384579109421056, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 4661440306134852331314524432480862208, 0, 4661435235532451418396918445668040704, 0, 0, 0, 0, 0, 0, 4652353761873615597256990565922242560, 0, 4652348691271214684339384579109421056, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 6, 18, 25, 26, 28, 35], [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 15, 16, 18, 22, 24, 25, 26, 27, 29, 31, 48, 51, 52, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 85, 86, 87, 89, 90, 91, 92, 93, 98, 100, 106, 107, 108, 110, 111, 122, 123], #[0, 590627280932763298099515307512041022, 4, 48422703193487573512, 590626961544233162471404383483465272, 1650586718681023884134975520, 64, 0, 2147483904, 2437194599257549135450999660, 0, 1624796399724770888786118948, 2475880077731299695998638636, 0, 0, 1650586718683275958860154916, 2475880077728766111932811816, 0, 1650586718681023884134975520, 0, 0, 0, 4194304, 0, 581540734195646340203111310692450304, 2181038080, 581540417282996283145760936462123008, 581540417282996283145760936462123008, 0, 536870912, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 1624796302879364501810970624, 37219195179174188659197320359082721280, 0, 0, 324518553658426762811953039540224, 0, 0, 2437194453989439554988277760, 0, 1624796302879364501810970624, 812398199496749449645916680, 1624796399580655700710262816, 812398199496467974669206024, 1650586718681023884134975520, 2437194599257549135450999336, 1624796399724770888786118688, 2475880077731299386723207720, 1650586718683275683948660768, 2475880077728766111932811816, 1650586718681023884134975520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 812398151074046256158343168, 1624796302879364501810970624, 37219195179174188659197320359082721280, 0, 2437194453989439554988277760, 1624796302879364501810970624, 2475880078570760549798248448, 37228281722623027242181089444459708416, 9903520314283042199192993792, 0, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 81129638414606681695789005144064, 37219195178361790508123555577901088768, 324518553658426726783156020576256, 0, 37228362852261441848862785233464852480, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 37219195178361790508123555577901088768, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 25, 28, 31], [2, 3, 6, 8, 9, 11, 22, 25, 26, 29, 31, 48, 51, 55, 58, 60, 61, 62, 63, 65, 66, 73, 75, 85, 86, 89, 90, 91, 92, 93, 98, 99, 106, 108, 110, 111, 116, 117], #[0, 0, 4, 590627280932366522469547844116152840, 0, 0, 64, 0, 2147483904, 2437194599077405150356179500, 0, 1624796399580655700710262820, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 581540734195249661418550234271711232, 0, 0, 2684354560, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 1624796302735249313735114752, 0, 0, 0, 324518553658426762811953039540224, 0, 0, 2437194453809295569893457920, 0, 1624796302735249313735114752, 48422703193487573512, 1624796399578403900896577568, 590626961543836386841436920137908744, 0, 2437194599074871875565783592, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 581540417282599604361199860091715584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2437194453806762295103062016, 1624796302732997513921429504, 0, 0, 2437194453806762295103062016, 1624796302732997513921429504, 2475880078570760549798248448, 590627280932168134654564121163333632, 324528457178741009825355213570048, 0, 0, 0, 0, 581540734195051322026269704806465536, 581540734195051322026269704806465536, 0, 0, 0, 0, 0, 0, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 590626961543637999026453197189283840, 590626961543637999026453197189283840, 0, 0, 0, 0, 581540417282401264968919330630664192, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[4, 17, 32, 35], [1, 3, 4, 9, 10, 22, 24, 26, 27, 32, 48, 50, 52, 58, 59, 61, 63, 65, 73, 77, 85, 87, 91, 92, 94, 98, 101, 106, 107, 110, 111, 112, 116, 118, 122, 123], #[0, 2, 0, 8, 134217744, 0, 0, 0, 0, 512, 576460752303424512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 150994944, 0, 201326592, 134217728, 0, 0, 0, 0, 332309534247882771867110265891848192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 577586652210266112, 0, 10633986226020383711348383661477068800, 0, 0, 0, 0, 0, 864691128455135232, 576460752303423488, 0, 1298076690513792395422201521635332, 0, 10636582379401411309969782520175132704, 0, 337501850913458338742189598569400320, 0, 0, 0, 0, 0, 0, 0, 415386600897118405179845794945040384, 0, 0, 0, 332309534247882771867110261596880896, 0, 0, 0, 0, 0, 0, 0, 15950979338914518688326060292561698816, 0, 10633986226020383711343880061849698304, 0, 0, 0, 1298076690513792395422201521635332, 10636582379401411309969782520175132704, 0, 337501850913458338742189598569400320, 0, 0, 0, 415386600897118405179845794945040384, 0, 0, 332309534247882771867110261596880896, 0, 0, 0, 0, 15950979338914518688326060292561698816, 10633986226020383711343880061849698304, 0, 0, 1298076690513792395422201521635332, 10636582379401411309969782520175132704, 337501850913458338742189598569400320, 0, 0, 0, 415386600897118405179845794945040384, 0, 332309534247882771867110261596880896, 0, 0, 0, 15950979338914518688326060292561698816, 10633986226020383711343880061849698304, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[7, 10, 12, 26, 27, 32], [1, 6, 7, 9, 10, 22, 24, 29, 32, 33, 35, 37, 42, 43, 45, 46, 61, 65, 73, 77, 91, 93, 94, 98, 100, 101, 102, 104, 110, 112, 116, 118], #[0, 2, 0, 0, 0, 0, 64, 8796093022336, 0, 512, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 8606711808, 0, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 4294967296, 8589934592, 0, 34359738368, 0, 137438953472, 0, 0, 0, 0, 4398046511104, 8796093022208, 0, 105553116266496, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 421876994252886565130849871384805888, 0, 0, 0, 337501850913156033500309633552613888, 0, 0, 0, 0, 0, 0, 0, 415386600896797284259010646156247040, 0, 0, 0, 332309534247580540412206591418302464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 0, 9903520314283042199192993792, 337501850913004880879369653191704576, 0, 0, 0, 316912650057057350374175801344, 0, 1267650600228229401496703205376, 332309534247429424684754758476496896, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 421876994252725965471101142515580928, 0, 337501850913004880879369653191704576, 0, 0, 0, 415386600896636723798593073919819776, 0, 332309534247429424684754758476496896, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[11, 25, 28, 34], [2, 6, 8, 9, 11, 35, 38, 42, 44, 45, 48, 51, 55, 58, 60, 61, 62, 65, 66, 79, 83, 85, 86, 89, 90, 91, 93, 94, 102, 105, 106, 108, 110, 112, 119, 121], #[0, 0, 4, 0, 0, 0, 64, 0, 17592186044672, 48422703193487573512, 0, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 17867063951360, 0, 0, 0, 21990232555520, 0, 17592186044416, 4652348691283908405445373919571738624, 0, 0, 281474976710656, 0, 0, 1624796302735249313735114752, 0, 0, 0, 324518553658426762811953039540224, 0, 0, 2437194453806762295103062016, 0, 1624796302732997513921429504, 48422703193487573512, 1624796399578403900896577568, 0, 0, 48422703193487573512, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4652348691283908405445373919571738624, 0, 0, 0, 4652348691283908405445373919571738624, 0, 2437194453806762295103062016, 1624796302732997513921429504, 0, 0, 2437194453806762295103062016, 1624796302732997513921429504, 2475880078570760549798248448, 0, 324528457178741009825355213570048, 4661435235532451418396918445668040704, 0, 0, 0, 0, 0, 0, 0, 4652353761873615597256990565922242560, 0, 0, 4652348691271214684339384579109421056, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 4661435235532451418396918445668040704, 0, 4661435235532451418396918445668040704, 0, 0, 0, 0, 0, 0, 4652348691271214684339384579109421056, 0, 4652348691271214684339384579109421056, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[9, 11, 20, 26, 27, 31], [1, 2, 3, 4, 5, 6, 8, 22, 25, 26, 28, 29, 35, 37, 38, 39, 40, 42, 44, 61, 62, 63, 64, 73, 74, 75, 76, 91, 92, 93, 98, 99, 100, 102, 104, 110, 111, 116, 117], #[0, 4661440308648813718471505967316995646, 4, 48422703193487573512, 4661435235570532726983138984029326904, 396775629967454621403168, 64, 0, 17592186044672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 396678784561067679809536, 198339392280529461051392, 0, 396678784561067646255104, 1267650600228229401497240076288, 0, 0, 0, 0, 0, 34359738368, 0, 4652353761911696760575101970497404928, 17867063951360, 4652348691309295847657495537007984640, 4652348691309295847657495537007984640, 0, 4398046511104, 0, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 198387814983722952819208, 396775629967454654957600, 198387814983722948624904, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 0, 0, 198339392280529465245696, 396678784561067679809536, 198339392280529461051392, 396678784561067646255104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 590626961543637999026453197189283840, 9903520314283042199192993792, 0, 0, 0, 0, 316912650057057350374175801344, 581540417282401264968919330630664192, 1267650600228229401496703205376, 0, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 0, 0, 0, 0, 0, 590627278456288056083803571365085184, 590626961543637999026453197189283840, 0, 0, 0, 0, 581540734195051322026269704806465536, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 15, 25, 26, 31, 36], [1, 2, 3, 6, 7, 8, 9, 11, 22, 25, 26, 29, 31, 48, 50, 51, 55, 56, 58, 60, 61, 62, 63, 65, 66, 73, 75, 85, 86, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 109, 110, 111, 112, 116, 117, 122, 124], #[0, 405660571473426518142447846949318, 4, 590627280932366522469547844116152840, 0, 0, 64, 324528457178741262026934346318272, 2147483904, 812398199496749449645916680, 0, 1624796399580655700710262816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 581540734195249661418550234271711232, 0, 0, 536870912, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 405648192073033664339698855706624, 1624796302735249313735114752, 0, 0, 0, 324518553658426978984735153324032, 324518553658426978984735153324032, 0, 812398151074046256158343168, 0, 1624796302735249313735114752, 48422703193487573512, 1624796399578403900896577568, 590626961543836386841436920137908744, 0, 812398199496467974669206024, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 581540417282599604361199860091715584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 812398151073764781181632512, 1624796302732997513921429504, 0, 0, 812398151073764781181632512, 1624796302732997513921429504, 2475880078570760549798248448, 590627280932168134654564121163333632, 1277554120542512443695896199168, 37228362852261441848862785233464852480, 0, 0, 0, 316912650057057350374175801344, 581540734195051322026269704806465536, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 0, 0, 37219276308000205114805251366906232832, 9086544261236734057533866558619648, 590626961543637999026453197189283840, 37228281722623027242181089444459708416, 0, 0, 0, 581540417282401264968919330630664192, 581540417282401264968919330630664192, 0, 0, 0, 0, 37219195178361790508123555577901088768, 0, 37219195178361790508123555577901088768]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 15, 25, 26, 32, 36], [1, 2, 6, 7, 8, 9, 11, 22, 25, 29, 31, 32, 48, 50, 51, 55, 56, 58, 60, 61, 62, 65, 66, 73, 77, 85, 86, 89, 90, 91, 93, 94, 98, 100, 101, 106, 109, 110, 112, 116, 118, 122, 124], #[0, 405660571473426518142447846949318, 4, 0, 0, 0, 64, 324528457178741262026934346318272, 2147483904, 48422703193487573512, 0, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 0, 0, 0, 536870912, 0, 2147483648, 581540417282599604361199860091715584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 405648192073033664339698855706624, 1624796302735249313735114752, 0, 0, 0, 324518553658426978984735153324032, 324518553658426978984735153324032, 0, 812398151073764781181632512, 0, 1624796302732997513921429504, 48422703193487573512, 1624796399578403900896577568, 0, 0, 48422703193487573512, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 0, 0, 581540417282599604361199860091715584, 0, 0, 0, 0, 0, 0, 0, 812398151073764781181632512, 1624796302732997513921429504, 0, 0, 812398151073764781181632512, 1624796302732997513921429504, 2475880078570760549798248448, 0, 1277554120542512443695896199168, 9086544261236734057533866558619648, 0, 0, 0, 316912650057057350374175801344, 0, 1267650600228229401496703205376, 581540417282401264968919330630664192, 0, 0, 0, 0, 37219276308000205114805251366906232832, 0, 0, 37219195178361790508123555577901088768, 9086544261236734057533866558619648, 0, 9086544261236734057533866558619648, 0, 0, 0, 581540417282401264968919330630664192, 0, 581540417282401264968919330630664192, 0, 0, 0, 37219195178361790508123555577901088768, 0, 37219195178361790508123555577901088768]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 24, 28, 32], [2, 3, 5, 6, 8, 9, 22, 25, 29, 31, 32, 48, 51, 52, 54, 55, 61, 62, 63, 64, 65, 73, 77, 85, 86, 87, 88, 91, 93, 94, 98, 101, 106, 108, 110, 112, 116, 118], #[0, 0, 4, 2437194599077405150356179500, 0, 1624796399580655700710262820, 64, 0, 2147483904, 590627280932366522469547844116152840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 0, 0, 0, 2684354560, 0, 2147483648, 581540734195249661418550234271711232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 1624796302735249313735114752, 2437194453809295569893457920, 0, 1624796302735249313735114752, 324518553658426762811953039540224, 0, 0, 0, 0, 0, 48422703193487573512, 1624796399578403900896577568, 2437194599074871875565783592, 1624796399578403900896577568, 590626961543836386841436920137908744, 0, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 0, 0, 581540417282599604361199860091715584, 0, 0, 0, 0, 0, 0, 0, 2437194453806762295103062016, 1624796302732997513921429504, 2437194453806762295103062016, 1624796302732997513921429504, 0, 0, 2475880078570760549798248448, 0, 324528457178741009825355213570048, 590627280932168134654564121163333632, 0, 0, 0, 581540734195051322026269704806465536, 0, 0, 581540734195051322026269704806465536, 0, 0, 0, 0, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 590626961543637999026453197189283840, 0, 590626961543637999026453197189283840, 0, 0, 0, 581540417282401264968919330630664192, 0, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[5, 14, 28, 31], [1, 3, 4, 6, 7, 22, 24, 26, 29, 30, 48, 50, 52, 53, 55, 61, 63, 73, 75, 91, 92, 93, 98, 99, 106, 108, 110, 111, 116, 117], #[0, 2, 0, 8, 9007199254741008, 0, 64, 1073741952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 0, 166154133298452377159539588115464192, 0, 0, 1610612736, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 10133099161583616, 0, 13510798882111488, 9007199254740992, 0, 324518553658426762811953039540224, 0, 0, 0, 0, 0, 253125430019210488969238210563538952, 0, 168750286679479957338697972731346952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249231199947669121006343642853408768, 0, 166154133298452377159539588115464192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 168750286679442169183462978647752704, 324528457178741009825355213570048, 0, 0, 0, 0, 249231199947621897341514946329968640, 166154133298414598227676630886645760, 0, 0, 0, 0, 0, 0, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 253125430019163253775194467971629056, 168750286679442169183462978647752704, 0, 0, 0, 0, 249231199947621897341514946329968640, 166154133298414598227676630886645760, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[6, 24, 28, 31], [2, 3, 5, 6, 8, 22, 25, 26, 29, 31, 48, 51, 52, 54, 55, 61, 62, 63, 64, 73, 75, 85, 86, 87, 88, 91, 92, 93, 98, 99, 106, 108, 110, 111, 116, 117], #[0, 0, 4, 48422703193487573512, 0, 1624796399578403900896577568, 64, 0, 2147483904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 2181038080, 581540417282599604361199860091715584, 0, 0, 2684354560, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 1624796302735249313735114752, 2437194453806762295103062016, 0, 1624796302732997513921429504, 324518553658426762811953039540224, 0, 0, 0, 0, 0, 48422703193487573512, 1624796399578403900896577568, 48422703193487573512, 1624796399578403900896577568, 0, 0, 0, 0, 0, 0, 0, 0, 581540417282599604361199860091715584, 0, 581540417282599604361199860091715584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2437194453806762295103062016, 1624796302732997513921429504, 2437194453806762295103062016, 1624796302732997513921429504, 0, 0, 2475880078570760549798248448, 590626961543637999026453197189283840, 324528457178741009825355213570048, 0, 0, 0, 0, 581540734195051322026269704806465536, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0, 405648192073033408478945025720320, 0, 324518553658426726783156020576256, 0, 590626961543637999026453197189283840, 590626961543637999026453197189283840, 0, 0, 0, 0, 581540417282401264968919330630664192, 581540417282401264968919330630664192, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 37 := ⟨[16, 21, 26, 35], [2, 3, 6, 8, 9, 11, 22, 25, 29, 32, 34, 48, 51, 52, 55, 57, 61, 62, 63, 65, 66, 73, 74, 77, 78, 85, 87, 91, 92, 93, 98, 100, 106, 107, 110, 111, 122, 123], #[0, 0, 4, 37228362855549720126930295232909017608, 0, 0, 64, 0, 144115188075856128, 595163444951177607776812, 0, 396775629967454654957604, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 396678784561067679809536, 0, 0, 0, 1267650600228229401497240076288, 0, 0, 595018176841597145055232, 0, 396678784561067679809536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 146366987889541120, 37219276308812603265879297623064576000, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 48422703193487573512, 396775629967454621403168, 37228281723435425441677557419128914440, 0, 595163444951177570028072, 396775629967454621403168, 0, 0, 0, 0, 0, 0, 595018176841597107306496, 396678784561067646255104, 0, 0, 595018176841597107306496, 396678784561067646255104, 0, 0, 0, 0, 0, 0, 37219195179174188659197320359082721280, 0, 37219195179174188659197320359082721280, 0, 0, 0, 2475880078570760549798248448, 37228362854737321927433545783263100928, 1277554120542512443695896199168, 0, 0, 0, 0, 1584563250285286751870879006720, 0, 1267650600228229401496703205376, 0, 0, 0, 0, 0, 37219276308000205114805251366906232832, 37219276308000205114805251366906232832, 0, 0, 37228281722623027242181089444459708416, 37228281722623027242181089444459708416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37219195178361790508123555577901088768, 37219195178361790508123555577901088768, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146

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
    List (BaseCocycleCoordinateWitness 12 125 37) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial146
