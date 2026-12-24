module

public import R865MarkedCore150Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 12, 19, 20, 25, 28], [1, 2, 3, 7, 9, 10, 11, 12, 13, 14, 43, 45, 46, 47, 51, 53, 54, 55, 56, 59, 62, 63, 67, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 93, 94, 96, 97, 99, 101, 102, 104], #[0, 623924159873079711892328445966, 4, 8, 0, 0, 0, 128, 0, 9007199254741504, 1024, 2048, 554599253220575120711147878400, 9444732965739290435584, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 623921779800372345591140712448, 9077567998918656, 18155135997837312, 0, 0, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 554597137600390795110092111872, 554597137600390795110092111872, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 9223372036854775808, 0, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 2361183241434822606848, 0, 9444732965739290427392, 20282409622541136355425832140800, 1700051933833072276949000, 623924159873079597543119157256, 22817712183048365596913914888200, 1511157274518286468401152, 554599253220575120711147878400, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 623921779800372231241931423744, 623921779800372231241931423744, 0, 554597137600390795110092111872, 554597137600390795110092111872, 0, 28522138526395034078626080358400, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 16, 17, 25, 29, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 18, 19, 20, 21, 43, 45, 46, 51, 53, 55, 56, 59, 61, 63, 64, 66, 67, 68, 75, 76, 77, 78, 79, 81, 83, 93, 94, 96, 97, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 21435099506246402157481021479694893088, 73786976294838206528, 128, 295147905179352826112, 9007199254741504, 0, 267396068516910569593098999810, 178264045677940385592794681346, 0, 0, 669846859570200067421281921106214912, 0, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 267395048485750269749732835328, 178263365657166852363883905024, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 178264045677940350408422592512, 24840612785234166965703689877912639520768, 267396068516910525612633888768, 178264045677940350408422592512, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750225769267724288, 178263365657166817179511816192, 0, 267395048485750225769267724288, 178263365657166817179511816192, 0, 0, 0, 0, 0, 0, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 669846859570200067421281921106214912, 0, 24114486944527202427166149164656754688, 24845971560110727206201513066824741683200, 32152649259369603236221532219542339584, 21435099506246402157481021479694893056, 0, 0, 0, 0, 0, 0, 0, 0, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 31050765981542707007077678513768758247424, 0, 24840612785234165605662142811454817959936, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 10, 26, 35], [1, 3, 7, 8, 10, 11, 14, 27, 29, 31, 35, 38, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 274877907968, 445660114194995140742713722888, 0, 0, 356528091356024956742409404424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 10890364969468601111789283351595434639360, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 356526731314477890284587843584, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 445658414143061307670436773888, 0, 0, 356526731314477890284587843584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 11059176924933286107668840381479412305920, 356528091356024816004921049088, 445660114194994991209132345344, 0, 356528091356024816004921049088, 0, 0, 0, 0, 0, 0, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0, 0, 0, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 445658414143061158136855396352, 0, 356526731314477749547099488256, 0, 0, 0, 0, 0, 0, 16590759351088064157222638826493717780482, 11060506234058709438148425884329234665474, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454202901667683925027393017741312, 10890364969468601111789283351595434639360, 0, 0, 0, 0, 0, 16588765387399929161503260572219118458880, 11059176924933286107668840381479412305920, 0, 0, 0, 0, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 10, 23, 26], [1, 3, 7, 8, 10, 11, 12, 14, 27, 29, 31, 35, 38, 39, 40, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 79, 80, 87, 88, 90, 91, 93, 95, 96, 98], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 274877907968, 340010386766614455388160, 11059176924933286107668840381479412305920, 0, 356528091356024816004921049088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 10890364969468601111789283351595434639360, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0, 0, 8796093022208, 0, 4538783999459328, 0, 356526731314477890284587843584, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 445658414143061158136855396352, 0, 0, 356526731314477749547099488256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 11059176924933286107668840381479412305920, 356528091356024816004921049088, 340010386766614455388160, 11059176924933286107668840381479412305920, 356528091356024816004921049088, 0, 0, 0, 0, 0, 0, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 445658414143061158136855396352, 0, 356526731314477749547099488256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 12, 13, 16, 18, 31], [2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 27, 30, 32, 33, 43, 46, 47, 48, 50, 51, 54, 55, 57, 59, 62, 63, 64, 66, 67, 69, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 0, 4, 8, 16, 21435099506246402194375072577067417632, 64, 128, 0, 590295810358705652224, 18014398509483008, 192326573930588852, 0, 153755706028204580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35501883557220603633857244407237214260, 0, 0, 24114486944527202468671956649200844836, 0, 32152649259369603291562608865601126448, 21435099506246402194375072577067417632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 153755706028195840, 140737488355328, 1407374883553280, 0, 1125899906842624, 20266198323167232, 0, 0, 18014398509481984, 192326573930577920, 0, 153755706028195840, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35501883557220603633857244407237214260, 0, 24114486944527202468671956649200844836, 0, 32152649259369603291562608865601126448, 21435099506246402194375072577067417632, 0, 0, 0, 0, 0, 0, 0, 0, 35501883557220603633857244407237214260, 0, 24114486944527202468671956649200844836, 0, 32152649259369603291562608865601126448, 21435099506246402194375072577067417632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 11, 15, 19], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 50, 51, 53, 59, 62, 63, 64, 65, 67, 70], #[0, 0, 4, 8, 16, 36893488147419103264, 1125899906842688, 128, 0, 9007199254741504, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 41505174165846491136, 1189814992754266079232, 55340232221128654848, 36893488147419103232, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[3, 15, 18, 20, 22, 27, 29, 32], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 29, 31, 32, 34, 35, 36, 59, 61, 62, 64, 65, 67, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 99, 100, 102, 103, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 122, 123, 125], #[0, 2, 4, 8, 16, 32, 42537892013546575346736091194315505728, 128, 68719476992, 590295810358705652224, 0, 2048, 10141205411011111502157858213888, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 69256347648, 0, 47852207848256971424537054189419757568, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 4611686018427387904, 0, 55340232221128654848, 36893488147419103232, 0, 737869762948382064640, 0, 590295810358705651712, 0, 2361183241434822606848, 10141204806548201694843270856704, 9444732965739290427392, 0, 340010386766614455388160, 11408856086797204629568884838400, 88402700559319758467514368, 302231454903657293678592, 10141205411011111502157858213888, 78580178274950896423026688, 108803323765316625799053312, 0, 87042659012253300645953536, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 689601926524156794414206543724560, 0, 188383020398716714897622069946613792, 47855128515239897265078102591457460288, 649037107316853453566312041152528, 167451573687748191020108506619445280, 42537892013546575346736091194315505728, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 59150645812428756344219414203950170112, 0, 0, 47852207848256971424537054187272273920, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 3, 16, 18, 24, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 20, 21, 23, 25, 27, 29, 31, 35, 36, 39, 42, 59, 62, 63, 64, 66, 67, 69, 75, 76, 77, 78, 80, 81, 82, 87, 89, 90, 92, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 128, 68719476992, 590295810358705652224, 0, 2048, 0, 33562624, 4952969082961140126817730560, 32768, 0, 1361139852277514444838261617370037616640, 262144, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 134217728, 0, 69256347648, 0, 5570730176784215637240053760, 0, 0, 0, 103079215104, 68719476736, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455388160, 1531270651144267286935465393322173927424, 5572090218331282092914130944, 6191211353701424608766347264, 0, 4952969082961140126817730560, 2041694201525696062774506834566068568064, 1361129467683797375183004556377379045376, 0, 0, 0, 0, 6963412720980268994109898752, 0, 5570730176784215635092570112, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 1531281116867622091176630616874926866432, 188383020398716714897622069946875904, 0, 251177360531622286530162759929167872, 167451573687748191020108506619445248, 0, 5192296858534827628530496329252864, 1361139852277514444838261617370037616640, 186922686907253794627097867854282752, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 2296905976716399910372037790139894726656, 1531270651144266606914691860093263151104, 0, 2041694201525696062774506834566068568064, 1361129467683797375183004556377379045376, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 13, 24, 31], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 39, 42, 43, 46, 47, 48, 50, 55, 57, 75, 77, 78, 80, 87, 89, 90, 92, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 1125899906842688, 0, 0, 0, 0, 2048, 0, 144115188075864064, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 5570730176784215637240053760, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 8796093022208, 0, 0, 144185556820033536, 1266637395197952, 1407374883553280, 0, 1125899906842624, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6965112772914102068668549128, 0, 5572090218331282095061614600, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996391600128, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709015825520158310452, 0, 23927564257619948632539051296802471972, 0, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887111521992704, 0, 23926103924128485712268527094709878784, 0, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 15, 17, 26, 30, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 20, 22, 43, 46, 47, 51, 53, 55, 58, 59, 61, 62, 64, 65, 67, 68, 75, 76, 77, 78, 80, 81, 82, 93, 95, 96, 98, 105, 106, 108, 109, 111, 112, 113, 115, 116, 118, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 36893488147419103264, 42870199012492804314962042959389786176, 128, 295147905179352826112, 9007199254741504, 0, 445660114194995140742713722888, 0, 0, 356528091356024956742409404424, 669846859570200067421281921106214912, 0, 12421646086336223202965913968470361505792, 0, 48228973889054404854332298329313509376, 53587748765616005393702553699237232640, 0, 42870199012492804314962042959389786112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 356526731314477890284587843584, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 445658414143061307670436773888, 0, 0, 356526731314477890284587843584, 576460752303423488, 0, 297453748188566519808, 41505174165846491136, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 12420306392617083482851844937856791351296, 356528091356024816004921049088, 445660114194994991209132345344, 0, 356528091356024816004921049088, 18630459588925624204246607106941820862464, 12420306392617082802831071404627880574976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 445658414143061158136855396352, 0, 356526731314477749547099488256, 0, 0, 0, 0, 0, 0, 669846859570200067421281921106214912, 12421646086336223202965913968470361505792, 0, 48228973889054404854332298329313509376, 53587748765616005393702553699237232640, 0, 42870199012492804314962042959389786112, 669846859570200067421281921106214912, 12421646086336223202965913968470361505792, 0, 48228973889054404854332298329313509376, 53587748765616005393702553699237232640, 0, 42870199012492804314962042959389786112, 0, 0, 0, 0, 0, 0, 0, 18630459588925624204246607106941820862464, 12420306392617082802831071404627880574976, 0, 18630459588925624204246607106941820862464, 12420306392617082802831071404627880574976, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[8, 12, 16, 18], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 54, 59, 62, 63, 64, 66, 67, 69], #[0, 0, 4, 8, 16, 562949953421344, 73786976294838206528, 128, 0, 590295810358705652224, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 633318697598976, 18155135997837312, 844424930131968, 562949953421312, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[8, 9, 10, 16, 18, 19], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 43, 45, 46, 47, 48, 49, 50, 51, 52, 59, 62, 63, 64, 66, 67, 69, 70], #[0, 34032083902924686, 4, 8, 16, 562949953421344, 64, 128, 33776997205280640, 590295810358705652224, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 34032083902922752, 633318697598976, 1266637395197952, 281474976710656, 562949953421312, 1125899906842624, 33776997205278720, 33776997205278720, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[3, 8, 11, 13, 22, 25, 29, 32], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 29, 31, 32, 34, 35, 36, 43, 45, 46, 48, 49, 51, 53, 55, 56, 57, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 93, 94, 96, 97, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 122, 123, 125], #[0, 2, 4, 8, 16, 32, 42537892013546575346736091194315505728, 128, 68719476992, 9007199254741504, 0, 2048, 158456929491510540095713185792, 144115188075864064, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 69256347648, 0, 47852207848256971424537054189419757568, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 178263365657166852363883905024, 70368744177664, 0, 844424930131968, 562949953421312, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 158456325028600732781125828608, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 178264045677940350408422592512, 88402700559319758467514368, 302231454903657293678592, 158456929491510540095713185792, 78580178274950896423026688, 108803323765316625799053312, 0, 87042659012253300645953536, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 267395048485750225769267724288, 178263365657166817179511816192, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622069946613792, 47855128515239897265078102591457460288, 649037107316853453566312041152528, 167451573687748191020108506619445280, 42537892013546575346736091194315505728, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 59150645812428756344219414203950170112, 0, 0, 47852207848256971424537054187272273920, 53169119831396634916152282432688619520, 0, 42535295865117307932921825946150895616, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 10, 12, 23, 25, 34], [1, 3, 7, 8, 10, 11, 12, 15, 19, 27, 29, 31, 35, 38, 39, 40, 43, 45, 47, 51, 52, 54, 55, 56, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 93, 94, 96, 97, 105, 108, 112, 115, 126, 128, 129, 131], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 1024, 1020031160299843366164482, 680020773533228910776322, 0, 0, 31056794632246637448275075731180885690376, 0, 0, 0, 24845971583284966120564356554023244414984, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 10890364969468601111789283351595434639360, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 16334882840205009209747473123862743351296, 10890364969468601111789283351595434639360, 0, 0, 8796093022208, 0, 35184372088832, 0, 18155135997837312, 0, 0, 0, 2251799813685248, 4503599627370496, 0, 18014398509481984, 267395048485750260953639813120, 178263365657166852363883905024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 680020773533228910776320, 24840612808408404520015762785878977560576, 1020031160299843366164480, 680020773533228910776320, 0, 31050766010510505647658484211567116175360, 0, 24840612808408404520015762785878977560576, 0, 0, 0, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0, 16333553612209224293874569316801926135808, 10889035741472816195916379544534617423872, 0, 267395048485750225769267724288, 178263365657166817179511816192, 0, 267395048485750225769267724288, 178263365657166817179511816192, 0, 0, 0, 0, 0, 0, 0, 31056794632246637448275075731180885690376, 0, 0, 24845971583284966120564356554023244414984, 0, 0, 0, 31056794632246637448275075731180885690376, 0, 0, 24845971583284966120564356554023244414984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31050766010510505647658484211567116175360, 0, 24840612808408404520015762785878977560576, 31050766010510505647658484211567116175360, 0, 24840612808408404520015762785878977560576, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 5, 9, 10, 11, 23, 29, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 23, 25, 27, 29, 31, 35, 38, 39, 40, 43, 45, 46, 47, 48, 50, 51, 52, 53, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 129, 131], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 1125899906842688, 128, 4503599627370752, 9007199254741504, 274877907968, 2048, 2476484541480568963897233408, 33562624, 0, 32768, 0, 0, 262144, 2722300473742463028987037356725425930240, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 8796093022208, 0, 4538783999459328, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 2786045109165639946945433600, 3062541302288534573870930786644381417472, 3714726812220853445845850112, 2476484541480568963897233408, 0, 3402823669209493437957511390943481167872, 0, 2722258935367594750366009112754791645184, 0, 0, 0, 4178047632588160077051985920, 2785365088392106718034657280, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 0, 188383020398716714897622069946875904, 3062583165181955150877138747313214717952, 251177360531622286530162759929167872, 167451573687748191020108506619445248, 0, 5192296858534827628530496329252864, 0, 186922686907253794627097867854282752, 2722300473742463028987037356725425930240, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 3828176627860666517286729650233191432192, 0, 3062541302288533213829383720186559856640, 3402823669209493437957511390943481167872, 0, 2722258935367594750366009112754791645184, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[58]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness058
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 58).take 1

theorem originalWitnessesChecked058To059 :
    (originalWitnessWindow058To059).all originalWitnessChecker = true :=
  OriginalBitwiseWitness058.archivedCoordinatePassed

#print axioms originalWitnessesChecked058To059

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 3, 9, 11, 24, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 20, 21, 23, 25, 27, 29, 31, 35, 36, 39, 42, 43, 46, 47, 48, 50, 51, 53, 75, 76, 77, 78, 80, 81, 82, 87, 89, 90, 92, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 1125899906842688, 128, 68719476992, 9007199254741504, 0, 2048, 0, 33562624, 4952969082961140126817730560, 32768, 0, 1361139852277514444838261617370037616640, 262144, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 134217728, 0, 69256347648, 0, 5570730176784215637240053760, 0, 0, 0, 103079215104, 68719476736, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 8796093022208, 0, 0, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 1531270651144267286935465393322173927424, 5572090218331282092914130944, 6191211353701424608766347264, 0, 4952969082961140126817730560, 2041694201525696062774506834566068568064, 1361129467683797375183004556377379045376, 0, 0, 0, 0, 6963412720980268994109898752, 0, 5570730176784215635092570112, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 1531281116867622091176630616874926866432, 188383020398716714897622069946875904, 0, 251177360531622286530162759929167872, 167451573687748191020108506619445248, 0, 5192296858534827628530496329252864, 1361139852277514444838261617370037616640, 186922686907253794627097867854282752, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 2296905976716399910372037790139894726656, 1531270651144266606914691860093263151104, 0, 2041694201525696062774506834566068568064, 1361129467683797375183004556377379045376, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[59]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness059
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 59).take 1

theorem originalWitnessesChecked059To060 :
    (originalWitnessWindow059To060).all originalWitnessChecker = true :=
  OriginalBitwiseWitness059.archivedCoordinatePassed

#print axioms originalWitnessesChecked059To060

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 6, 22, 29, 31, 34], [2, 3, 4, 5, 7, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 33, 35, 38, 39, 41, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 119, 121, 123, 124, 126, 128, 129, 131], #[0, 0, 4, 264452523040700131966986, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 38767602802473262913662081717421706599898, 0, 0, 38756303674907164604585604942614235206986, 2048, 0, 2199023263744, 137515311981164068706734080, 32768, 0, 0, 186922686907253794627097867854282752, 16924961474604808446541824, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 134217728, 0, 0, 1073741824, 38160806530998898573004769269114262781952, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 38172104968963070357924451629715190448128, 0, 0, 38160806530998898573004769269114262781952, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17189413997645508578541578, 0, 17189413997645508578508810, 137515311981164068715122688, 0, 137515311981164068706734080, 16924961474604808446574592, 0, 16924961474604808446541824, 135399691796838467659366400, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 5359834510768933717239884067971906142272, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 88269046595092069685018437597790208, 0, 186922686907253794627097867854020608, 4764337366860670065731755760773121441792, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 35224541888300270631950887110314033152, 0, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 5359922779815528809309569086409503932480, 0, 5359834510768933717239884067971906142272, 4764425635907265157801440779210719232000, 0, 4764337366860670065731755760773121441792, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[60]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness060
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 60).take 1

theorem originalWitnessesChecked060To061 :
    (originalWitnessWindow060To061).all originalWitnessChecker = true :=
  OriginalBitwiseWitness060.archivedCoordinatePassed

#print axioms originalWitnessesChecked060To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 5, 17, 28, 31, 33], [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 23, 25, 27, 30, 31, 32, 33, 35, 38, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 80, 81, 82, 99, 101, 102, 104, 105, 106, 107, 109, 110, 112, 113, 119, 121, 123, 124, 126, 127, 129, 130], #[0, 2, 4, 8, 35226691823718257709015825520158310452, 23927564257619948632539051296802471972, 0, 128, 295147905179352826112, 0, 274877907968, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 1361139852277475759212033949236430241792, 33816576, 0, 0, 0, 0, 41943040, 0, 33554432, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 277025390592, 35224541888300270631950887111521992704, 23926103924128485712268527094709878784, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 37778931862957161709568, 1531270651144227996846327917873979195392, 22817712164149676293398479241216, 25353013515721862548220532490240, 0, 20282410812577490038576425992192, 2041694201525638034335165332365657505792, 1361129467683758689556776888243771670528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138505135161533675822120960, 0, 22817710804108129226940657696768, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 40564819207303340847894502572032, 1531281116867578569847124490224620535808, 23927564257619948632539051287138795520, 0, 35226691823718257709015825506065448960, 23927564257619948632539051287138795520, 0, 2041709778416206385263133236079596929024, 1361139852277470923508755490719731286016, 0, 0, 0, 0, 0, 35224541888300270631950887097429131264, 0, 23926103924128485712268527085046202368, 0, 35224541888300270631950887097429131264, 23926103924128485712268527085046202368, 0, 2296905976716334628377778600164435427328, 1531270651144223085585185733442956951552, 0, 2041694201525630780780247644590609268736, 1361129467683753853853498429727072845824, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[61]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness061
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 61).take 1

theorem originalWitnessesChecked061To062 :
    (originalWitnessWindow061To062).all originalWitnessChecker = true :=
  OriginalBitwiseWitness061.archivedCoordinatePassed

#print axioms originalWitnessesChecked061To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[8, 12, 13, 22, 29, 30], [2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 26, 43, 46, 47, 48, 49, 51, 54, 55, 57, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118], #[0, 0, 4, 8, 16, 32, 334903147375496382040217013238890560, 445660114195016814315920444632, 0, 0, 356528091356044097040825730120, 2048, 0, 144115188075864064, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 524288, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 70368744177664, 356526731314497030583004168192, 844424930131968, 562949953421312, 0, 445658414143082981243643494400, 0, 0, 356526731314497030583004168192, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110503375699149698076559368, 0, 88402700559319758468038664, 98225222843688620520392704, 0, 78580178274950896423026688, 108803323765316625799610368, 0, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432644141547536, 0, 188383020398716714897622069946875936, 376766040797433429795244139893751872, 83725786843874095510054253309722640, 167451573687748191020108506619445280, 334903147375496382040217013238890560, 88269046595092069685018437597822976, 0, 186922686907253794627097867854282752, 373845373814507589254195735708565504, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[62]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness062
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 62).take 1

theorem originalWitnessesChecked062To063 :
    (originalWitnessWindow062To063).all originalWitnessChecker = true :=
  OriginalBitwiseWitness062.archivedCoordinatePassed

#print axioms originalWitnessesChecked062To063

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 8, 10, 13, 22, 23, 29, 30], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 26, 27, 29, 31, 35, 38, 39, 40, 43, 45, 46, 48, 49, 51, 52, 55, 57, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 90, 91, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118], #[0, 2, 4, 8, 16, 32, 334903147375496382040217013238890560, 128, 4503599627370752, 0, 274877907968, 2048, 2476484541480568963897233408, 144115188075864064, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 524288, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 8796093022208, 0, 4538783999459328, 70368744177664, 0, 844424930131968, 562949953421312, 0, 6755399441055744, 4503599627370496, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 2786045109165639946945433600, 88402700559319758467514368, 302231454903657293678592, 2476484541480568963897233408, 78580178274950896423026688, 108803323765316625799053312, 0, 87042659012253300645953536, 96714065569170334051991552, 0, 77371252455336267248304128, 4178047632588160077051985920, 2785365088392106718034657280, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432644141547536, 0, 188383020398716714897622069946875936, 376766040797433429795244139893751872, 83725786843874095510054253309722640, 167451573687748191020108506619445280, 334903147375496382040217013238890560, 88269046595092069685018437597822976, 0, 186922686907253794627097867854282752, 373845373814507589254195735708565504, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[63]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness063
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 63).take 1

theorem originalWitnessesChecked063To064 :
    (originalWitnessWindow063To064).all originalWitnessChecker = true :=
  OriginalBitwiseWitness063.archivedCoordinatePassed

#print axioms originalWitnessesChecked063To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 15, 17, 20, 22, 23, 29, 30], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 26, 27, 29, 31, 35, 38, 39, 40, 59, 61, 62, 64, 65, 67, 68, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 90, 91, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118], #[0, 2, 4, 8, 16, 32, 334903147375496382040217013238890560, 128, 295147905179352826112, 0, 274877907968, 2048, 2476484541480568963897233408, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 524288, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 4611686018427387904, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 340010386766614455388160, 2786045109165639946945433600, 88402700559319758467514368, 302231454903657293678592, 2476484541480568963897233408, 78580178274950896423026688, 108803323765316625799053312, 0, 87042659012253300645953536, 96714065569170334051991552, 0, 77371252455336267248304128, 4178047632588160077051985920, 2785365088392106718034657280, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432644141547536, 0, 188383020398716714897622069946875936, 376766040797433429795244139893751872, 83725786843874095510054253309722640, 167451573687748191020108506619445280, 334903147375496382040217013238890560, 88269046595092069685018437597822976, 0, 186922686907253794627097867854282752, 373845373814507589254195735708565504, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[64]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness064
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 64).take 1

theorem originalWitnessesChecked064To065 :
    (originalWitnessWindow064To065).all originalWitnessChecker = true :=
  OriginalBitwiseWitness064.archivedCoordinatePassed

#print axioms originalWitnessesChecked064To065

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[13, 15, 16, 24, 27, 31], [1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 27, 30, 31, 32, 33, 39, 42, 43, 46, 55, 57, 59, 61, 62, 63, 64, 65, 66, 71, 72, 75, 76, 77, 78, 79, 80, 87, 89, 90, 92, 99, 100, 102, 103, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 39930996322696399496786477086734, 4, 8, 16, 32, 73786976294838206528, 0, 0, 0, 0, 2048, 35494218957428356189031084619776, 9444877083126423101440, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 5570730176784215637240053760, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 11811284579844805142532, 0, 0, 9449488839514668670980, 0, 0, 0, 0, 0, 0, 0, 0, 11806096353908028876800, 0, 9444877083126423101440, 0, 576460752303423488, 0, 39930993942623692130485289353216, 41505174165846491136, 83010348331692982272, 18446744073709551616, 36893488147419103232, 73786976294838206464, 0, 0, 0, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 0, 1700051933833072276949000, 39930996322688905507006532581384, 5572090218331282095061614600, 1511157274518286468401152, 35494218957428356189031084619776, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996257382400, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 39930993942616198140705344847872, 39930993942616198140705344847872, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 35226691823718257709015825520158310452, 0, 23927564257619948632539051296802471972, 0, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887111521992704, 0, 23926103924128485712268527094709878784, 0, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[65]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness065
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 65).take 1

theorem originalWitnessesChecked065To066 :
    (originalWitnessWindow065To066).all originalWitnessChecker = true :=
  OriginalBitwiseWitness065.archivedCoordinatePassed

#print axioms originalWitnessesChecked065To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial150
