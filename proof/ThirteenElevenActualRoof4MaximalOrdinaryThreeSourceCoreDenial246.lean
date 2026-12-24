module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial246MaskPermissionsTreeWindow009
public import FiniteTopologyR865CoordinateWitnessBitwisePermission
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial246MaskPermissionsClauseBinding

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace BitMaskTables
open CategoricalFence R865PackedRowLabelOrder

def order : StrictOrder 85 subdivision :=
  subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence

def lower : Array Nat := #[1, 2, 4, 8, 16, 32, 98, 164, 296, 560, 1024, 3073, 5122, 9220, 17416, 33808, 65536, 196609, 327682, 589828, 1114120, 2162704, 4194304, 12582913, 20971522, 37748740, 71303176, 138412048, 272629792, 826277986, 1379926180, 2487222568, 4701815344, 8589934592, 25769803777, 42949672962, 77309411332, 146028888072, 283467841552, 558345748512, 1692217114722, 2826088480932, 5093831213352, 9629316678192, 17600775980032, 52802327940097, 88003879900162, 158406983820292, 299213191660552, 580825607341072, 1125899906842624, 3377699720527873, 5629499534213122, 10133099161583620, 19140298416324616, 37154696925806608, 73183493944770592, 221802281647997026, 370421069351223460, 667658644757676328, 1262133795570582064, 2306968909120537600, 6920906727361612801, 11534844545602688002, 20762720182084838404, 39218471455049139208, 76129974000977740816, 147573952589676412928, 442721857769029238785, 737869762948382130176, 2213609288845146390529, 2508757194024503214080, 7526271582073509642241, 9444732965739290427392, 28334198897217871282208, 47223664828696452202496, 85002596691653618040832, 255007790074961114169376, 311676187869405174038528, 935028563608748098060320, 1218370553706268371976192, 3655111730924599340171296, 4845295585376845665665024, 14555071369967194930741248, 24266027746178261611184128]
def upper : Array Nat := #[6202719981786210895873, 9372062327727460418, 18744124655454920836, 37488249310909841672, 74976498621819683344, 3192321976222346091955168, 144116288124354624, 288232576248709248, 576465152497418496, 1152930304994836992, 145269217888183581696, 4611721202799478784, 9223442405598957568, 18446884811197915136, 36893769622395830272, 73787539244791660544, 9710956376211066680442880, 1180591620717411434496, 262144, 524288, 1048576, 2097152, 19576570254736122819117056, 4722366482869653602304, 553648128, 1107296256, 2214592512, 4429185024, 151115727451836968337408, 536870912, 1073741824, 2147483648, 4294967296, 906694365836863197937664, 35201551958016, 71502615543808, 143005231087616, 286010462175232, 572020924350464, 604462909824357017583616, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 1108307720798208, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 562949953421312, 3626925031670577293688832, 4613937818241073152, 9371990824558002176, 18743981649116004352, 37487963298232008704, 74975926596464017408, 2417853873014673525178368, 144115188075855872, 288230376151711744, 576460752303423488, 1152921504606846976, 145268109580462718976, 4611686018427387904, 9223372036854775808, 18446744073709551616, 36893488147419103232, 73786976294838206464, 33859220108222766505787392, 6198106008766409342976, 9673177444348109514604544, 1180591620717411303424, 19349896663558371263119360, 4722366482869645213696, 38676181494702394300170240, 3192319742419880164458496, 9709185488779990559358976, 19569486705011809765556224, 151115727451828646838272, 906694364710971881029632, 604462909807314587353088, 3626777458843887524118528, 2417851639229258349412352, 33849922949209616891772928, 9671406556917033397649408, 19342813113834066795298816]

private theorem lowerRecorded :
    relationMasksCheck 85 lower (fun v w => leEncoded subdivision w v) = true := by
  decide +kernel

private theorem upperRecorded :
    relationMasksCheck 85 upper (fun v w => leEncoded subdivision v w) = true := by
  decide +kernel

theorem lowerExact (v u : Fin 85) : (coordinateImages lower v).testBit u.val = true ↔
    (show CategoryOrder order from u) ≤ (show CategoryOrder order from v) := by
  rw [bit_of_checked_relationMasks lowerRecorded v u]
  exact leEncoded_iff order u v

theorem upperExact (v u : Fin 85) : (coordinateImages upper v).testBit u.val = true ↔
    (show CategoryOrder order from v) ≤ (show CategoryOrder order from u) := by
  rw [bit_of_checked_relationMasks upperRecorded v u]
  exact leEncoded_iff order v u

#print axioms lowerExact
#print axioms upperExact

end BitMaskTables

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness000
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[11, 15, 19, 25], [3, 4, 5, 8, 9, 10, 14, 15, 33, 37, 38, 39, 43, 44, 48, 50, 54, 55, 56, 59, 61, 66], #[0, 0, 0, 8, 16, 32, 0, 0, 576460752303423744, 8796093022720, 1024, 0, 0, 0, 281474976727040, 73786976294838239232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 281612415664128, 9070970929152, 9345848836096, 0, 0, 0, 8796093022208, 299067162755072, 0, 0, 0, 281474976710656, 0, 1125899906842624, 0, 0, 0, 594475150812905472, 73823005091857170432, 648518346341351424, 0, 0, 576460752303423488, 0, 76092819304051900416, 0, 0, 0, 0, 73786976294838206464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[0]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness000
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness000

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
    ((certificate.witnesses.toList.drop 0).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 0).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness000

def originalWitnessWindow000To001 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 0).take 1

theorem originalWitnessesChecked000To001 :
    (originalWitnessWindow000To001).all originalWitnessChecker = true :=
  OriginalBitwiseWitness000.archivedCoordinatePassed

#print axioms originalWitnessesChecked000To001

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[11, 14, 18, 25], [2, 4, 5, 7, 9, 10, 13, 15, 33, 36, 38, 39, 43, 44, 47, 50, 53, 55, 56, 58, 61, 66], #[0, 0, 4, 0, 16, 32, 0, 288230376151711872, 0, 8796093022720, 1024, 0, 0, 140737488363520, 0, 73786976294838239232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 140806207832064, 0, 9070970929152, 9345848836096, 0, 0, 0, 8796093022208, 158329674399744, 0, 0, 140737488355328, 0, 0, 1125899906842624, 0, 0, 297237575406452736, 0, 73823005091857170432, 360287970189639680, 0, 288230376151711744, 0, 0, 76092819304051900416, 0, 0, 0, 0, 73786976294838206464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness001
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001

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
    ((certificate.witnesses.toList.drop 1).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 1).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness001

def originalWitnessWindow001To002 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 1).take 1

theorem originalWitnessesChecked001To002 :
    (originalWitnessWindow001To002).all originalWitnessChecker = true :=
  OriginalBitwiseWitness001.archivedCoordinatePassed

#print axioms originalWitnessesChecked001To002

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[15, 16, 19, 20, 24, 29], [3, 4, 5, 8, 9, 10, 14, 15, 33, 37, 38, 39, 44, 48, 49, 50, 54, 55, 56, 59, 60, 61, 65, 73, 74, 78, 79], #[0, 0, 0, 8, 16, 32, 0, 0, 576460752303423744, 1152921504606847488, 1024, 0, 0, 0, 16384, 562949953454080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 281612415664128, 563224831328256, 604462909824357017583616, 0, 0, 0, 0, 17592186044416, 0, 0, 0, 281474976710656, 562949953421312, 1125899906842624, 0, 0, 0, 18014398509481984, 1188950301625810944, 72057594037927936, 0, 0, 576460752303423488, 1152921504606846976, 39199331156632797184, 0, 0, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 935028563625756168553470, 623352375755835598439392, 0, 0, 0, 906694364728538297270272, 604462909824357017583616, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002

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
    ((certificate.witnesses.toList.drop 2).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 2).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness002

def originalWitnessWindow002To003 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[11, 13, 17, 25], [1, 4, 5, 6, 9, 10, 12, 15, 33, 35, 38, 39, 43, 44, 46, 50, 52, 55, 56, 57, 61, 66], #[0, 2, 0, 0, 16, 32, 144115188075855936, 0, 0, 8796093022720, 1024, 0, 70368744181760, 0, 0, 73786976294838239232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 70403103916032, 0, 0, 9070970929152, 9345848836096, 0, 0, 0, 8796093022208, 87960930222080, 0, 70368744177664, 0, 0, 0, 1125899906842624, 0, 148618787703226368, 0, 0, 73823005091857170432, 216172782113783808, 144115188075855872, 0, 0, 0, 76092819304051900416, 0, 0, 0, 0, 73786976294838206464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003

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
    ((certificate.witnesses.toList.drop 3).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 3).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness003

def originalWitnessWindow003To004 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[15, 16, 19, 20, 23, 29], [2, 3, 4, 5, 8, 9, 10, 13, 14, 15, 33, 37, 38, 39, 44, 48, 49, 50, 53, 54, 55, 56, 59, 60, 61, 64, 73, 74, 78, 79], #[0, 0, 145339041274593868831, 8, 16, 32, 0, 0, 576460752303423744, 1152921504606847488, 1024, 0, 0, 145268109580462783488, 281474976727040, 562949953454080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 281612415664128, 563224831328256, 604462909824357017583616, 0, 0, 0, 0, 17592186044416, 0, 0, 0, 281474976710656, 562949953421312, 1125899906842624, 0, 0, 145339041274593804288, 594475150812905472, 1188950301625810944, 72057594037927936, 0, 0, 576460752303423488, 1152921504606846976, 145268109580462718976, 0, 0, 145268109580462718976, 0, 0, 0, 0, 0, 0, 0, 0, 935028563625756168553470, 623352375755835598439392, 0, 0, 0, 906694364728538297270272, 604462909824357017583616, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004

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
    ((certificate.witnesses.toList.drop 4).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 4).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness004

def originalWitnessWindow004To005 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[15, 16, 19, 20, 25, 29], [3, 4, 5, 8, 9, 10, 14, 15, 33, 37, 38, 39, 44, 48, 49, 50, 54, 55, 56, 59, 60, 61, 66, 73, 74, 78, 79], #[0, 0, 0, 8, 16, 32, 0, 0, 576460752303423744, 1152921504606847488, 1024, 0, 0, 0, 281474976727040, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 281612415664128, 563224831328256, 604462909824357017583616, 0, 0, 0, 0, 17592186044416, 0, 0, 0, 281474976710656, 562949953421312, 1125899906842624, 0, 0, 0, 594475150812905472, 36028797018963968, 72057594037927936, 0, 0, 576460752303423488, 1152921504606846976, 76092819304051900416, 0, 0, 0, 0, 73786976294838206464, 0, 0, 0, 0, 0, 0, 935028563625756168553470, 623352375755835598439392, 0, 0, 0, 906694364728538297270272, 604462909824357017583616, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[5]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness005
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005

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
    ((certificate.witnesses.toList.drop 5).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 5).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness005

def originalWitnessWindow005To006 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 5).take 1

theorem originalWitnessesChecked005To006 :
    (originalWitnessWindow005To006).all originalWitnessChecker = true :=
  OriginalBitwiseWitness005.archivedCoordinatePassed

#print axioms originalWitnessesChecked005To006

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 85 33 := ⟨[10, 16, 20, 24], [3, 4, 5, 8, 9, 10, 14, 15, 33, 37, 38, 39, 42, 44, 49, 50, 54, 55, 56, 60, 61, 65], #[0, 0, 0, 8, 16, 32, 0, 0, 4398046511360, 1152921504606847488, 1024, 0, 0, 0, 36893488147419119616, 562949953454080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 4535485464576, 563224831328256, 4947802324992, 0, 0, 4398046511104, 0, 580542139465728, 0, 0, 0, 0, 562949953421312, 1125899906842624, 0, 0, 0, 36911502545928585216, 1188950301625810944, 1224979098644774912, 0, 0, 0, 1152921504606846976, 39199331156632797184, 0, 0, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 85) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 85).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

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
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow007To031 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 7).take 24

theorem originalWitnessesChecked007To031 :
    (originalWitnessWindow007To031).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked007To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow031To055 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 31).take 24

theorem originalWitnessesChecked031To055 :
    (originalWitnessWindow031To055).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked031To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow055To079 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 55).take 24

theorem originalWitnessesChecked055To079 :
    (originalWitnessWindow055To079).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked055To079

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow079To103 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 79).take 24

theorem originalWitnessesChecked079To103 :
    (originalWitnessWindow079To103).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked079To103

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow103To127 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 103).take 24

theorem originalWitnessesChecked103To127 :
    (originalWitnessWindow103To127).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked103To127

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow127To151 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 127).take 24

theorem originalWitnessesChecked127To151 :
    (originalWitnessWindow127To151).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked127To151

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow151To175 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 151).take 24

theorem originalWitnessesChecked151To175 :
    (originalWitnessWindow151To175).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked151To175

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow175To199 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 175).take 24

theorem originalWitnessesChecked175To199 :
    (originalWitnessWindow175To199).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked175To199

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow199To223 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 199).take 24

theorem originalWitnessesChecked199To223 :
    (originalWitnessWindow199To223).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked199To223

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow223To247 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 223).take 24

theorem originalWitnessesChecked223To247 :
    (originalWitnessWindow223To247).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked223To247

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow247To271 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 247).take 24

theorem originalWitnessesChecked247To271 :
    (originalWitnessWindow247To271).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked247To271

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow271To295 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 271).take 24

theorem originalWitnessesChecked271To295 :
    (originalWitnessWindow271To295).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked271To295

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow295To319 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 295).take 24

theorem originalWitnessesChecked295To319 :
    (originalWitnessWindow295To319).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked295To319

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow319To323 :
    List (BaseCocycleCoordinateWitness 13 85 33) :=
  (certificate.witnesses.toList.drop 319).take 4

theorem originalWitnessesChecked319To323 :
    (originalWitnessWindow319To323).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked319To323

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246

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
      originalWitnessWindow007To031 ++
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
      originalWitnessWindow319To323 := by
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
      originalWitnessesChecked007To031,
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
      originalWitnessesChecked319To323, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 33
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial246
