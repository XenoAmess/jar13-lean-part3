module

public import R865MarkedCore135Part004
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial135MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore135Part005

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[7, 13, 29, 37], [1, 6, 7, 9, 10, 25, 27, 32, 33, 35, 38, 40, 45, 48, 49, 64, 68, 82, 86, 94, 96, 97, 102, 105, 106, 108, 114, 116, 123, 125], #[0, 2, 0, 0, 0, 0, 64, 8589934720, 0, 512, 562949953422336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33554432, 0, 8724152320, 0, 0, 0, 0, 12884901888, 8589934592, 0, 40564819207303340847928862310400, 0, 0, 274877906944, 0, 564049465049088, 0, 0, 0, 0, 42535620383748337612103980536544886784, 0, 0, 844424930131968, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53273371515876814914290272770946236480, 0, 0, 0, 42618697212713057663572711250709184576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53169525479670914905294591599369519104, 0, 0, 0, 42535620383748337612103980536544886784, 0, 0, 0, 0, 0, 0, 0, 19807040628566084398385987584, 0, 42618697212635686115969434619803074560, 40723275532331869523081590472704, 0, 0, 0, 0, 45635421608216258453881315393536, 0, 0, 40564819207303340847894502572032, 53169525479588707949560761356239503360, 0, 42535620383670966359648609084991602688, 0, 0, 0, 0, 0, 53273371515794607644961793274753843200, 0, 42618697212635686115969434619803074560, 0, 0, 0, 0, 0, 0, 53169525479588707949560761356239503360, 0, 42535620383670966359648609084991602688, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[14, 18, 27, 30, 37, 39], [1, 2, 6, 8, 9, 10, 11, 38, 41, 45, 48, 50, 51, 53, 54, 58, 60, 61, 62, 64, 65, 68, 69, 82, 86, 88, 89, 92, 93, 94, 96, 97, 106, 108, 109, 110, 112, 114, 116, 123, 125, 126, 128], #[0, 11682846195069035429127664288402950, 4, 0, 0, 0, 387381625547900584008, 0, 12998371188556780674924675360, 512, 10384752173394699926637244242202112, 1125899906844672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 1128098930098176, 0, 0, 0, 74437254541887326291551038542824079360, 0, 0, 281474976710656, 0, 1125899906842624, 2251799813685248, 0, 11682667931703378334368078814511104, 12998370413811543977632989184, 0, 0, 0, 6499185206572505616391077888, 0, 12998370413793529579123507200, 10384593717069671397962057154297856, 10384593717069671397962057154297856, 0, 387381625547900584008, 12998371188556780674924675360, 0, 0, 387381625547900584008, 12998371188556780674924675360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74437254541887326291551038542824079360, 0, 0, 0, 74437254541887326291551038542824079360, 0, 6499185206572505616391077888, 12998370413793529579123507200, 0, 0, 6499185206572505616391077888, 12998370413793529579123507200, 19807040628566084398385987584, 0, 145384430881218944995360287534088192, 649195563641881982241499129053184, 0, 0, 0, 0, 0, 0, 0, 0, 81129638414606681695789005144064, 0, 74437254541785776522703370109730160640, 649037107316853453566312041152512, 595503228631144747009255491374170505216, 0, 595501930556930113302348358750088200192, 0, 145384430881218944995360287534088192, 0, 145384430881218944995360287534088192, 0, 0, 0, 0, 0, 0, 74437254541785776522703370109730160640, 0, 74437254541785776522703370109730160640, 595501930556930113302348358750088200192, 0, 595501930556930113302348358750088200192]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[12, 16, 36, 39], [1, 3, 4, 6, 7, 38, 40, 42, 45, 46, 51, 53, 55, 56, 58, 64, 66, 68, 82, 84, 88, 92, 94, 95, 96, 106, 107, 110, 112, 114, 115, 116, 123, 124, 126, 128], #[0, 2, 0, 8, 72057594037927952, 0, 64, 70368744177792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 71468255805440, 0, 21267810191893511619165828733114253312, 0, 0, 105553116266496, 70368744177664, 0, 0, 0, 0, 2251799813685248, 0, 81064793292668928, 0, 108086391056891904, 72057594037927936, 0, 340287559232652278763868853107645480960, 0, 0, 0, 0, 0, 20769207241179994420438604831522820, 0, 21309348606375871718687165986988097568, 0, 340370636061616999405345163804363718912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31901715287825760318913354355435372544, 0, 21267810191893511619165824335067742208, 0, 0, 0, 425359449038029983365813456818201952256, 0, 0, 0, 340287559232652278763580622731493769216, 0, 20769207241179994420438604831522820, 21309348606375871718687165986988097568, 340370636061616999405345163804363718912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31901715287825760318913354355435372544, 21267810191893511619165824335067742208, 0, 0, 425359449038029983365813456818201952256, 0, 340287559232652278763580622731493769216, 0, 20769207241179994420438604831522820, 21309348606375871718687165986988097568, 340370636061616999405345163804363718912, 0, 0, 0, 0, 0, 0, 31901715287825760318913354355435372544, 21267810191893511619165824335067742208, 0, 425359449038029983365813456818201952256, 0, 340287559232652278763580622731493769216]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[2, 13, 28, 37], [1, 6, 7, 9, 10, 12, 14, 19, 20, 22, 38, 40, 45, 48, 49, 64, 68, 82, 86, 94, 96, 97, 98, 101, 106, 108, 114, 116, 123, 125], #[0, 2, 0, 0, 0, 0, 64, 1048704, 0, 512, 562949953422336, 0, 4096, 0, 1064960, 0, 0, 0, 0, 1572864, 1048576, 0, 2535301200456458802993410605056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 564049465049088, 0, 0, 0, 0, 42535620383748337612103980536544886784, 0, 0, 844424930131968, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53273371515876814914290272770946236480, 0, 0, 0, 42618697212713057663572711250709184576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53169525479670914905294591599369519104, 0, 0, 0, 42535620383748337612103980536544886784, 0, 0, 0, 0, 0, 0, 0, 19807040628566084398385987584, 0, 42618697212635686115969434619803074560, 2693757525484987478180494311424, 2852213850513516153367582212096, 0, 0, 2535301200456458802993406410752, 0, 0, 0, 0, 53169525479588707949560761356239503360, 0, 42535620383670966359648609084991602688, 0, 0, 0, 0, 0, 53273371515794607644961793274753843200, 0, 42618697212635686115969434619803074560, 0, 0, 0, 0, 0, 0, 53169525479588707949560761356239503360, 0, 42535620383670966359648609084991602688, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[4, 25, 30, 32], [2, 3, 6, 8, 9, 11, 12, 15, 16, 22, 24, 38, 41, 45, 47, 48, 64, 65, 66, 68, 69, 70, 72, 82, 83, 86, 87, 94, 95, 97, 98, 99, 106, 109, 114, 115, 117, 118], #[0, 0, 4, 1308461165388636541559389096434536520, 0, 0, 304650468687963581721870700, 0, 203100312458669325849461028, 512, 0, 16779264, 4096, 0, 0, 16809984, 1163076714700376580616318862613876736, 0, 0, 0, 0, 0, 20971520, 0, 16777216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 203099537695418230048292864, 0, 0, 0, 304649306543086938020118528, 0, 203099537695418230048292864, 649037107316853453847787017863168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 387381625547900584008, 203100312458667126826205472, 1308460828668945855935954323872743496, 0, 304650468687961107820708200, 203100312458667126826205472, 1163076397787726523558968488438071296, 0, 1163076397787726523558968488438071296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 304649306543084464118956032, 203099537695416031025037312, 0, 0, 304649306543084464118956032, 203099537695416031025037312, 0, 0, 0, 0, 0, 0, 19807040628566084398385987584, 1308461165388611361753728482895986688, 0, 649195563641881982241499129053184, 1163076714700351788192283796975910912, 1163076714700351788192283796975910912, 0, 0, 0, 0, 0, 0, 730166745731460135262101046296576, 0, 0, 649037107316853453566312041152512, 0, 0, 0, 0, 1308460828668920676130293710334197760, 1308460828668920676130293710334197760, 0, 1163076397787701731134933422800109568, 1163076397787701731134933422800109568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[1, 13, 28, 36], [1, 3, 4, 9, 10, 12, 14, 16, 17, 22, 38, 40, 42, 48, 49, 64, 66, 82, 84, 94, 95, 97, 98, 101, 106, 107, 114, 115, 123, 124], #[0, 2, 0, 8, 131088, 0, 0, 0, 0, 512, 562949953422336, 0, 4096, 0, 147456, 0, 196608, 131072, 0, 0, 0, 0, 2535301200456458802993410605056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 564049465049088, 0, 21267810191854825992938143007337611264, 0, 0, 0, 0, 0, 844424930131968, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31964022909500943195603093589818605576, 0, 21309348606337185944885532069581553672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31901715287777403286128754070162243584, 0, 21267810191854825992938143007337611264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19807040628566084398385987584, 21309348606317843057984717309901537280, 0, 2693757525484987478180494311424, 2852213850513516153367582212096, 0, 0, 2535301200456458802993406410752, 0, 0, 0, 0, 31901715287753224769736456813743702016, 21267810191835483179824304542495801344, 0, 0, 0, 0, 0, 0, 31964022909476764586977075964852305920, 21309348606317843057984717309901537280, 0, 0, 0, 0, 0, 0, 0, 31901715287753224769736456813743702016, 21267810191835483179824304542495801344, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[14, 26, 31, 37], [2, 3, 5, 6, 9, 11, 38, 41, 45, 48, 50, 51, 54, 55, 57, 61, 64, 65, 66, 67, 68, 82, 86, 88, 89, 90, 91, 94, 96, 97, 106, 108, 110, 113, 114, 116, 123, 125], #[0, 0, 4, 19497556782531178037539504492, 0, 12998371188574795073434157348, 74582720122214000859175804840527790152, 0, 0, 512, 0, 1125899906844672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 0, 1128098930098176, 0, 0, 0, 74437335671525740898232734606707130368, 0, 0, 1407374883553280, 0, 1125899906842624, 2251799813685248, 0, 0, 12998370413811543977632989184, 19497555620386301393837752320, 0, 12998370413811543977632989184, 0, 0, 0, 10384593717069657562904001872134144, 0, 0, 387381625547900584008, 12998371188556780674924675360, 19497556782510911839216337256, 12998371188556780674924675360, 74582638972768545623928024378258751560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74437254541887326291551038542824079360, 0, 0, 0, 74437254541887326291551038542824079360, 0, 19497555620366035195514585088, 12998370413793529579123507200, 19497555620366035195514585088, 12998370413793529579123507200, 0, 0, 19807040628566084398385987584, 0, 74582720122112450702946510584655380480, 10384752173394683785736179746340864, 0, 0, 0, 0, 0, 0, 0, 0, 74437335671424191129385065898735304704, 0, 74437335671424191129385065898735304704, 0, 11682667931703362164193616740745216, 0, 0, 10384593717069655257060992658440192, 74582638972666995467698730397264248832, 0, 74582638972666995467698730397264248832, 0, 0, 0, 0, 0, 0, 74437254541785776522703370109730160640, 0, 74437254541785776522703370109730160640, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[12, 18, 30, 39], [1, 6, 7, 9, 10, 38, 40, 45, 46, 48, 51, 53, 58, 61, 62, 64, 68, 88, 92, 94, 96, 97, 106, 109, 110, 112, 114, 116, 126, 128], #[0, 2, 0, 0, 0, 0, 64, 70368744177792, 0, 512, 4611686018427388928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 71468255805440, 0, 0, 0, 0, 105553116266496, 70368744177664, 0, 649037107316853453847787017863168, 0, 0, 2251799813685248, 0, 4620693217682128896, 0, 0, 0, 0, 340287559222748758448432889403845640192, 0, 0, 6917529027641081856, 4611686018427387904, 0, 425463295063713393040002951925985181760, 0, 0, 0, 340370636051713478499901620118009937984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425359449027507493031007270754408464384, 0, 0, 0, 340287559222748758448432889403845640192, 0, 19807040628566084398385987584, 0, 340370636046761718047323963462908903424, 649195563641881982241499129053184, 0, 0, 0, 0, 0, 0, 0, 0, 730166745731460135262101046296576, 0, 0, 649037107316853453566312041152512, 425359449022246247863753922410121789440, 0, 340287559217796998291003137928097431552, 0, 425463295058452147559154954328636129280, 0, 340370636046761718047323963462908903424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 425359449022246247863753922410121789440, 0, 340287559217796998291003137928097431552]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[4, 23, 29, 33], [2, 6, 8, 9, 11, 12, 15, 19, 22, 24, 25, 28, 32, 34, 35, 64, 65, 68, 69, 70, 74, 76, 77, 80, 81, 94, 96, 97, 98, 100, 102, 105, 114, 116, 117, 119], #[0, 0, 4, 0, 0, 0, 387381625547900584008, 0, 3174205039739516712124704, 512, 0, 16779264, 4096, 0, 0, 16809984, 0, 0, 0, 1163076397787726523558968488438071296, 0, 0, 20971520, 0, 16777216, 33554432, 0, 0, 3173430276488421179392000, 0, 0, 0, 4760145414732626534596608, 0, 3173430276488420910956544, 40564819207303340847928862310400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 387381625547900584008, 3174205039739516712124704, 0, 0, 387381625547900584008, 3174205039739516712124704, 1163076397787726523558968488438071296, 0, 0, 0, 1163076397787726523558968488438071296, 0, 4760145414732626534596608, 3173430276488420910956544, 0, 0, 4760145414732626534596608, 3173430276488420910956544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19807040628566084398385987584, 0, 1308460828668920676130293710334197760, 40723275532331869523081590472704, 1163076714700351788192283796975910912, 0, 1163076397787701731134933422800109568, 0, 45635421608216258453881315393536, 0, 0, 40564819207303340847894502572032, 0, 0, 0, 0, 0, 0, 0, 0, 1308460828668920676130293710334197760, 0, 1308460828668920676130293710334197760, 1163076397787701731134933422800109568, 0, 1163076397787701731134933422800109568, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 129 40 := ⟨[1, 12, 33, 36], [1, 3, 4, 6, 7, 12, 14, 16, 17, 19, 38, 40, 42, 45, 46, 64, 66, 68, 70, 74, 82, 84, 94, 95, 96, 98, 100, 106, 107, 114, 115, 116, 117, 119, 123, 124], #[0, 2, 0, 8, 131088, 0, 64, 70368744177792, 0, 0, 0, 0, 4096, 0, 147456, 0, 196608, 131072, 0, 664615265543114833079099462588563456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 274877906944, 0, 71468255805440, 0, 21267810191893511619165828733114253312, 0, 0, 105553116266496, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20769207241179994420438604831522820, 0, 21309348606375871718687165986988097568, 0, 747692094507835474843640535457988864, 0, 830769081928882916024287871532826624, 0, 0, 0, 664615265543114833079099462588039168, 0, 0, 0, 0, 0, 0, 0, 31901715287825760318913354355435372544, 0, 21267810191893511619165824335067742208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20769207241179994420438604831522820, 21309348606375871718687165986988097568, 747692094507835474843640535457988864, 0, 830769081928882916024287871532826624, 0, 664615265543114833079099462588039168, 0, 0, 0, 0, 0, 31901715287825760318913354355435372544, 21267810191893511619165824335067742208, 0, 0, 0, 0, 0, 0, 20769207241179994420438604831522820, 21309348606375871718687165986988097568, 747692094507835474843640535457988864, 830769081928882916024287871532826624, 0, 664615265543114833079099462588039168, 0, 0, 0, 31901715287825760318913354355435372544, 21267810191893511619165824335067742208, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 129) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 129).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow044To068 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 44).take 24

theorem originalWitnessesChecked044To068 :
    (originalWitnessWindow044To068).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked044To068

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow068To092 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 68).take 24

theorem originalWitnessesChecked068To092 :
    (originalWitnessWindow068To092).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked068To092

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow092To116 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 92).take 24

theorem originalWitnessesChecked092To116 :
    (originalWitnessWindow092To116).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked092To116

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow116To140 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 116).take 24

theorem originalWitnessesChecked116To140 :
    (originalWitnessWindow116To140).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked116To140

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow140To164 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 140).take 24

theorem originalWitnessesChecked140To164 :
    (originalWitnessWindow140To164).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked140To164

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow164To188 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 164).take 24

theorem originalWitnessesChecked164To188 :
    (originalWitnessWindow164To188).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked164To188

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow188To212 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 188).take 24

theorem originalWitnessesChecked188To212 :
    (originalWitnessWindow188To212).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked188To212

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow212To236 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 212).take 24

theorem originalWitnessesChecked212To236 :
    (originalWitnessWindow212To236).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked212To236

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow236To260 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 236).take 24

theorem originalWitnessesChecked236To260 :
    (originalWitnessWindow236To260).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked236To260

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow260To284 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 260).take 24

theorem originalWitnessesChecked260To284 :
    (originalWitnessWindow260To284).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked260To284

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow284To308 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 284).take 24

theorem originalWitnessesChecked284To308 :
    (originalWitnessWindow284To308).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked284To308

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow308To332 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 308).take 24

theorem originalWitnessesChecked308To332 :
    (originalWitnessWindow308To332).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked308To332

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow332To356 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 332).take 24

theorem originalWitnessesChecked332To356 :
    (originalWitnessWindow332To356).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked332To356

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow356To380 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 356).take 24

theorem originalWitnessesChecked356To380 :
    (originalWitnessWindow356To380).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked356To380

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow380To404 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 380).take 24

theorem originalWitnessesChecked380To404 :
    (originalWitnessWindow380To404).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked380To404

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow404To428 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 404).take 24

theorem originalWitnessesChecked404To428 :
    (originalWitnessWindow404To428).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked404To428

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow428To452 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 428).take 24

theorem originalWitnessesChecked428To452 :
    (originalWitnessWindow428To452).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked428To452

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow452To472 :
    List (BaseCocycleCoordinateWitness 12 129 40) :=
  (certificate.witnesses.toList.drop 452).take 20

theorem originalWitnessesChecked452To472 :
    (originalWitnessWindow452To472).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked452To472

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135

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
      originalWitnessWindow044To068 ++
      originalWitnessWindow068To092 ++
      originalWitnessWindow092To116 ++
      originalWitnessWindow116To140 ++
      originalWitnessWindow140To164 ++
      originalWitnessWindow164To188 ++
      originalWitnessWindow188To212 ++
      originalWitnessWindow212To236 ++
      originalWitnessWindow236To260 ++
      originalWitnessWindow260To284 ++
      originalWitnessWindow284To308 ++
      originalWitnessWindow308To332 ++
      originalWitnessWindow332To356 ++
      originalWitnessWindow356To380 ++
      originalWitnessWindow380To404 ++
      originalWitnessWindow404To428 ++
      originalWitnessWindow428To452 ++
      originalWitnessWindow452To472 := by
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
      originalWitnessesChecked044To068,
      originalWitnessesChecked068To092,
      originalWitnessesChecked092To116,
      originalWitnessesChecked116To140,
      originalWitnessesChecked140To164,
      originalWitnessesChecked164To188,
      originalWitnessesChecked188To212,
      originalWitnessesChecked212To236,
      originalWitnessesChecked236To260,
      originalWitnessesChecked260To284,
      originalWitnessesChecked284To308,
      originalWitnessesChecked308To332,
      originalWitnessesChecked332To356,
      originalWitnessesChecked356To380,
      originalWitnessesChecked380To404,
      originalWitnessesChecked404To428,
      originalWitnessesChecked428To452,
      originalWitnessesChecked452To472, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 40
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial135
