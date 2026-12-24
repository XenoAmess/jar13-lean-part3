module

public import R865MarkedCore155Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 4, 28, 33], [2, 3, 4, 5, 6, 7, 10, 15, 18, 19, 20, 22, 27, 30, 31, 32, 33, 35, 38, 75, 77, 83, 85, 99, 100, 101, 102, 104, 105, 106, 108, 110, 111, 113, 126, 127, 129, 130], #[0, 0, 4, 8, 16, 8589934624, 4194368, 27647956944562118722934955031352110501000, 0, 0, 22118365555683367461209999705243958395912, 0, 0, 0, 0, 32768, 0, 0, 1361129548814049924106050483787151966208, 4718592, 5242880, 0, 4194304, 0, 0, 0, 0, 134217728, 0, 0, 9663676416, 21778083165944713055703762508697539969024, 12884901888, 8589934592, 0, 27222603957388801358294000205940836532224, 0, 0, 21778083165944713055703762508697539969024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2296906100313093431396691545290585712644, 0, 1531270733542172325033333870086735536132, 0, 0, 0, 0, 0, 2041694323220910472247608136112959422464, 0, 1361129548814049924106050483787151966208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070592364060558221800022878042720256, 1531270733542172325033333870086735273984, 22118365555683367461209999704966933004288, 27647956944562118722934955031040591153152, 0, 22118365555683367461209999704966933004288, 2041694323220910472247608136112959127552, 1361129548814049924106050483787151704064, 0, 27222603957388801358294000205629317185536, 0, 21778083165944713055703762508420514578432, 27222603957388801358294000205629317185536, 0, 21778083165944713055703762508420514578432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2296906100313093431396691545290585417728, 1531270733542172325033333870086735273984, 0, 2041694323220910472247608136112959127552, 1361129548814049924106050483787151704064, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017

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
    ((certificate.witnesses.toList.drop 17).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 17).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness017

def originalWitnessWindow017To018 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 23, 30, 35], [2, 3, 7, 10, 11, 13, 14, 15, 19, 23, 26, 27, 30, 43, 46, 47, 51, 54, 55, 57, 75, 77, 78, 79, 82, 83, 86, 87, 90, 91, 93, 99, 100, 101, 102, 104, 108, 109, 114, 116, 117, 119, 126, 127, 132, 133], #[0, 0, 4, 8, 0, 0, 0, 934641956674774108317438746986284168, 0, 0, 747713565339819286655773548063228936, 2048, 0, 144115188075864064, 318155425799621193563887386624, 380295157401109707624874035208, 0, 0, 0, 338040139912097517888896253960, 0, 0, 0, 357924854024573842759373309952, 0, 0, 318155425799621193563887386624, 18630468489742498323452800068865661108868, 0, 0, 12420312326496655941811239739627187470852, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 747690747629015178526546607405531136, 0, 0, 0, 934613434536268973155905071164162048, 0, 0, 747690747629015178526546607405531136, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 12420312315087800539757175126156858621952, 338040139912097517888896237568, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 380295157401109707624874016768, 0, 0, 338040139912097517888896237568, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 18630468472629215220371703148660167835648, 0, 12420312315087800539757175126156858621952, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 12420312326486713584755001577464683037184, 747713565339819286655632810574873600, 934641956674774108317289213404906624, 0, 747713565339819286655632810574873600, 0, 0, 0, 18630468489730070377132502366162664817280, 12420312326486713584755001577464683037184, 0, 0, 0, 0, 934613434536268973155755537582784512, 0, 747690747629015178526405869917175808, 934613434536268973155755537582784512, 0, 747690747629015178526405869917175808, 0, 0, 0, 0, 0, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 0, 0, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[4, 9, 29, 36], [2, 3, 4, 5, 6, 7, 9, 27, 30, 31, 32, 33, 43, 46, 47, 48, 50, 51, 53, 75, 78, 91, 94, 99, 100, 101, 102, 103, 108, 110, 114, 115, 117, 118, 126, 128, 132, 134], #[0, 0, 4, 8, 16, 8589934624, 1125899906842688, 560785174004864464989551972954669700, 0, 373856782669909643327886774031614468, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 9663676416, 21778083165627800405646705153925317656576, 12884901888, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589263273303702765568, 1266637395197952, 1407374883553280, 0, 1125899906842624, 560768060721761383892631767461396480, 0, 373845373814507589263273303702765568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27647956944205586551454577241402074203272, 0, 0, 22118365555366449975449663891955037242376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27222603957032274626979810681822086430720, 0, 0, 21778083165627800405646705153925317656576, 0, 0, 0, 0, 5704427701027032306735164424320, 373856782669909643327816405287436800, 22118365555346642632589642903897210094592, 560785174004864464989472808117469824, 373856782669909643327816405287436800, 0, 0, 0, 0, 27222603957009991706272673836871620493312, 0, 21778083165607993365018139069524784185344, 0, 0, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 0, 0, 0, 0, 0, 0, 27647956944183303290737053629837152879744, 0, 22118365555346642632589642903897210094592, 0, 0, 0, 27222603957009991706272673836871620493312, 0, 21778083165607993365018139069524784185344]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 18, 25, 31], [1, 2, 7, 8, 9, 11, 12, 13, 27, 29, 30, 35, 36, 39, 41, 59, 61, 62, 67, 69, 71, 72, 75, 77, 79, 81, 91, 93, 95, 97, 99, 100, 102, 103, 120, 121, 123, 124], #[0, 2, 4, 0, 0, 0, 0, 128, 68719476992, 21267658073763456382591935296816808448, 0, 2048, 4722366482869645217792, 158458742880167906644460576768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 168359845342811719586377891840, 0, 0, 0, 0, 103079215104, 68719476736, 0, 0, 198070406285660846732638945280, 0, 158456325028528677386111156224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 4724672325878858907648, 23926103924128486307176023462179241984, 0, 0, 0, 0, 31901471898837981687561132395110334464, 0, 21267647932558654556756723323191164928, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 210453017887723000841583470596, 0, 168362414310178400673374150660, 0, 198073428600209883305575720960, 0, 158458742880167906644460576768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 210449806678514649482838147072, 0, 168359845342811719586377891840, 0, 198070406285660846732638945280, 0, 158456325028528677386111156224, 0, 35889172999475832392557620552175452804, 23926115332983888361240636932508090884, 0, 31901487110645184426313950355548799616, 21267658073763456382591935296816808448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886192729311460700346682179584, 23926103924128486307176023462179241984, 0, 31901471898837981687561132395110334464, 21267647932558654556756723323191164928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 19, 20, 29, 30, 32], [1, 2, 3, 7, 9, 10, 11, 12, 13, 14, 43, 45, 46, 47, 51, 53, 54, 55, 56, 59, 62, 63, 67, 70, 71, 73, 74, 99, 100, 101, 102, 103, 104, 114, 115, 116, 117, 118, 119, 120, 122, 123, 125], #[0, 540687041982134286, 4, 8, 0, 0, 0, 5704427701027032306735164424320, 0, 373856782669909643327816405287436800, 22817710804108129226940657697792, 2048, 540431955284490240, 9444732965739290435584, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 540687041982103552, 373845373814507589263273303702765568, 747690747629015178526546607405531136, 0, 0, 0, 186922686907253794629349667665608704, 0, 373845373814507589263202934958587904, 747690747629015178526405869917175808, 540431955284459520, 540431955284459520, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 9223372036854775808, 0, 0, 0, 59815259810321215608836891019703222272, 0, 0, 47852207848256972605128674887503708160, 2361183241434822606848, 0, 9444732965739290427392, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 373856782669909643327816405287436800, 22817710804108129226940657697792, 5704427701027032306735164424320, 373856782669909643327816405287436800, 22817710804108129226940657697792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 186922686907253794629349667665608704, 373845373814507589263202934958587904, 747690747629015178526405869917175808, 186922686907253794629349667665608704, 373845373814507589263202934958587904, 747690747629015178526405869917175808, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 20, 30, 31], [2, 3, 7, 9, 10, 11, 13, 14, 43, 46, 47, 51, 54, 55, 57, 59, 62, 63, 67, 69, 71, 74, 99, 100, 101, 102, 103, 104, 114, 116, 117, 119, 120, 121, 123, 124], #[0, 0, 4, 8, 0, 0, 0, 5704427701027032306735164424320, 0, 23926115332983888356628950914080702976, 747713565339819286655632810574873600, 2048, 0, 144115188075864064, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 747690747629015178526546607405531136, 0, 0, 0, 934613434536268973155755537582784512, 0, 0, 747690747629015178526405869917175808, 180143985094819840, 0, 144115188075855872, 0, 576460752303423488, 0, 0, 23926103924128486307176023462179241984, 18898689303515435630592, 0, 0, 0, 35889155886192729306272553575951368192, 0, 23926103924128486302564337443751854080, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 23926115332983888356628950914080702976, 747713565339819286655632810574873600, 5704427701027032306735164424320, 23926115332983888356628950914080702976, 747713565339819286655632810574873600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934613434536268973155755537582784512, 0, 747690747629015178526405869917175808, 934613434536268973155755537582784512, 0, 747690747629015178526405869917175808, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[9, 15, 29, 32], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 50, 51, 53, 59, 62, 63, 64, 65, 67, 70, 99, 100, 101, 102, 103, 104, 114, 115, 117, 118, 120, 122, 123, 125], #[0, 0, 4, 8, 16, 36893488147419103264, 1125899906842688, 5704427701027032306735164424320, 0, 373856782669909643327816405287436800, 47852230665967776713257901828161405952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589263273303702765568, 1266637395197952, 1407374883553280, 0, 1125899906842624, 560768060721761383892552602624196608, 0, 373845373814507589263202934958587904, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 41505174165846491136, 47852207848256972614352046924358483968, 55340232221128654848, 36893488147419103232, 0, 59815259810321215608836891019703222272, 0, 0, 47852207848256972605128674887503708160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 373856782669909643327816405287436800, 47852230665967776713257901828161405952, 5704427701027032306735164424320, 373856782669909643327816405287436800, 47852230665967776713257901828161405952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 6, 15, 18, 23, 31, 33, 36], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 20, 22, 23, 26, 27, 29, 31, 35, 36, 59, 61, 62, 64, 65, 67, 69, 71, 72, 75, 77, 78, 79, 82, 83, 85, 86, 87, 90, 91, 94, 99, 100, 101, 102, 103, 105, 106, 108, 110, 120, 121, 123, 124, 126, 127, 128, 129, 130, 132, 134], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 128, 68719476992, 21267658073763456382591935296816808448, 0, 2048, 4722366482869645217792, 0, 1242775742563838791665074176, 32768, 0, 0, 1361129548813430954086407793649668849664, 524288, 5242880, 0, 4194304, 1392682544196052809337012224, 0, 0, 1237940039285380274966233088, 134217728, 0, 69256347648, 0, 21778072781034083335991448092657781309440, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 4724672325878858907648, 4611686018427387904, 0, 55340232221128654848, 36893488147419103232, 0, 31901471898837981687561132395110334464, 0, 21267647932558654556756723323191164928, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 37778931862957161709568, 0, 1531270651144261922327140853405194387456, 302231454903657293676544, 1398122710384318640547692544, 0, 0, 1242775742563838791597948928, 9671406556917033397649408, 0, 1361129467683792539479726097860663443456, 1315311291740716542080319488, 1392682544196052809261514752, 0, 0, 1237940039285380274899124224, 27222589353697359997777105439489641152512, 0, 0, 21778071482959868702284540960031551520768, 0, 0, 0, 0, 633825300114114700748351602688, 1267650600228229401496703205376, 22118355150470515959282715418682422460416, 31901487110645183688444187407166734336, 21267658073763455792296124938111156224, 0, 2041694323220088402690270188274116984832, 1361129548813392268460180125516077989888, 0, 27222590976267845369203602510321559797760, 0, 21778072781014276295362882008257247838208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886192728568402790627569303552, 23926103924128485712268527085046202368, 0, 31901471898837980949691369446728269824, 21267647932558653966460912964485513216, 0, 85070591730234615865843651857942052864, 1531270651144223085585185733442956951552, 22118353849861000125119349483064933744640, 2041694201525630780780247644590609268736, 1361129467683753853853498429727072845824, 0, 27222589353675077077069968594541456916480, 0, 21778071482940061661655974875633165533184]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[16, 19, 26, 31, 33, 36], [2, 3, 4, 6, 7, 9, 11, 13, 14, 15, 18, 27, 31, 39, 42, 59, 62, 63, 64, 66, 67, 69, 71, 73, 75, 77, 78, 79, 82, 83, 85, 91, 94, 95, 98, 99, 100, 101, 102, 103, 105, 106, 108, 110, 120, 121, 123, 124, 126, 127, 128, 129, 130, 132, 134], #[0, 0, 4, 8, 59815288332459742096681150766634781912, 0, 47852230665967795685734181638435259464, 35889172999475832392557620552175452804, 0, 23926115332983888361240636932508090884, 0, 2048, 0, 9444732965739290435584, 318155425799621193563887386624, 18630468489742498323452800068865661108868, 0, 0, 12420312326496655941811239739627187470852, 0, 0, 0, 0, 0, 0, 0, 0, 22370303376535864865500725256, 0, 0, 0, 19884714112476324325008867336, 0, 0, 0, 0, 0, 0, 0, 357924854024573842759373307904, 0, 0, 318155425799621193563887386624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 47852207848256991577604954697777545216, 59815259810321236961519617090812641280, 0, 47852207848256991577604954697777545216, 35889155886192729311460700346682179584, 0, 23926103924128486307176023462179241984, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 2485589264059540540491857920, 0, 12420312315087800539757175126156858621952, 19884714112476324325008867328, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 18630468472629215220371703148660167835648, 0, 12420312315087800539757175126156858621952, 0, 0, 0, 0, 0, 22370303376535864865500725248, 0, 0, 19884714112476324325008867328, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 5704427701027032306735164424320, 11408855402054064613470328848896, 24840624652973427169510003154929366074368, 35889172999475832387369473781444641408, 23926115332983888356628950914080702976, 0, 18630468489730070377132502366162664817280, 12420312326486713584755001577464683037184, 0, 31050780810512356260860471636892183430144, 0, 24840624652973427169510003154929366074368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 6210156157538929091350468481962817355776, 12420312315077858182700936963994354188288, 24840624630155716365401873927988708376576, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 15, 17, 19, 21, 26, 27], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 24, 27, 30, 31, 35, 37, 39, 42, 59, 61, 62, 64, 65, 67, 68, 71, 73, 75, 76, 78, 79, 80, 82, 83, 84, 87, 88, 91, 94, 95, 98, 99, 100, 102, 103, 108, 109, 111, 112], #[0, 2, 4, 8, 16, 36893488147419103264, 4194368, 128, 295147905179352826112, 5202438063336653463742607393817088, 0, 2048, 310693935640959697916268544, 9444732965739290435584, 316917485760335813288921153536, 32768, 0, 328827822935179135536988160, 0, 4718592, 5242880, 0, 4194304, 464227514732017603112337408, 309485009821345068741558272, 0, 0, 134217728, 0, 0, 5841333965851681082096946883067904, 336719690685623439172755783680, 0, 0, 0, 7788445287802241442795916292521984, 0, 5192296858534827628530633768173568, 0, 356526731314189524118750101504, 0, 0, 316912650057057354772222312448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 4611686018427387904, 0, 55340232221128654848, 36893488147419103232, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 642241841670271749064704, 330112306618519679034986496, 0, 336724828620356801344600817664, 604462909807314587355136, 310693935640959697916268544, 0, 316917485760335813288921153536, 493241734402768703305285632, 328827822935179135536857088, 0, 0, 464227514732017603112337408, 309485009821345068741558272, 0, 0, 378809652021326369066934337536, 0, 0, 336719690685623439170608300032, 356526731314189524118750101504, 0, 0, 316912650057057354772222312448, 8779114231880602720065591055483524, 5852742821253735146710417211916804, 0, 7803657095004980195613876730987136, 5202438063336653463742607393817088, 0, 0, 0, 0, 8762000948777521623145385562210304, 5841333965851681082096946883067904, 0, 7788445287802241442795916292521984, 5192296858534827628530633768173568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[11, 17, 20, 30], [1, 3, 7, 8, 10, 11, 12, 14, 43, 45, 47, 51, 54, 55, 56, 59, 61, 63, 67, 68, 71, 74, 99, 101, 102, 104, 114, 116, 117, 119], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 664634280302061588140341875900941312, 2048, 72057594037932032, 0, 18889465931478580871168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 0, 747690747629015178526546607405531136, 0, 0, 0, 830767497365572420585145610998382592, 0, 0, 664613997892457936469917928649654272, 108086391056891904, 72057594037927936, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 18898689303515435630592, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934641956674774108317438746986284168, 0, 747713565339819286655773548063228936, 830792850377576985173175545062491264, 0, 664634280302061588140341875900941312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934613434536268973155905071164162048, 0, 747690747629015178526546607405531136, 830767497365572420585145610998382592, 0, 664613997892457936469917928649654272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[20, 22, 31, 34], [2, 3, 7, 9, 11, 13, 14, 15, 18, 19, 23, 25, 59, 62, 63, 67, 69, 71, 74, 75, 77, 78, 79, 81, 83, 85, 86, 87, 89, 99, 100, 101, 102, 103, 105, 107, 120, 121, 123, 124, 126, 128, 129, 131], #[0, 0, 4, 8, 0, 0, 0, 35889172999475832392557620552175452804, 0, 23926115332983888361240636932508090884, 0, 2048, 0, 159077712899810596781943693312, 18889465931478580871168, 2485589264059540540491857920, 0, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 0, 0, 0, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 23926103924128486307176023462179241984, 18898689303515435630592, 0, 0, 0, 35889155886192729311460700346682179584, 0, 23926103924128486307176023462179241984, 0, 21250649172913403461632, 0, 0, 18889465931478580854784, 2485589264059540540491857920, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 2485589264059540540491857920, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 23926115332983888356628950914080702976, 24840624652973427169510003154929366074368, 35889172999475832387369473781444641408, 23926115332983888356628950914080702976, 0, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[19, 23, 32, 33], [2, 3, 7, 10, 11, 13, 14, 15, 18, 19, 23, 26, 59, 62, 63, 67, 70, 71, 73, 75, 77, 78, 79, 82, 83, 85, 86, 87, 90, 99, 100, 101, 102, 104, 105, 106, 120, 122, 123, 125, 126, 127, 129, 130], #[0, 0, 4, 8, 0, 0, 0, 59815288332459720753798257484683543688, 0, 0, 47852230665967776722481273865016181768, 2048, 0, 9444732965739290435584, 318155425799621193563887386624, 2485589264059540540491857920, 0, 0, 12420312315087800539757175126156858621952, 338040139912097517888896237568, 0, 0, 0, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 47852207848256972614352046924358483968, 0, 0, 0, 59815259810321215618636723808861421568, 0, 0, 47852207848256972614352046924358483968, 11805916207174113034240, 0, 9444732965739290427392, 0, 2485589264059540540491857920, 0, 12420312315087800539757175126156858621952, 338040139912097517888896237568, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 2485589264059540540491857920, 0, 12420312315087800539757175126156858621952, 338040139912097517888896237568, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 12420312326486713584755001577464683037184, 47852230665967776713257901828161405952, 59815288332459720743998424695525344384, 0, 47852230665967776713257901828161405952, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[13, 22, 29, 34], [2, 3, 7, 9, 11, 13, 14, 15, 18, 19, 23, 25, 43, 46, 47, 51, 53, 55, 58, 75, 77, 78, 79, 81, 83, 85, 86, 87, 89, 99, 100, 101, 102, 103, 105, 107, 114, 115, 117, 118, 126, 128, 129, 131], #[0, 0, 4, 8, 0, 0, 0, 560785174004864464989551972954669700, 0, 373856782669909643327886774031614468, 0, 2048, 0, 159077712899810596781943693312, 288230376151728128, 2485589264059540540491857920, 0, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 0, 0, 0, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589263273303702765568, 288371113640067072, 0, 0, 0, 560768060721761383892631767461396480, 0, 373845373814507589263273303702765568, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 2485589264059540540491857920, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 373856782669909643327816405287436800, 24840624652973427169510003154929366074368, 560785174004864464989472808117469824, 373856782669909643327816405287436800, 0, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 0, 0, 0, 0, 0, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 0, 0, 0, 0, 0, 0, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 8, 16, 31, 33, 34], [2, 3, 4, 5, 6, 7, 9, 15, 18, 19, 20, 22, 43, 46, 48, 49, 59, 62, 63, 64, 66, 67, 69, 75, 77, 78, 83, 85, 86, 99, 100, 101, 102, 103, 105, 106, 107, 120, 121, 123, 124, 126, 127, 128, 129, 130, 131], #[0, 0, 4, 8, 16, 36894051105964556320, 64, 35889172999475832392557620552175452804, 0, 23926115332983888361240636932508090884, 0, 0, 0, 0, 0, 32768, 0, 0, 1361129548813430954086407793649668849664, 524288, 5242880, 0, 4194304, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60529302595723100212, 0, 0, 41505807494210125860, 0, 55341076658946834480, 36894051105964556320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 23926103924128486307176023462179241984, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 35889155886192729311460700346682179584, 0, 23926103924128486307176023462179241984, 0, 0, 0, 0, 0, 765635366770765759395537195354892042240, 0, 1531270733541550937162051950690902999040, 3062541467083101874324103901381805998080, 0, 0, 0, 0, 680564774406705805636646979791436677120, 0, 1361129548813430954086407793649668849664, 2722259097626861908172815587299337699328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 633825300114114700748351602688, 1267650600228229401496703205376, 3062541467083024200840193661457330601984, 35889172999475831649499710833062576128, 23926115332983887766333140555375050752, 0, 680564774406696134230090062758038994944, 1361129548813392268460180125516077989888, 2722259097626784536920360251032155979776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886192728568402790627569303552, 23926103924128485712268527085046202368, 0, 35889155886192728568402790627569303552, 23926103924128485712268527085046202368, 0, 765635366770756050210048415364332650496, 1531270733541512100420096830728665300992, 3062541467083024200840193661457330601984, 680564774406696134230090062758038994944, 1361129548813392268460180125516077989888, 2722259097626784536920360251032155979776, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[31]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness031
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 16, 31, 34], [2, 3, 4, 5, 6, 7, 9, 15, 18, 19, 20, 21, 59, 62, 63, 64, 66, 67, 69, 75, 78, 83, 86, 99, 100, 101, 102, 103, 105, 107, 120, 121, 123, 124, 126, 128, 129, 131], #[0, 0, 4, 8, 16, 2097184, 73786976294838206528, 35889172999475832392557620552175452804, 0, 23926115332983888361240636932508090884, 0, 0, 0, 0, 0, 32768, 0, 0, 2359296, 2722259097626861908172815587299337699328, 3145728, 2097152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 23926103924128486307176023462179241984, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 35889155886192729311460700346682179584, 0, 23926103924128486307176023462179241984, 0, 0, 0, 0, 0, 3828176833853867633719641096736698040328, 0, 0, 3062541467083101874324103901381805998088, 0, 0, 0, 0, 3402823872033567713809462567090774376448, 0, 0, 2722259097626861908172815587299337699328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 633825300114114700748351602688, 23926115332983887766333140555375050752, 3062541467083024200840193661457330601984, 35889172999475831649499710833062576128, 23926115332983887766333140555375050752, 0, 3402823872033480671150450313790194974720, 0, 2722259097626784536920360251032155979776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35889155886192728568402790627569303552, 23926103924128485712268527085046202368, 0, 35889155886192728568402790627569303552, 23926103924128485712268527085046202368, 0, 3828176833853780251050242076821663252480, 0, 3062541467083024200840193661457330601984, 3402823872033480671150450313790194974720, 0, 2722259097626784536920360251032155979776, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[1, 9, 12, 23], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 46, 47, 48, 50, 55, 57, 75, 78, 79, 82, 83, 86, 87, 90], #[0, 0, 4, 8, 16, 2097184, 1125899906842688, 0, 0, 0, 0, 2048, 0, 144115188075864064, 1242775742563838791665074176, 32768, 0, 0, 2359296, 1315311291740716542147952640, 3145728, 2097152, 0, 1392682544196052809337012224, 0, 0, 1237940039285380274966233088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 1266637395197952, 1407374883553280, 0, 1125899906842624, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1485505379783338555657996296, 0, 0, 1320449226474078716140470280, 1398122710384318640623208448, 0, 0, 1242775742563838791665074176, 1479725203208306109916413952, 0, 0, 1315311291740716542147952640, 1392682544196052809337012224, 0, 0, 1237940039285380274966233088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[33]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness033
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[19, 26, 27, 32], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 37, 39, 42, 59, 62, 63, 67, 70, 71, 73, 75, 78, 79, 82, 91, 94, 95, 98, 99, 100, 101, 102, 103, 104, 108, 109, 111, 112, 120, 122, 123, 125], #[0, 0, 4, 8, 0, 0, 0, 5704427701027032306735164424320, 0, 12420312326486713584755001577464683037184, 47852230665967776713257901828161405952, 2048, 0, 9444732965739290435584, 318155425799621193563887386624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 0, 12420312315087800539757175126156858621952, 338040139912097517888896237568, 0, 0, 0, 18630468472616787274051405445957171544064, 0, 12420312315077858182700936963994354188288, 0, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 47852207848256972614352046924358483968, 0, 0, 0, 59815259810321215608836891019703222272, 0, 0, 47852207848256972605128674887503708160, 11805916207174113034240, 0, 9444732965739290427392, 0, 380295157401109707624874035208, 0, 0, 338040139912097517888896253960, 357924854024573842759373309952, 0, 0, 318155425799621193563887386624, 0, 0, 0, 0, 0, 0, 0, 0, 380295157401109707624874016768, 0, 0, 338040139912097517888896237568, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 5704427701027032306735164424320, 12420312326486713584755001577464683037184, 47852230665967776713257901828161405952, 5704427701027032306735164424320, 12420312326486713584755001577464683037184, 47852230665967776713257901828161405952, 0, 0, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 0, 0, 0, 0, 0, 0, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 59815259810321215608836891019703222272, 0, 47852207848256972605128674887503708160, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[13, 25, 29, 34], [2, 3, 7, 9, 11, 13, 14, 15, 19, 27, 30, 39, 41, 43, 46, 47, 51, 53, 55, 58, 75, 77, 78, 79, 81, 83, 86, 91, 93, 95, 97, 99, 100, 101, 102, 103, 105, 107, 114, 115, 117, 118, 126, 128, 129, 131], #[0, 0, 4, 8, 0, 0, 0, 560785174004864464989551972954669700, 0, 373856782669909643327886774031614468, 0, 2048, 0, 159077712899810596781943693312, 288230376151728128, 31050780816239154265264039808492848579720, 0, 0, 0, 24840624652993311883622479479254374941704, 0, 0, 0, 0, 0, 0, 0, 211275087445060948680425908228, 0, 0, 169020069956048758944448126980, 0, 0, 0, 0, 0, 0, 0, 0, 198847141124763245977429616640, 0, 159077712899810596781943693312, 0, 8796093022208, 0, 0, 373845373814507589263273303702765568, 288371113640067072, 0, 0, 0, 560768060721761383892631767461396480, 0, 373845373814507589263273303702765568, 0, 324259173170675712, 0, 0, 288230376151711744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 169020069956048758944448118784, 24840624630175601079514350252313717243904, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 31050780787717015760128878274817026457600, 0, 0, 24840624630175601079514350252313717243904, 0, 0, 0, 0, 211275087445060948680425897984, 0, 169020069956048758944448118784, 0, 198847141124763245977429606400, 0, 159077712899810596781943685120, 0, 5704427701027032306735164424320, 373856782669909643327816405287436800, 24840624652973427169510003154929366074368, 560785174004864464989472808117469824, 373856782669909643327816405287436800, 0, 31050780816216783961887503943627347854464, 0, 24840624652973427169510003154929366074368, 0, 0, 0, 0, 0, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 560768060721761383892552602624196608, 373845373814507589263202934958587904, 0, 0, 0, 0, 0, 0, 0, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 31050780787694645456752342409951525732352, 0, 24840624630155716365401873927988708376576, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[12, 26, 27, 30], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 37, 39, 42, 43, 46, 47, 51, 54, 55, 57, 75, 78, 79, 82, 91, 94, 95, 98, 99, 100, 101, 102, 103, 104, 108, 109, 111, 112, 114, 116, 117, 119], #[0, 0, 4, 8, 0, 0, 0, 5704427701027032306735164424320, 0, 12420312326486713584755001577464683037184, 747713565339819286655632810574873600, 2048, 0, 144115188075864064, 318155425799621193563887386624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 0, 12420312315087800539757175126156858621952, 338040139912097517888896237568, 0, 0, 0, 18630468472616787274051405445957171544064, 0, 12420312315077858182700936963994354188288, 0, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 8796093022208, 0, 0, 144185556820033536, 747690747629015178526546607405531136, 0, 0, 0, 934613434536268973155755537582784512, 0, 0, 747690747629015178526405869917175808, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 380295157401109707624874035208, 0, 0, 338040139912097517888896253960, 357924854024573842759373309952, 0, 0, 318155425799621193563887386624, 0, 0, 0, 0, 0, 0, 0, 0, 380295157401109707624874016768, 0, 0, 338040139912097517888896237568, 357924854024573842759373291520, 0, 0, 318155425799621193563887370240, 5704427701027032306735164424320, 12420312326486713584755001577464683037184, 747713565339819286655632810574873600, 5704427701027032306735164424320, 12420312326486713584755001577464683037184, 747713565339819286655632810574873600, 0, 0, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 934613434536268973155755537582784512, 0, 747690747629015178526405869917175808, 934613434536268973155755537582784512, 0, 747690747629015178526405869917175808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[20, 25, 26, 31, 32, 35], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 39, 41, 42, 59, 62, 63, 67, 69, 70, 71, 74, 75, 77, 78, 79, 81, 82, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 108, 109, 120, 121, 122, 123, 124, 125, 126, 127, 132, 133], #[0, 0, 4, 8, 0, 0, 0, 11963057666491944031316983619667361920, 0, 23926115332983888361240636932508090880, 47852230665967776722481273865016181760, 2048, 0, 159077712899810596781943693312, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 0, 9942357056238162162504433664, 338040139912097517888896237568, 0, 0, 0, 0, 0, 0, 0, 39769428224952649195485921280, 0, 159077712899810596781943685120, 318155425799621193563887370240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 23926103924128486307176023462179241984, 9223372036854775808, 0, 0, 0, 11963051962064243004284676884502937600, 0, 23926103924128486307176023462179241984, 47852207848256972614352046924358483968, 21250649172913403461632, 0, 0, 18889465931478580854784, 2485589264059540540491857920, 0, 9942357056238162162504433664, 338040139912097517888896237568, 39769428224952649195485921280, 0, 159077712899810596781943685120, 318155425799621193563887370240, 0, 0, 0, 0, 0, 0, 0, 0, 2485589264059540540491857920, 0, 9942357056238162162504433664, 338040139912097517888896237568, 39769428224952649195485921280, 0, 159077712899810596781943685120, 318155425799621193563887370240, 5704427701027032306735164424320, 11408855402054064613470328848896, 47852230665967776713257901828161405952, 11963057666491944030740522867363938432, 23926115332983888356628950914080702976, 47852230665967776713257901828161405952, 0, 0, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11963051962064243003708216132199514112, 23926103924128486302564337443751854080, 47852207848256972605128674887503708160, 11963051962064243003708216132199514112, 23926103924128486302564337443751854080, 47852207848256972605128674887503708160, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0, 0, 0, 0, 18630468472616787274051405445957171544064, 12420312315077858182700936963994354188288, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[13, 16, 19, 29, 30, 31], [2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 43, 46, 47, 51, 53, 54, 55, 58, 59, 62, 63, 64, 66, 67, 69, 71, 73, 99, 100, 101, 102, 103, 104, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124], #[0, 0, 4, 8, 59815288332459742096681150766634781912, 0, 47852230665967795685734181638435259464, 5704427701027032306735164424320, 0, 11408855402054064613470328848896, 747713565339819286655632810574873600, 2048, 0, 9444732965739290435584, 288230376151728128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 373845373814507589263273303702765568, 140737488355328, 0, 0, 0, 186922686907253794629349667665608704, 0, 373845373814507589263202934958587904, 747690747629015178526405869917175808, 324259173170675712, 0, 0, 288230376151711744, 576460752303423488, 0, 0, 4611686018427387904, 47852207848256991577604954697777545216, 59815259810321236961519617090812641280, 0, 47852207848256991577604954697777545216, 35889155886192729306272553575951368192, 0, 23926103924128486302564337443751854080, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5704427701027032306735164424320, 11408855402054064613470328848896, 747713565339819286655632810574873600, 5704427701027032306735164424320, 11408855402054064613470328848896, 747713565339819286655632810574873600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 186922686907253794629349667665608704, 373845373814507589263202934958587904, 747690747629015178526405869917175808, 186922686907253794629349667665608704, 373845373814507589263202934958587904, 747690747629015178526405869917175808, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 35889155886192729306272553575951368192, 23926103924128486302564337443751854080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial155
