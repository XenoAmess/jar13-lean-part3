module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial067MaskPermissionsClauses
public import FiniteTopologyR865CoordinateWitnessBitwisePermission
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial067MaskPermissionsClauseBinding

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace BitMaskTables
open CategoricalFence R865PackedRowLabelOrder

def order : StrictOrder 73 subdivision :=
  subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence

def lower : Array Nat := #[1, 2, 4, 8, 16, 32, 104, 176, 256, 772, 1288, 2320, 4096, 12289, 20482, 36868, 65536, 196609, 327682, 589828, 1114120, 2162704, 4259872, 13697128, 23134384, 33620224, 101253892, 168887560, 304154896, 536870912, 1610612737, 2684354562, 4831838212, 9126805512, 17716740112, 34896609312, 112206020712, 189515432112, 275414778112, 829465559812, 1383516341512, 2491617904912, 4398046511104, 13194139533313, 21990232555522, 39582418599940, 74766790688776, 145135534866448, 285873023221792, 919191720820840, 1552510418419888, 2256197860196608, 6794981859656452, 11333765859116296, 20411333858035984, 36028797018963968, 108086391056891906, 180143985094823936, 540431955284480002, 612489549322452992, 1837468647967490050, 2305843009213693952, 6917529027641082112, 11529215046068473856, 20752587082923311104, 62257761248803356928, 76092819304588771328, 228278458187570479360, 297453752586613030912, 892363500763559756032, 1182933492523643961344, 3553484221183397203968, 5924323180219302215680]
def upper : Array Nat := #[8797166903297, 1513227069130293250, 4539338117906948, 9641694917035080, 19283389834070160, 1970565384503520, 563018681286720, 1126037362573440, 779408718235105758976, 4504149450293760, 9008298900587520, 18016597801175040, 2370838959035905011712, 8192, 288230376151728128, 32768, 4779436097348220944384, 131072, 1152921504607109120, 67633152, 143654912, 287309824, 29360128, 8388608, 16777216, 36893488147922419712, 67108864, 134217728, 268435456, 221360933282024259584, 1073741824, 2147483648, 554050781184, 1176821039104, 2353642078208, 240518168576, 68719476736, 137438953472, 147573956712845017088, 549755813888, 1099511627776, 2199023255552, 885479739937030930432, 8796093022208, 17592186044416, 4538783999459328, 9640517952339968, 19281035904679936, 1970324836974592, 562949953421312, 1125899906842624, 590329587355910930432, 4503599627370496, 9007199254740992, 18014398509481984, 8266411159234073853952, 1513209474796486656, 2361615586999050174464, 288230376151711744, 4724095865126555484160, 1152921504606846976, 9442427122730076733440, 779374937114228555776, 2370406613471677382656, 4777706715090773868544, 36893488147419103232, 221360928884514619392, 147573952589676412928, 885443715538058477568, 590295810358705651712, 8264141345021879123968, 2361183241434822606848, 4722366482869645213696]

private theorem lowerRecorded :
    relationMasksCheck 73 lower (fun v w => leEncoded subdivision w v) = true := by
  decide +kernel

private theorem upperRecorded :
    relationMasksCheck 73 upper (fun v w => leEncoded subdivision v w) = true := by
  decide +kernel

theorem lowerExact (v u : Fin 73) : (coordinateImages lower v).testBit u.val = true ↔
    (show CategoryOrder order from u) ≤ (show CategoryOrder order from v) := by
  rw [bit_of_checked_relationMasks lowerRecorded v u]
  exact leEncoded_iff order u v

theorem upperExact (v u : Fin 73) : (coordinateImages upper v).testBit u.val = true ↔
    (show CategoryOrder order from v) ≤ (show CategoryOrder order from u) := by
  rw [bit_of_checked_relationMasks upperRecorded v u]
  exact leEncoded_iff order v u

#print axioms lowerExact
#print axioms upperExact

end BitMaskTables

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness000
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 14, 18, 20], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 38, 41, 42, 46, 47, 48, 50, 51, 53], #[0, 0, 0, 8, 16, 32, 68719476800, 1125899906842752, 256, 0, 9007199254742016, 2199023257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 77309411328, 2216203124736, 103079215104, 68719476736, 0, 2473901162496, 0, 0, 2199023255552, 4398046511104, 0, 0, 0, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[0]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness000
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 0).take 1

theorem originalWitnessesChecked000To001 :
    (originalWitnessWindow000To001).all originalWitnessChecker = true :=
  OriginalBitwiseWitness000.archivedCoordinatePassed

#print axioms originalWitnessesChecked000To001

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 13, 14, 17, 18, 26], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 38, 40, 41, 42, 46, 47, 48, 49, 50, 51, 61, 62, 68, 69], #[0, 0, 0, 8, 16, 32, 64, 1125899906842752, 256, 0, 1099511628800, 2199023257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 8589934592, 2216203124736, 103079215104, 68719476736, 0, 274877906944, 0, 1099511627776, 2199023255552, 4398046511104, 0, 0, 0, 633318697598976, 1266637395197952, 281474976710656, 562949953421312, 1125899906842624, 590329587355910930432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 892395272251555974940, 594941273374338322176, 0, 0, 0, 0, 0, 885477743223914889216, 590329587355910930432, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness001
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 1).take 1

theorem originalWitnessesChecked001To002 :
    (originalWitnessWindow001To002).all originalWitnessChecker = true :=
  OriginalBitwiseWitness001.archivedCoordinatePassed

#print axioms originalWitnessesChecked001To002

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[11, 13, 17, 21], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 37, 38, 40, 42, 46, 47, 48, 49, 51, 54], #[0, 0, 0, 8, 16, 32, 562949953421376, 137438953600, 256, 0, 1099511628800, 18014398509484032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 1108101562368, 154618822656, 171798691840, 0, 137438953472, 1374389534720, 0, 1099511627776, 0, 4398046511104, 0, 0, 0, 633318697598976, 18155135997837312, 844424930131968, 562949953421312, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[11, 13, 14, 17, 18, 20], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 37, 38, 40, 41, 42, 46, 47, 48, 49, 50, 51, 53], #[0, 0, 0, 8, 16, 32, 562949953421376, 128, 256, 0, 1024, 2199023257600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 1108101562368, 17179869184, 171798691840, 0, 137438953472, 274877906944, 0, 1099511627776, 2199023255552, 4398046511104, 0, 0, 0, 70368744177664, 1266637395197952, 281474976710656, 562949953421312, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 11, 18, 20, 21, 25], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 37, 38, 42, 46, 47, 48, 50, 51, 53, 54, 61, 62, 66, 67], #[0, 0, 0, 8, 16, 32, 68719476800, 128, 256, 0, 9007199254742016, 18014398509484032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 77309411328, 154618822656, 34359738368, 68719476736, 137438953472, 147573956712845017088, 0, 0, 0, 4398046511104, 0, 0, 0, 9077567998918656, 140737488355328, 1407374883553280, 0, 1125899906842624, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 228278462065925951260, 152185642731272408832, 0, 0, 0, 221360933038284865536, 147573956712845017088, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 11, 13, 18, 20, 21], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 37, 38, 40, 42, 46, 47, 48, 50, 51, 53, 54], #[0, 0, 0, 8, 16, 32, 68719476800, 128, 256, 0, 1024, 18014398509484032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 8589934592, 154618822656, 34359738368, 68719476736, 137438953472, 1374389534720, 0, 1099511627776, 0, 4398046511104, 0, 0, 0, 9077567998918656, 140737488355328, 1407374883553280, 0, 1125899906842624, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[5]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness005
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 5).take 1

theorem originalWitnessesChecked005To006 :
    (originalWitnessWindow005To006).all originalWitnessChecker = true :=
  OriginalBitwiseWitness005.archivedCoordinatePassed

#print axioms originalWitnessesChecked005To006

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 13, 14, 17, 18, 21], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 38, 40, 41, 42, 46, 47, 48, 49, 50, 51, 54], #[0, 0, 0, 8, 16, 32, 64, 1125899906842752, 256, 0, 1099511628800, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 8589934592, 2216203124736, 103079215104, 68719476736, 0, 274877906944, 0, 1099511627776, 2199023255552, 4398046511104, 0, 0, 0, 633318697598976, 140737488355328, 281474976710656, 562949953421312, 1125899906842624, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 11, 17, 20, 21, 25], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 37, 38, 42, 46, 47, 48, 49, 51, 53, 54, 61, 62, 66, 67], #[0, 0, 0, 8, 16, 32, 64, 137438953600, 256, 0, 9007199254742016, 18014398509484032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 77309411328, 154618822656, 34359738368, 68719476736, 137438953472, 147573956712845017088, 0, 0, 0, 4398046511104, 0, 0, 0, 70368744177664, 18155135997837312, 844424930131968, 562949953421312, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 228278462065925951260, 152185642731272408832, 0, 0, 0, 221360933038284865536, 147573956712845017088, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness007
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007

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
    ((certificate.witnesses.toList.drop 7).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 7).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness007

def originalWitnessWindow007To008 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 7).take 1

theorem originalWitnessesChecked007To008 :
    (originalWitnessWindow007To008).all originalWitnessChecker = true :=
  OriginalBitwiseWitness007.archivedCoordinatePassed

#print axioms originalWitnessesChecked007To008

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness008
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 73 29 := ⟨[10, 11, 14, 17, 20, 21], [3, 4, 5, 6, 7, 8, 10, 11, 29, 33, 34, 35, 36, 37, 38, 41, 42, 46, 47, 48, 49, 51, 53, 54], #[0, 0, 0, 8, 16, 32, 64, 137438953600, 256, 0, 9007199254742016, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536870912, 0, 0, 0, 77309411328, 17179869184, 34359738368, 68719476736, 137438953472, 2473901162496, 0, 0, 2199023255552, 4398046511104, 0, 0, 0, 70368744177664, 18155135997837312, 844424930131968, 562949953421312, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[8]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 73) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 73).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness008
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness008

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
    ((certificate.witnesses.toList.drop 8).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 8).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness008

def originalWitnessWindow008To009 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 8).take 1

theorem originalWitnessesChecked008To009 :
    (originalWitnessWindow008To009).all originalWitnessChecker = true :=
  OriginalBitwiseWitness008.archivedCoordinatePassed

#print axioms originalWitnessesChecked008To009

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow009To033 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 9).take 24

theorem originalWitnessesChecked009To033 :
    (originalWitnessWindow009To033).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked009To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow033To057 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 33).take 24

theorem originalWitnessesChecked033To057 :
    (originalWitnessWindow033To057).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked033To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow057To081 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 57).take 24

theorem originalWitnessesChecked057To081 :
    (originalWitnessWindow057To081).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked057To081

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow081To105 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 81).take 24

theorem originalWitnessesChecked081To105 :
    (originalWitnessWindow081To105).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked081To105

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow105To129 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 105).take 24

theorem originalWitnessesChecked105To129 :
    (originalWitnessWindow105To129).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked105To129

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow129To153 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 129).take 24

theorem originalWitnessesChecked129To153 :
    (originalWitnessWindow129To153).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked129To153

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow153To177 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 153).take 24

theorem originalWitnessesChecked153To177 :
    (originalWitnessWindow153To177).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked153To177

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow177To201 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 177).take 24

theorem originalWitnessesChecked177To201 :
    (originalWitnessWindow177To201).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked177To201

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow201To225 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 201).take 24

theorem originalWitnessesChecked201To225 :
    (originalWitnessWindow201To225).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked201To225

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow225To249 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 225).take 24

theorem originalWitnessesChecked225To249 :
    (originalWitnessWindow225To249).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked225To249

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow249To273 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 249).take 24

theorem originalWitnessesChecked249To273 :
    (originalWitnessWindow249To273).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked249To273

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow273To297 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 273).take 24

theorem originalWitnessesChecked273To297 :
    (originalWitnessWindow273To297).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked273To297

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow297To319 :
    List (BaseCocycleCoordinateWitness 13 73 29) :=
  (certificate.witnesses.toList.drop 297).take 22

theorem originalWitnessesChecked297To319 :
    (originalWitnessWindow297To319).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked297To319

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067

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
      originalWitnessWindow009To033 ++
      originalWitnessWindow033To057 ++
      originalWitnessWindow057To081 ++
      originalWitnessWindow081To105 ++
      originalWitnessWindow105To129 ++
      originalWitnessWindow129To153 ++
      originalWitnessWindow153To177 ++
      originalWitnessWindow177To201 ++
      originalWitnessWindow201To225 ++
      originalWitnessWindow225To249 ++
      originalWitnessWindow249To273 ++
      originalWitnessWindow273To297 ++
      originalWitnessWindow297To319 := by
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
      originalWitnessesChecked009To033,
      originalWitnessesChecked033To057,
      originalWitnessesChecked057To081,
      originalWitnessesChecked081To105,
      originalWitnessesChecked105To129,
      originalWitnessesChecked129To153,
      originalWitnessesChecked153To177,
      originalWitnessesChecked177To201,
      originalWitnessesChecked201To225,
      originalWitnessesChecked225To249,
      originalWitnessesChecked249To273,
      originalWitnessesChecked273To297,
      originalWitnessesChecked297To319, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 29
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial067
