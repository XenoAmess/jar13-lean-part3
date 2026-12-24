module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial042MaskPermissionsTreeWindow001
public import FiniteTopologyR865CoordinateWitnessBitwisePermission
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial042MaskPermissionsClauseBinding

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace BitMaskTables
open CategoricalFence R865PackedRowLabelOrder

def order : StrictOrder 83 subdivision :=
  subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence

def lower : Array Nat := #[1, 2, 4, 8, 16, 56, 64, 196, 328, 512, 1538, 2564, 4616, 8192, 24577, 40962, 73732, 139272, 270352, 925752, 1056832, 3219652, 5382472, 8388608, 25165825, 41943042, 75497476, 142606344, 276824080, 947912760, 1082130496, 3296723140, 5511315784, 8589934592, 25769803777, 42949672962, 77309411332, 146028888072, 283467841552, 970662608952, 1108101562432, 3375844294852, 5643587027272, 8796093022208, 26388279066632, 43980465111104, 131941395333448, 149533581378048, 448600744137224, 571746046451712, 1715238139469832, 2858730233274432, 8576190702035272, 9015995356151808, 27047986185895944, 45079977820946496, 135239935727763784, 144123992758812672, 432372098535522312, 720621028945952832, 2161865406120198472, 2305843009213693952, 6917529027641081872, 11529215046068469824, 20752587082923246080, 39199331156632805376, 117597993469898661904, 195996655783165042752, 297453748188574908416, 892361244565976383504, 1487268740943914729536, 2363489084452626235392, 7090467253615576743952, 11817445423328283066432, 18891771783283887570944, 56679927053462276145216, 94468082394009408897536, 170044393286209906941952, 510211579664435080339520, 623649838502977090879488, 1871544441037300158169152, 2439104738369173725380608, 7322041481525459918258240]
def upper : Array Nat := #[17196662785, 34393326594, 2269959489668, 1537227898959302952, 5391060956367056273456, 550293209120, 6395423451088148191248832, 2201172836480, 1229557469361996032, 75576310892200498044416, 1024, 2048, 281474976714752, 453605445216767183937536, 16384, 32768, 2162688, 5629499539062784, 73786976294838992896, 524288, 302379035611646418485248, 2097152, 4503599631564800, 1815454899866196634501120, 16777216, 33554432, 2214592512, 90071997513465856, 590295810359510958080, 536870912, 1210106519321745159094272, 2147483648, 72057598332895232, 7270085362114427447410688, 17179869184, 34359738368, 2267742732288, 1441156965999837184, 4722366483694278934528, 549755813888, 4845149740814209480916992, 2199023255552, 1152925902653358080, 9652519396819767937466368, 1537222808747114496, 6384641329169360853401600, 1229553067016323072, 75557864148126788485120, 281474976710656, 453347190799735241834496, 5629499534213120, 302231461659056734732288, 4503599627370496, 1813388864529932583174144, 90071992547409920, 1208925927701020231598080, 72057594037927936, 7253557079415596186075136, 1441151880758558720, 4835705007840773609095168, 1152921504606846976, 9671404251074024183955456, 5391060955541616459776, 6395421606750843561836544, 75576310469988032970752, 453605436772517874237440, 73786976294838206464, 302379028856246970089472, 1815454764758199231840256, 590295810358705651712, 1210106411235346586009600, 7270083200377818806484992, 4722366482869645213696, 4845148011424255989252096, 9652517090985554816794624, 6384639484839760328916992, 75557863725914323419136, 453347182355485940514816, 302231454903657293676544, 1813388729421943762059264, 1208925819614629174706176, 7253554917687775048237056, 4835703278458516698824704]

private theorem lowerRecorded :
    relationMasksCheck 83 lower (fun v w => leEncoded subdivision w v) = true := by
  decide +kernel

private theorem upperRecorded :
    relationMasksCheck 83 upper (fun v w => leEncoded subdivision v w) = true := by
  decide +kernel

theorem lowerExact (v u : Fin 83) : (coordinateImages lower v).testBit u.val = true ↔
    (show CategoryOrder order from u) ≤ (show CategoryOrder order from v) := by
  rw [bit_of_checked_relationMasks lowerRecorded v u]
  exact leEncoded_iff order u v

theorem upperExact (v u : Fin 83) : (coordinateImages upper v).testBit u.val = true ↔
    (show CategoryOrder order from v) ≤ (show CategoryOrder order from u) := by
  rw [bit_of_checked_relationMasks upperRecorded v u]
  exact leEncoded_iff order v u

#print axioms lowerExact
#print axioms upperExact

end BitMaskTables

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness000
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 83 25 := ⟨[12, 16, 17, 19, 20, 23], [3, 4, 5, 6, 8, 23, 27, 28, 30, 32, 33, 37, 38, 39, 40, 42, 43, 44, 45, 46, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 68, 69, 70, 71, 72, 74, 75, 79, 80], #[0, 0, 0, 8, 16, 549755813920, 43980465111104, 0, 87960930222336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 0, 90071996976594944, 590295810358974087168, 0, 45035997347446784, 0, 90071996842377216, 8589934592, 0, 0, 0, 137438953472, 274877906944, 549755813888, 2161733318695976960, 0, 1441156278805069824, 43980465111104, 87960930222336, 43980465111104, 87960930222336, 0, 0, 0, 0, 0, 0, 45035997347446784, 90071996842377216, 45035997347446784, 90071996842377216, 2161733318695976960, 1441156278805069824, 2161733318695976960, 1441156278805069824, 2305843009213693952, 4611686018427387904, 1871246942209133770702848, 0, 0, 0, 0, 295147905179352825856, 590295810358705651712, 1814569321042661173362688, 7083549724304467820544, 4722366482869645213696, 0, 1871246942209133770702848, 1871246942209133770702848, 0, 0, 0, 1814569321042661173362688, 1814569321042661173362688, 0, 0]⟩

theorem originalAddress : certificate.witnesses[0]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 83) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 83).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness000
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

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
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 0).take 1

theorem originalWitnessesChecked000To001 :
    (originalWitnessWindow000To001).all originalWitnessChecker = true :=
  OriginalBitwiseWitness000.archivedCoordinatePassed

#print axioms originalWitnessesChecked000To001

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 83 25 := ⟨[12, 16, 19, 24], [3, 4, 5, 6, 8, 23, 27, 28, 30, 32, 33, 37, 38, 39, 40, 43, 44, 45, 46, 53, 54, 55, 56, 57, 59, 61, 62, 63, 68, 69, 71, 73, 74, 75, 81, 82], #[0, 0, 0, 8, 16, 549755813920, 43980465111104, 0, 90159957772599552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 0, 90071996976594944, 590295810358974087168, 0, 135107994189824000, 0, 90071996842377216, 8589934592, 0, 0, 0, 687194767360, 824633720832, 549755813888, 7263000371230554229571584, 0, 0, 43980465111104, 90159957772599552, 43980465111104, 90159957772599552, 0, 0, 0, 0, 0, 0, 135107994189824000, 90071996842377216, 135107994189824000, 90071996842377216, 7263000371230554229571584, 0, 7263000371230554229571584, 0, 2305843009213693952, 594907496377133039616, 7319677271819986936004608, 0, 0, 0, 0, 885443715538058477568, 590295810358705651712, 0, 7265360833894949161271296, 0, 7262999650653514338664448, 7319677271819986936004608, 7319677271819986936004608, 0, 0, 0, 0, 0, 7262999650653514338664448, 7262999650653514338664448]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 83) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 83).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness001
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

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
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 1).take 1

theorem originalWitnessesChecked001To002 :
    (originalWitnessWindow001To002).all originalWitnessChecker = true :=
  OriginalBitwiseWitness001.archivedCoordinatePassed

#print axioms originalWitnessesChecked001To002

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 83 25 := ⟨[8, 17, 20, 23], [3, 4, 5, 6, 8, 23, 27, 28, 29, 30, 33, 37, 38, 40, 42, 43, 44, 45, 46, 53, 55, 57, 58, 59, 60, 61, 62, 63, 68, 70, 71, 72, 74, 75, 79, 80], #[0, 0, 0, 8, 16, 536870944, 43980465111104, 0, 1441244239735292160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 0, 671088640, 805306368, 536870912, 1814569366078658520809472, 0, 0, 8589934592, 0, 0, 0, 1441156416244023296, 4722366483144523120640, 0, 2161733318695976960, 0, 1441156278805069824, 43980465111104, 1441244239735292160, 43980465111104, 1441244239735292160, 0, 0, 0, 0, 0, 0, 1814569366078658520809472, 0, 1814569366078658520809472, 0, 2161733318695976960, 1441156278805069824, 2161733318695976960, 1441156278805069824, 2305843009213693952, 4726978168888072601600, 1871246942209133770702848, 0, 0, 0, 0, 1814864468947840526188544, 0, 1814569321042661173362688, 7083549724304467820544, 4722366482869645213696, 0, 1871246942209133770702848, 1871246942209133770702848, 0, 0, 0, 1814569321042661173362688, 1814569321042661173362688, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 83) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 83).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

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
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 83 25 := ⟨[12, 15, 18, 24], [3, 4, 5, 6, 8, 13, 17, 18, 20, 22, 33, 37, 38, 39, 40, 43, 44, 45, 46, 49, 50, 51, 52, 57, 59, 61, 62, 63, 65, 66, 71, 73, 74, 75, 81, 82], #[0, 0, 0, 8, 16, 549755813920, 43980465111104, 0, 5717460468629760, 0, 0, 0, 0, 8192, 0, 0, 0, 5629499538538496, 73786976294838468608, 0, 8444249306562560, 0, 5629499538407424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 687194767360, 824633720832, 549755813888, 7263000371230554229571584, 0, 0, 43980465111104, 5717460468629760, 43980465111104, 5717460468629760, 0, 0, 8444249306562560, 5629499538407424, 8444249306562560, 5629499538407424, 0, 0, 0, 0, 7263000371230554229571584, 0, 7263000371230554229571584, 0, 2305843009213693952, 78398662313265594368, 7319677271819986936004608, 0, 110680464442257309696, 73786976294838206464, 0, 0, 0, 0, 7265360833894949161271296, 0, 7262999650653514338664448, 7319677271819986936004608, 7319677271819986936004608, 0, 0, 0, 0, 0, 7262999650653514338664448, 7262999650653514338664448]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 83) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 83).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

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
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 83 25 := ⟨[8, 16, 17, 19, 20, 24], [3, 4, 5, 6, 8, 23, 27, 28, 29, 30, 32, 33, 37, 38, 40, 42, 43, 44, 45, 46, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 68, 69, 71, 72, 73, 74, 75, 81, 82], #[0, 0, 0, 8, 16, 536870944, 43980465111104, 0, 87960930222336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 0, 134217728, 268435456, 536870912, 135107994189824000, 0, 90071996842377216, 8589934592, 0, 0, 0, 1441156416244023296, 4722366483144523120640, 0, 720577039890907136, 0, 1441156278805069824, 43980465111104, 87960930222336, 43980465111104, 87960930222336, 0, 0, 0, 0, 0, 0, 135107994189824000, 90071996842377216, 135107994189824000, 90071996842377216, 720577039890907136, 1441156278805069824, 720577039890907136, 1441156278805069824, 2305843009213693952, 4611686018427387904, 7319677271819986936004608, 0, 0, 0, 0, 885443715538058477568, 590295810358705651712, 0, 2361183241434822606848, 4722366482869645213696, 7262999650653514338664448, 7319677271819986936004608, 7319677271819986936004608, 0, 0, 0, 0, 0, 7262999650653514338664448, 7262999650653514338664448]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 83) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 83).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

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
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow005To029 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 5).take 24

theorem originalWitnessesChecked005To029 :
    (originalWitnessWindow005To029).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked005To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow029To053 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 29).take 24

theorem originalWitnessesChecked029To053 :
    (originalWitnessWindow029To053).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked029To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow053To077 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 53).take 24

theorem originalWitnessesChecked053To077 :
    (originalWitnessWindow053To077).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked053To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow077To101 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 77).take 24

theorem originalWitnessesChecked077To101 :
    (originalWitnessWindow077To101).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked077To101

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow101To125 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 101).take 24

theorem originalWitnessesChecked101To125 :
    (originalWitnessWindow101To125).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked101To125

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow125To149 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 125).take 24

theorem originalWitnessesChecked125To149 :
    (originalWitnessWindow125To149).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked125To149

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow149To173 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 149).take 24

theorem originalWitnessesChecked149To173 :
    (originalWitnessWindow149To173).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked149To173

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow173To197 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 173).take 24

theorem originalWitnessesChecked173To197 :
    (originalWitnessWindow173To197).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked173To197

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow197To221 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 197).take 24

theorem originalWitnessesChecked197To221 :
    (originalWitnessWindow197To221).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked197To221

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow221To245 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 221).take 24

theorem originalWitnessesChecked221To245 :
    (originalWitnessWindow221To245).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked221To245

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow245To264 :
    List (BaseCocycleCoordinateWitness 12 83 25) :=
  (certificate.witnesses.toList.drop 245).take 19

theorem originalWitnessesChecked245To264 :
    (originalWitnessWindow245To264).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked245To264

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042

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
      originalWitnessWindow005To029 ++
      originalWitnessWindow029To053 ++
      originalWitnessWindow053To077 ++
      originalWitnessWindow077To101 ++
      originalWitnessWindow101To125 ++
      originalWitnessWindow125To149 ++
      originalWitnessWindow149To173 ++
      originalWitnessWindow173To197 ++
      originalWitnessWindow197To221 ++
      originalWitnessWindow221To245 ++
      originalWitnessWindow245To264 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To004,
      originalWitnessesChecked004To005,
      originalWitnessesChecked005To029,
      originalWitnessesChecked029To053,
      originalWitnessesChecked053To077,
      originalWitnessesChecked077To101,
      originalWitnessesChecked101To125,
      originalWitnessesChecked125To149,
      originalWitnessesChecked149To173,
      originalWitnessesChecked173To197,
      originalWitnessesChecked197To221,
      originalWitnessesChecked221To245,
      originalWitnessesChecked245To264, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 25
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial042
