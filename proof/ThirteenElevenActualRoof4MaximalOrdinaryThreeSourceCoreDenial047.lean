module

public import R865MarkedCore047Part002
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial047MaskPermissionsClauses
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 109 28 := ⟨[12, 13, 15, 20], [3, 4, 5, 6, 7, 8, 10, 11, 16, 20, 21, 22, 23, 25, 28, 42, 46, 47, 48, 50, 51, 53, 55, 57, 58, 60, 61, 63, 64, 66, 79, 81, 83, 84, 86, 88, 90, 91], #[0, 0, 0, 8, 16, 32, 2495222891684594616601935936, 1125899906842752, 256, 0, 9007199254742016, 74939897799713490944, 0, 0, 0, 0, 65536, 0, 0, 0, 2785365088392105618532466688, 83010348331963514880, 3713820117856140824709955584, 2475880078570760549806637056, 0, 92233720368849747968, 0, 0, 73786976295106641920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4398046511104, 0, 0, 0, 9077567998918656, 1266637395197952, 1407374883553280, 0, 1125899906842624, 11258999068426240, 0, 9007199254740992, 0, 105384231280773761296, 0, 84307385024646219792, 93674872249608308992, 0, 74939897799713490944, 103762935414920380416, 0, 83010348331963514880, 92233720368849747968, 0, 73786976295106641920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4132712914352609833746759784, 0, 2807125753145168943677177928, 0, 3742834337526891924902903904, 2495222891684594616601935936, 0, 4100676380132822160617046016, 0, 2785365088392105618532466688, 0, 3713820117856140824709955584, 2475880078570760549806637056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 109) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 109).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness001
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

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
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 1).take 1

theorem originalWitnessesChecked001To002 :
    (originalWitnessWindow001To002).all originalWitnessChecker = true :=
  OriginalBitwiseWitness001.archivedCoordinatePassed

#print axioms originalWitnessesChecked001To002

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 109 28 := ⟨[13, 15, 17, 20, 22, 27], [3, 4, 5, 6, 8, 10, 11, 16, 20, 21, 22, 23, 25, 28, 29, 33, 34, 35, 36, 38, 41, 42, 46, 51, 53, 55, 57, 58, 60, 61, 63, 64, 66, 67, 69, 70, 72, 79, 81, 82, 83, 84, 86, 88, 90, 91, 93, 95, 96, 97, 98, 100, 102, 106, 108], #[0, 0, 0, 8, 252201579132747796, 32036534219787673129713768, 21760664753063325144711240, 0, 256, 0, 9008298900587520, 2017612633061984768, 0, 0, 0, 0, 65536, 0, 0, 0, 2785365088392105618532466688, 145268109580800884736, 4100676380132822160616980480, 2785365088392105618532466688, 0, 129127208516335960064, 0, 0, 129127208516302405632, 536870912, 0, 0, 0, 356526731314189519248257187840, 1033017668149209726976, 524886576657001236668897820672, 356526731314189519248257187840, 0, 8264141348045536100352, 0, 0, 8264141347770658193408, 11335149544342792, 0, 0, 0, 9078676235748360, 0, 0, 0, 0, 11260373625734400, 0, 9008298900587520, 0, 252201579132747796, 0, 252201579132747796, 2017612633061984768, 0, 2017612633061984768, 145268109580800884736, 0, 145268109580800884736, 129127208516302405632, 0, 129127208516302405632, 1033017668149209726976, 0, 1033017668149209726976, 8264141347770658193408, 0, 8264141347770658193408, 0, 0, 0, 0, 0, 0, 10275869466724347985002528, 0, 21760664753063325144711232, 577513928337356648545157143068800, 32036534219787673129713760, 21760664753063325144711232, 0, 4100676380132822160615931904, 0, 2785365088392105618531418112, 0, 4100676380132822160615931904, 2785365088392105618531418112, 0, 168359845342811717420640632832, 0, 356526731314189519239667253248, 568640329405503716993400756502528, 524886576657001236660307886080, 356526731314189519239667253248, 0, 577513928337356648545157143068800, 0, 577513928337356648545157143068800, 0, 0, 0, 568640329405503716993400756502528, 0, 568640329405503716993400756502528]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 109) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 109).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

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
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow003To027 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 3).take 24

theorem originalWitnessesChecked003To027 :
    (originalWitnessWindow003To027).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked003To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow027To051 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 27).take 24

theorem originalWitnessesChecked027To051 :
    (originalWitnessWindow027To051).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked027To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow051To075 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 51).take 24

theorem originalWitnessesChecked051To075 :
    (originalWitnessWindow051To075).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked051To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow075To099 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 75).take 24

theorem originalWitnessesChecked075To099 :
    (originalWitnessWindow075To099).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked075To099

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow099To123 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 99).take 24

theorem originalWitnessesChecked099To123 :
    (originalWitnessWindow099To123).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked099To123

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow123To147 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 123).take 24

theorem originalWitnessesChecked123To147 :
    (originalWitnessWindow123To147).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked123To147

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow147To171 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 147).take 24

theorem originalWitnessesChecked147To171 :
    (originalWitnessWindow147To171).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked147To171

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow171To195 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 171).take 24

theorem originalWitnessesChecked171To195 :
    (originalWitnessWindow171To195).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked171To195

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow195To219 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 195).take 24

theorem originalWitnessesChecked195To219 :
    (originalWitnessWindow195To219).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked195To219

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow219To243 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 219).take 24

theorem originalWitnessesChecked219To243 :
    (originalWitnessWindow219To243).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked219To243

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow243To267 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 243).take 24

theorem originalWitnessesChecked243To267 :
    (originalWitnessWindow243To267).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked243To267

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow267To291 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 267).take 24

theorem originalWitnessesChecked267To291 :
    (originalWitnessWindow267To291).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked267To291

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow291To315 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 291).take 24

theorem originalWitnessesChecked291To315 :
    (originalWitnessWindow291To315).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked291To315

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow315To317 :
    List (BaseCocycleCoordinateWitness 13 109 28) :=
  (certificate.witnesses.toList.drop 315).take 2

theorem originalWitnessesChecked315To317 :
    (originalWitnessWindow315To317).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked315To317

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem all_original_windows :
    certificate.witnesses.toList =
      originalWitnessWindow000To001 ++
      originalWitnessWindow001To002 ++
      originalWitnessWindow002To003 ++
      originalWitnessWindow003To027 ++
      originalWitnessWindow027To051 ++
      originalWitnessWindow051To075 ++
      originalWitnessWindow075To099 ++
      originalWitnessWindow099To123 ++
      originalWitnessWindow123To147 ++
      originalWitnessWindow147To171 ++
      originalWitnessWindow171To195 ++
      originalWitnessWindow195To219 ++
      originalWitnessWindow219To243 ++
      originalWitnessWindow243To267 ++
      originalWitnessWindow267To291 ++
      originalWitnessWindow291To315 ++
      originalWitnessWindow315To317 := by
  rfl

private theorem original_witness_bank_checked :
    certificate.witnesses.toList.all originalWitnessChecker = true := by
  rw [all_original_windows]
  simp only [List.all_append, originalWitnessesChecked000To001,
      originalWitnessesChecked001To002,
      originalWitnessesChecked002To003,
      originalWitnessesChecked003To027,
      originalWitnessesChecked027To051,
      originalWitnessesChecked051To075,
      originalWitnessesChecked075To099,
      originalWitnessesChecked099To123,
      originalWitnessesChecked123To147,
      originalWitnessesChecked147To171,
      originalWitnessesChecked171To195,
      originalWitnessesChecked195To219,
      originalWitnessesChecked219To243,
      originalWitnessesChecked243To267,
      originalWitnessesChecked267To291,
      originalWitnessesChecked291To315,
      originalWitnessesChecked315To317, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 28
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial047
