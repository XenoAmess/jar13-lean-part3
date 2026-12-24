module

public import R865MarkedCore126Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial126MaskPermissionsTreeWindow009
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 123 31 := ⟨[10, 11, 12, 21, 23, 24], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 31, 33, 34, 35, 37, 38, 39, 42, 45, 47, 49, 50, 52, 53, 57, 58, 59, 60, 63, 66, 68, 71, 83, 86, 88, 91, 93, 94, 95, 96, 97, 98, 102, 103, 104, 105, 106, 107], #[0, 2, 4, 9903520305059806634920934430, 20445292802260683906805542141559806, 89131682828547379792736944160, 3032394082141521652902878975950323776, 6064788164283043305805757951900647552, 0, 20445292802260683898220555351884768, 1024, 576460752303425536, 1152921504606851072, 9603413629148907408032037888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9680860513254811691384832, 0, 3032393903897517716834629018156269568, 6064787807795035433669258036312539136, 9903520305059806634920902656, 0, 1516196951939077997904059695238217728, 3032393903878155995808119390476435456, 6064787807756311991616238780952870912, 0, 0, 9603413629148907408032006144, 0, 0, 9603413629148907408032006144, 0, 140737488355328, 0, 577023702256844800, 1154047404513689600, 0, 20444668880480884075146992982949888, 20444668880480884066562006193274880, 0, 0, 0, 20444668880480884066562006193274880, 288230376151711744, 576460752303423488, 1152921504606846976, 0, 0, 9903520305059806634920934430, 0, 0, 9903520305059806634920934430, 0, 9603413629148907408032037888, 0, 0, 9603413629148907408032037888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9903520305059806634920902656, 0, 0, 9903520305059806634920902656, 0, 9603413629148907408032006144, 0, 0, 9603413629148907408032006144, 0, 1516197041080441686964694299666546720, 3032394082160883373929388603630157888, 6064788164321766747858777207260315776, 1516197041070760826451439487975161888, 3032394082141521652902878975950323776, 6064788164283043305805757951900647552, 0, 0, 0, 1516196951948758858417314506929602560, 3032393903897517716834629018156269568, 6064787807795035433669258036312539136, 1516196951939077997904059695238217728, 3032393903878155995808119390476435456, 6064787807756311991616238780952870912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 123) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 123).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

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
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 123 31 := ⟨[14, 19, 20, 25, 26, 30], [1, 2, 4, 5, 6, 7, 10, 11, 12, 14, 31, 33, 34, 42, 43, 44, 47, 49, 50, 52, 53, 54, 55, 58, 62, 63, 64, 65, 68, 69, 70, 83, 84, 85, 88, 89, 90, 93, 94, 95, 96, 97, 98, 102, 104, 108, 109, 110, 111, 112, 113, 114, 116, 120, 122], #[0, 2, 4, 0, 8943726647492770846, 2920756114608669097576133665226784, 5841512229217338195433742307164224, 11683024458434676390867484614328448, 0, 0, 1024, 619575072848316606969808896, 1239150145696633213939617792, 0, 8935141660703095808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9680860513254811691384832, 0, 638936793874826234649640960, 38723442053019255359668224, 0, 0, 0, 0, 0, 0, 0, 309787536424158303484903424, 619575072848316606969806848, 1239150145696633213939613696, 0, 0, 140737488355328, 0, 5841333965851681100674156833275904, 11682667931703362201348313666551808, 0, 8943726647492739072, 2920666982925840550196340928282624, 5841333965851681100674156833275904, 11682667931703362201348313666551808, 0, 0, 8935141660703064064, 0, 0, 0, 8935141660703064064, 9680860513254811691384832, 638936793874826234649640960, 38723442053019255359668224, 0, 0, 309787536424158303484903424, 619575072848316606969806848, 1239150145696633213939613696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9680860513254811691384832, 638936793874826234649640960, 38723442053019255359668224, 0, 0, 309787536424158303484903424, 619575072848316606969806848, 1239150145696633213939613696, 0, 0, 89131682828547379792736944160, 5841512229217338194870792353742912, 356526731314189519170947776640, 2920756114608669097435396176871456, 5841512229217338194870792353742912, 11683024458434676389741584707485824, 0, 0, 0, 7580984759695389989520298476191088640, 0, 6064787807756311991616238780952870912, 0, 0, 0, 2920666982925840550055603439927296, 5841333965851681100111206879854592, 11682667931703362200222413759709184, 2920666982925840550055603439927296, 5841333965851681100111206879854592, 11682667931703362200222413759709184, 7580984759695389989520298476191088640, 0, 6064787807756311991616238780952870912, 0, 0, 0, 7580984759695389989520298476191088640, 0, 6064787807756311991616238780952870912]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 123) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 123).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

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
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 123 31 := ⟨[12, 19, 25, 30], [1, 2, 5, 6, 10, 11, 12, 31, 33, 34, 42, 43, 47, 49, 50, 53, 54, 58, 60, 63, 64, 65, 68, 69, 83, 84, 85, 88, 89, 93, 94, 95, 96, 97, 102, 104, 108, 109, 111, 112, 114, 116, 120, 122], #[0, 2, 4, 0, 0, 8762268343826007293009875972391010, 5841512229217338195433742307164226, 0, 0, 0, 1024, 619575072848316606969808896, 1152921504606851072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9680860513254811691384832, 0, 638936793874826234649640960, 6064787807795035433669258036312539136, 0, 0, 0, 0, 0, 0, 0, 929362609272474910454710272, 619575072848316606969806848, 0, 0, 0, 140737488355328, 0, 5841333965851681100674156833275904, 1154047404513689600, 0, 0, 8762000948777521650870497761558528, 5841333965851681100674156833275904, 0, 0, 0, 1441151880758558720, 0, 1152921504606846976, 0, 0, 9680860513254811691384832, 638936793874826234649640960, 6064787807795035433669258036312539136, 0, 0, 929362609272474910454710272, 619575072848316606969806848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9680860513254811691384832, 638936793874826234649640960, 6064787807795035433669258036312539136, 0, 0, 929362609272474910454710272, 619575072848316606969806848, 0, 0, 0, 89131682828547379792736944160, 5841512229217338194870792353742912, 6064788164283043305805757951900647552, 8762268343826007292306188530614368, 5841512229217338194870792353742912, 0, 0, 0, 0, 7580984759695389989520298476191088640, 0, 6064787807756311991616238780952870912, 0, 0, 0, 8762000948777521650166810319781888, 5841333965851681100111206879854592, 0, 8762000948777521650166810319781888, 5841333965851681100111206879854592, 0, 7580984759695389989520298476191088640, 0, 6064787807756311991616238780952870912, 0, 0, 0, 7580984759695389989520298476191088640, 0, 6064787807756311991616238780952870912]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 123) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 123).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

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
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow005To029 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 5).take 24

theorem originalWitnessesChecked005To029 :
    (originalWitnessWindow005To029).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked005To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow029To053 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 29).take 24

theorem originalWitnessesChecked029To053 :
    (originalWitnessWindow029To053).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked029To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow053To077 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 53).take 24

theorem originalWitnessesChecked053To077 :
    (originalWitnessWindow053To077).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked053To077

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow077To101 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 77).take 24

theorem originalWitnessesChecked077To101 :
    (originalWitnessWindow077To101).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked077To101

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow101To125 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 101).take 24

theorem originalWitnessesChecked101To125 :
    (originalWitnessWindow101To125).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked101To125

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow125To149 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 125).take 24

theorem originalWitnessesChecked125To149 :
    (originalWitnessWindow125To149).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked125To149

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow149To173 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 149).take 24

theorem originalWitnessesChecked149To173 :
    (originalWitnessWindow149To173).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked149To173

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow173To197 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 173).take 24

theorem originalWitnessesChecked173To197 :
    (originalWitnessWindow173To197).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked173To197

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow197To221 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 197).take 24

theorem originalWitnessesChecked197To221 :
    (originalWitnessWindow197To221).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked197To221

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow221To245 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 221).take 24

theorem originalWitnessesChecked221To245 :
    (originalWitnessWindow221To245).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked221To245

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow245To269 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 245).take 24

theorem originalWitnessesChecked245To269 :
    (originalWitnessWindow245To269).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked245To269

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow269To293 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 269).take 24

theorem originalWitnessesChecked269To293 :
    (originalWitnessWindow269To293).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked269To293

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow293To317 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 293).take 24

theorem originalWitnessesChecked293To317 :
    (originalWitnessWindow293To317).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked293To317

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow317To341 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 317).take 24

theorem originalWitnessesChecked317To341 :
    (originalWitnessWindow317To341).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked317To341

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow341To365 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 341).take 24

theorem originalWitnessesChecked341To365 :
    (originalWitnessWindow341To365).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked341To365

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow365To386 :
    List (BaseCocycleCoordinateWitness 13 123 31) :=
  (certificate.witnesses.toList.drop 365).take 21

theorem originalWitnessesChecked365To386 :
    (originalWitnessWindow365To386).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked365To386

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126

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
      originalWitnessWindow245To269 ++
      originalWitnessWindow269To293 ++
      originalWitnessWindow293To317 ++
      originalWitnessWindow317To341 ++
      originalWitnessWindow341To365 ++
      originalWitnessWindow365To386 := by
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
      originalWitnessesChecked245To269,
      originalWitnessesChecked269To293,
      originalWitnessesChecked293To317,
      originalWitnessesChecked317To341,
      originalWitnessesChecked341To365,
      originalWitnessesChecked365To386, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 31
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial126
