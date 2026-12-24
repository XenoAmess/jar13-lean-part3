module

public import R865MarkedCore161Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[16, 17, 24, 29], [2, 3, 4, 5, 6, 7, 9, 10, 39, 42, 43, 44, 45, 47, 50, 55, 58, 59, 60, 62, 63, 65, 71, 73, 74, 76, 83, 85, 86, 88, 95, 97, 99, 100, 109, 111, 113, 114], #[0, 0, 4, 8, 16, 20770455084739538743558666392174624, 4611686018427387968, 128, 0, 36893488147419103744, 309560567686196882955043840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 23365335863406724328426815900090368, 348170636050147898315243520, 31153781151208965771235754533453824, 20769187434139310514157169688969216, 0, 386856262277947973301174272, 0, 0, 309485009822470968631623680, 0, 0, 0, 0, 36028797018963968, 0, 0, 37181718523570814976, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 46116860184273879040, 0, 36893488147419103232, 0, 0, 0, 0, 0, 435319548308407053155566728, 0, 348255638646839551929091080, 386950709607605366205449344, 0, 309560567686196882955043840, 0, 0, 0, 0, 0, 0, 435213295062542486138257408, 0, 348170636050147898315243520, 386856262277947973301174272, 0, 309485009822470968631623680, 0, 0, 0, 0, 0, 0, 34401066234099861044018491456225332, 0, 23366761970331981086503499691196452, 0, 31155682627109308115337999588261936, 20770455084739538743558666392174624, 0, 0, 0, 0, 0, 0, 0, 0, 34398966687793233039072262541541376, 0, 23365335863406724328426815900090368, 0, 31153781151208965771235754533453824, 20769187434139310514157169688969216, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011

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
    ((certificate.witnesses.toList.drop 11).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 11).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness011

def originalWitnessWindow011To012 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[13, 18, 26, 33], [1, 3, 7, 10, 11, 12, 14, 39, 41, 43, 51, 54, 55, 57, 59, 63, 66, 67, 68, 71, 72, 73, 74, 76, 83, 84, 89, 91, 92, 94, 95, 96, 109, 110, 116, 117, 122, 123], #[0, 2, 0, 8, 0, 0, 0, 27853757220789758633262974088, 0, 0, 22283005784096973648939713544, 2048, 295147905179352829952, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 10635122040668046008162379381482717184, 0, 18023194602504192, 0, 0, 0, 0, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 295292020367428681728, 0, 22282920781500281995325865984, 0, 0, 0, 27853650967543894066245664768, 0, 0, 22282920781500281995325865984, 442721857769029238784, 295147905179352825856, 0, 0, 21250649172913403461760, 10799977465926569286666566267719123200, 22283005783520512896636290048, 27853757220177269083940586624, 0, 22283005783520512896636290048, 0, 0, 0, 0, 0, 0, 15950735949680118451882866837565734912, 10633823966453412301255244558377156608, 0, 0, 0, 0, 27853650966931404516923277312, 0, 22282920780923821243022442496, 27853650966931404516923277312, 0, 22282920780923821243022442496, 16201913429054048261757057476797137282, 10801275619369365507838038684368634114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15952683061002069012243568522468261888, 10635122040668046008162379381482717184, 0, 0, 0, 0, 0, 16199966198889853929999849401578684800, 10799977465926569286666566267719123200, 0, 0, 0, 0, 15950735949680118451882866837565734912, 10633823966453412301255244558377156608, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012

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
    ((certificate.witnesses.toList.drop 12).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 12).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness012

def originalWitnessWindow012To013 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[11, 20, 25, 34], [1, 3, 7, 8, 11, 12, 14, 39, 41, 43, 51, 52, 55, 57, 59, 63, 64, 67, 70, 71, 72, 73, 74, 75, 83, 85, 89, 90, 92, 93, 95, 98, 109, 112, 116, 118, 122, 124], #[0, 2, 0, 8, 0, 0, 0, 16712254310150412547007709570, 11141502873457627562684449026, 0, 0, 2048, 4503599627374592, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 0, 21272840229765359430139591359129976832, 0, 0, 0, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 11141460372159281735877525504, 0, 1181168081469714726912, 0, 0, 0, 16712190558202893806797324288, 11141460372159281735877525504, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 21250649172913403461760, 11141502873313512374608593152, 21599954931853138573333695485391668224, 16712254309970268561912889728, 11141502873313512374608593152, 0, 0, 0, 0, 0, 0, 0, 26584559916133530753138674345896312832, 0, 21267647932906824602511052066707734528, 0, 0, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 27005785355309006211938603944418215048, 0, 0, 21605147545624323458019585151989711880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26590401250099382434220780500115521536, 0, 0, 21272840229765359430139591359129976832, 0, 0, 0, 26999943664816423216666978619251229824, 0, 21599954931853138573333695485391668224, 0, 0, 0, 26584559916133530753138674345896312832, 0, 21267647932906824602511052066707734528]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness013
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013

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
    ((certificate.witnesses.toList.drop 13).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 13).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness013

def originalWitnessWindow013To014 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[12, 17, 20, 24], [2, 3, 7, 9, 10, 11, 13, 14, 39, 42, 43, 47, 50, 51, 53, 55, 58, 59, 63, 65, 67, 70, 71, 73, 74, 76, 83, 85, 86, 88], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 36893488147419103744, 309560567686196882955043840, 2048, 0, 9007199254749184, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 9011597301252096, 348170636050147898315243520, 0, 0, 0, 386856262277947973301174272, 0, 0, 309485009822470968631623680, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 0, 37181718523570814976, 1181168081469714726912, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 435319548308407053155566728, 0, 348255638646839551929091080, 386950709607605366205449344, 0, 309560567686196882955043840, 0, 0, 0, 0, 0, 0, 435213295062542486138257408, 0, 348170636050147898315243520, 386856262277947973301174272, 0, 309485009822470968631623680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness014
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014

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
    ((certificate.witnesses.toList.drop 14).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 14).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness014

def originalWitnessWindow014To015 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 14).take 1

theorem originalWitnessesChecked014To015 :
    (originalWitnessWindow014To015).all originalWitnessChecker = true :=
  OriginalBitwiseWitness014.archivedCoordinatePassed

#print axioms originalWitnessesChecked014To015

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 16, 17, 26, 29, 34], [2, 3, 4, 5, 6, 7, 9, 10, 39, 42, 43, 44, 45, 47, 49, 55, 58, 59, 60, 62, 63, 65, 66, 71, 73, 74, 76, 83, 85, 89, 91, 92, 94, 95, 97, 98, 99, 100, 109, 111, 112, 113, 114, 116, 118, 122, 124], #[0, 0, 4, 8, 16, 20770455084739538743558666392174624, 4611686018427387968, 128, 0, 512, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 4398046511104, 21314378604633638051185920097017397248, 31153781151208965771235754533453824, 20769187434139310514157169688969216, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 37181718523570814976, 576460752303423488, 5764607523034234880, 0, 4611686018427387904, 9223372036854775808, 0, 36893488147419103232, 19807040702353060693224194048, 0, 0, 0, 0, 106253245864567017309320, 0, 85002596691653613847560, 24758895316047611222579741824, 0, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 26631290587860344201813542376205975552, 0, 21314378604633638051185920097017397248, 0, 0, 0, 27853650967507865269226700800, 0, 22282920781500281995325865984, 24758800868717953829675466752, 0, 19807040702353060693224194048, 11034304263767879957514991765028880, 0, 23366761970331981086503499691196448, 21646688455793717532928025229669695552, 31155682627109308115337999588261936, 20770455084739538743558666392174624, 0, 0, 0, 0, 0, 0, 0, 0, 11033630824386508710645446641451008, 0, 23365335863406724328426815900090368, 21314378604633638051185920097017397248, 31153781151208965771235754533453824, 20769187434139310514157169688969216, 0, 27046677188756980925612135450125795392, 0, 21646688455793717532928025229669695552, 0, 0, 0, 26631290587860344201813542376205975552, 0, 21314378604633638051185920097017397248]⟩

theorem originalAddress : certificate.witnesses[15]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness015
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015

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
    ((certificate.witnesses.toList.drop 15).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 15).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness015

def originalWitnessWindow015To016 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 15).take 1

theorem originalWitnessesChecked015To016 :
    (originalWitnessWindow015To016).all originalWitnessChecker = true :=
  OriginalBitwiseWitness015.archivedCoordinatePassed

#print axioms originalWitnessesChecked015To016

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 13, 19, 26], [2, 3, 7, 9, 10, 11, 13, 14, 39, 42, 43, 47, 49, 51, 54, 55, 58, 59, 63, 66, 67, 69, 71, 73, 74, 76, 89, 91, 92, 94], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 562949953421824, 19807116260216786607547614208, 2048, 0, 590295810358705659904, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 567347999932416, 18023194602504192, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 20266198323167232, 0, 0, 18014398509481984, 36028797018963968, 0, 0, 590584040734857363456, 22282920781500281995325865984, 0, 0, 0, 24758800868717953829675466752, 0, 0, 19807040702353060693224194048, 737869762948382064640, 0, 590295810358705651712, 0, 27853757220789758633262974088, 0, 22283005784096973648939713544, 24758895316047611222579741824, 0, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27853650967543894066245664768, 0, 22282920781500281995325865984, 24758800868717953829675466752, 0, 19807040702353060693224194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[16]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness016
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016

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
    ((certificate.witnesses.toList.drop 16).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 16).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness016

def originalWitnessWindow016To017 :
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 12, 17, 20, 26, 34], [2, 3, 7, 9, 10, 11, 13, 14, 39, 42, 43, 47, 49, 51, 53, 55, 58, 59, 63, 65, 66, 67, 70, 71, 73, 74, 76, 83, 85, 89, 91, 92, 94, 95, 98, 109, 112, 116, 118, 122, 124], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 512, 19807116260216786607547614208, 2048, 0, 9007199254749184, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 4398046511104, 21314378604633638051185920097017397248, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 0, 0, 37181718523570814976, 576460752303423488, 0, 0, 0, 9223372036854775808, 0, 36893488147419103232, 19807040702353060693224194048, 1328165573307087716352, 0, 0, 1180591620717411303424, 106253245864567017309320, 0, 85002596691653613847560, 24758895316047611222579741824, 0, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 26631290587860344201813542376205975552, 0, 21314378604633638051185920097017397248, 0, 0, 0, 27853650967507865269226700800, 0, 22282920781500281995325865984, 24758800868717953829675466752, 0, 19807040702353060693224194048, 27057711493020855058817766808721837272, 0, 0, 21646688455793802535524716883283559496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26642324218684730710526439622661111808, 0, 0, 21314378604633638051185920097017397248, 0, 0, 0, 27046677188757087178858000017143121096, 0, 21646688455793802535524716883283559496, 0, 0, 0, 26631290587860344201813542376205975552, 0, 21314378604633638051185920097017397248]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 15, 26, 30], [2, 3, 4, 5, 6, 7, 9, 10, 39, 42, 43, 44, 46, 47, 49, 55, 58, 59, 60, 61, 63, 66, 71, 73, 74, 76, 89, 91, 92, 94, 95, 98, 99, 101, 109, 112, 113, 115], #[0, 0, 4, 8, 16, 2305843009213693984, 41540910169479077487117332784349248, 128, 0, 562949953421824, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 0, 567347999932416, 46730671726813448656853631800180736, 51922968585348276285392924222423040, 0, 41538374868278621028314339377938432, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 2594073385365405696, 22282920781500281995325865984, 3458764513820540928, 2305843009213693952, 0, 24758800868717953829675466752, 0, 0, 19807040702353060693224194048, 0, 0, 0, 0, 27853757220789758633262974088, 0, 22283005784096973648939713544, 24758895316047611222579741824, 0, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27853650967543894066245664768, 0, 22282920781500281995325865984, 24758800868717953829675466752, 0, 19807040702353060693224194048, 57767828204431842130521991147421784, 0, 0, 46733523940663962173006999382392904, 51926137711848846858896665980436560, 0, 41540910169479077487117332784349248, 0, 0, 0, 0, 0, 0, 0, 57764302551199957367499078441631744, 0, 0, 46730671726813448656853631800180736, 51922968585348276285392924222423040, 0, 41538374868278621028314339377938432, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[8, 16, 19, 27], [2, 3, 4, 5, 6, 11, 13, 14, 23, 26, 27, 28, 29, 35, 38, 55, 58, 59, 60, 62, 67, 69, 95, 97, 99, 100, 102, 104, 106, 107], #[0, 0, 4, 8, 16, 163526927429441592793075250364448, 4611686018427387968, 0, 0, 0, 0, 2048, 0, 590295810358705659904, 274877923328, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 182541686432865033815525865553920, 275012124672, 243388915243820045087367820738560, 162259276829213363391578547159040, 0, 0, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 590584040734857363456, 5188146770730811392, 5764607523034234880, 0, 4611686018427387904, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 270841473555012638063530875027508, 0, 183967793358121791892209656660004, 0, 245290391144162389189612875546672, 163526927429441592793075250364448, 0, 268741927248384633117301960343552, 0, 182541686432865033815525865553920, 0, 243388915243820045087367820738560, 162259276829213363391578547159040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[11, 20, 25, 30, 32, 33], [1, 3, 4, 6, 7, 8, 11, 12, 14, 23, 27, 39, 41, 43, 44, 46, 51, 52, 55, 57, 59, 63, 64, 67, 70, 71, 72, 73, 74, 75, 77, 79, 83, 84, 89, 90, 92, 93, 95, 96, 98, 99, 101, 102, 105, 109, 110, 112, 113, 115, 116, 117, 118, 119, 121, 122, 123], #[0, 2, 0, 8, 27057711493020855058817766808721837272, 0, 21646688455793802535524716883283559496, 16712254310150412547007709570, 11141502873457627562684449026, 0, 0, 2048, 4503599627374592, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 30328901008053355285735801851257816200, 0, 0, 0, 24263644124301723454856595010979103752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 2199023255552, 0, 21314378604633638051185920097017397248, 26642324218684730710526439622661111808, 0, 21314378604633638051185920097017397248, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 11141460372159281735877525504, 0, 1181168081469714726912, 0, 0, 0, 16712190558202893806797324288, 11141460372159281735877525504, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 21250649172913403461760, 42501298345826806923520, 24258410945711331266253396697440846848, 16712254309970268561912889728, 11141502873313512374608593152, 0, 30323013682139164073593233095310443648, 0, 24258410945711331266253396697440846848, 0, 0, 0, 15950735949680118451882866837565734912, 10633823966453412301255244558377156608, 0, 0, 0, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 5400637809684682753919018792428503168, 10801275619369365507838038684368634112, 0, 21605147545624323458019585151989711872, 27057711493020855058817766808721818752, 0, 21646688455793802535524716883283543040, 30328901008053355285123312301792822400, 0, 0, 24263644124301723454280134258541462528, 0, 0, 0, 5317561020334023004081189140985544704, 10635122040668046008162379381482717184, 0, 21314378604633638051185920097017397248, 26642324218684730710526439622661111808, 0, 21314378604633638051185920097017397248, 5399988732963284643333283133859561600, 10799977465926569286666566267719123200, 24258410945711331266253396697440846848, 30323013682139164073593233095310443648, 0, 24258410945711331266253396697440846848, 15950735949680118451882866837565734912, 10633823966453412301255244558377156608, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[11, 15, 19, 20, 25, 28, 29, 32], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 23, 27, 28, 30, 39, 41, 42, 44, 45, 51, 52, 55, 57, 58, 59, 60, 61, 63, 64, 67, 69, 70, 71, 72, 73, 74, 75, 77, 79, 89, 90, 92, 93, 95, 97, 98, 99, 100, 101, 102, 105, 106, 108, 109, 111, 113, 114, 116, 118, 119, 121], #[0, 2, 4, 8, 16, 32, 41865428723137504213900489878667328, 16712254310150412547007709570, 11141502873457627562684449026, 0, 0, 2048, 4503599627374592, 590295810358705659904, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 5887325914191211530079206624985096, 0, 0, 0, 5233178590392188026737561234833416, 52331785903921880267375612348334144, 0, 41865428723137504213900489878667328, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 23365335863406724328426815900090368, 0, 31153781151208965771235754533453824, 20769187434139310514157169688969216, 0, 0, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 11141460372159281735877525504, 288230376151711744, 1181168081469714726912, 3458764513820540928, 2305843009213693952, 0, 16712190558202893806797324288, 11141460372159281735877525504, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 21250649172913403461760, 11141502873313512374608593152, 24258410923423574782051116920539710464, 16712254309970268561912889728, 11141502873313512374608593152, 0, 30323013654279447226914582499782820864, 0, 24258410923423574782051116920539710464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 649076721398110585735658568941568, 0, 23366761970331981086503499691196416, 5233178590392188026737561100615680, 10385227542369769371779333196087296, 20770455084739538743558666392174592, 41865428723137504213900488804925440, 5887325914191211530079206482378752, 0, 0, 5233178590392188026737561100615680, 52331785903921880267375611006156800, 0, 41865428723137504213900488804925440, 34398966687793233039072262541541376, 0, 23365335863406724328426815900090368, 0, 31153781151208965771235754533453824, 20769187434139310514157169688969216, 0, 30323013654278606645680631702934781952, 0, 24258410923422885316544617952338509824, 30323013654278606645680631702934781952, 0, 24258410923422885316544617952338509824, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[15, 17, 20, 22, 27, 28], [2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 23, 26, 27, 28, 29, 30, 31, 34, 55, 58, 59, 60, 61, 63, 65, 67, 70, 71, 73, 74, 76, 77, 79, 80, 82, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108], #[0, 0, 4, 8, 16, 32, 327053854858883185586150500728896, 128, 0, 36893488147419103744, 4911261142184448202114048, 27853758554719939463384943832, 0, 0, 22283006969300280384778421320, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 182541686432865033815525865553920, 134217728, 81129638414606681695789273579520, 162259276829213363391578547159040, 324518553658426726783157094318080, 6044629098073165200883712, 0, 0, 4835703278458533878693888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 288230376151711744, 22282921966703588731164557312, 3458764513820540928, 2305843009213693952, 0, 46116860184273879040, 0, 36893488147419103232, 0, 27853652301474074896367616000, 0, 0, 22282921966703588731164557312, 6906460981196875594990728, 0, 5525168784957502214112264, 6139076427730558105158784, 0, 4911261142184448202114048, 6800207735332308577681408, 0, 5440166188265848600264704, 6044629098073165200883712, 0, 4835703278458533878693888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86873680196890846171321218367504, 0, 183967793358121791892209656660000, 367935586716243583784419313320000, 81763463714720796396537625182224, 163526927429441592793075250364448, 327053854858883185586150500728896, 86200240815519599301776094789632, 0, 182541686432865033815525865553920, 365083372865730067631051731107840, 81129638414606681695789273579520, 162259276829213363391578547159040, 324518553658426726783157094318080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[10, 22, 27, 33], [1, 2, 3, 4, 5, 7, 9, 10, 23, 26, 27, 28, 29, 31, 34, 39, 41, 42, 47, 49, 71, 72, 73, 74, 76, 77, 79, 80, 82, 83, 84, 95, 96, 97, 99, 100, 102, 104, 106, 107, 109, 110, 116, 117, 122, 123], #[0, 37858987111848489573185116962061025370, 4, 9669045373675622373524874, 270841473555012638063530875027508, 183967793358121791892209656660004, 0, 128, 0, 562949953421824, 8594706998822777911248256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 182541686432865033815525865553920, 9520290829465228549292032, 268741927248384633117301960343552, 182541686432865033815525865553920, 0, 8462480737302427845263360, 0, 0, 8462480737302427845263360, 0, 0, 0, 0, 549755813888, 0, 37277446258811177951479650823180386304, 567347999932416, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16528282690043758247946, 37847952807584721693227601970295996490, 9669045373675620217652490, 8594706998822775763764480, 0, 8594706998822775763764480, 9520290829465226393419776, 0, 9520290829465226393419776, 8462480737302425697779712, 0, 8462480737302425697779712, 37266412627986791442769005376538935296, 37266412627986791442769005376538935296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 37858987111780773199003996139647139920, 183967793358121791892209589551136, 0, 270841473555012638063530799530032, 183967793358121791892209589551136, 0, 268741927248384633117301884846080, 0, 182541686432865033815525798445056, 0, 268741927248384633117301884846080, 182541686432865033815525798445056, 0, 37277446258743478105581220044524748800, 37277446258743478105581220044524748800, 0, 0, 0, 0, 0, 37847952807517005319046481697637924928, 37847952807517005319046481697637924928, 0, 0, 0, 0, 37266412627919091596870575147639111680, 37266412627919091596870575147639111680, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[8, 12, 27, 34], [2, 3, 4, 5, 11, 13, 14, 23, 26, 27, 28, 29, 35, 38, 39, 42, 43, 51, 53, 71, 73, 83, 85, 95, 97, 98, 99, 100, 102, 104, 106, 107, 109, 112, 116, 118, 122, 124], #[0, 0, 4, 8, 270841473555012638063530875027508, 183967793358121791892209656660004, 0, 0, 0, 0, 0, 2048, 0, 9007199254749184, 274877923328, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 182541686432865033815525865553920, 275012124672, 268741927248384633117301960343552, 182541686432865033815525865553920, 0, 0, 0, 0, 0, 309237645312, 0, 0, 274877906944, 549755813888, 0, 0, 9011597301252096, 21314378604324153041345434729876291584, 0, 0, 0, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27057711492633904349189895244193202264, 0, 21646688455484241967820505601819017288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26642324218297874448228225451036770304, 0, 21314378604324153041345434729876291584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 0, 183967793358121791892209589551136, 21646688455445546896859862932844970048, 270841473555012638063530799530032, 183967793358121791892209589551136, 0, 268741927248384633117301884846080, 0, 182541686432865033815525798445056, 0, 268741927248384633117301884846080, 182541686432865033815525798445056, 0, 26642324218249517415443630938199687168, 0, 0, 21314378604285467415117757800192671744, 0, 0, 0, 27057711492585535510489093557243084880, 0, 21646688455445546896859862932844970048, 0, 0, 0, 26642324218249517415443630938199687168, 0, 21314378604285467415117757800192671744]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[5, 24, 29, 32], [2, 3, 4, 5, 7, 9, 10, 23, 26, 27, 31, 33, 39, 42, 43, 44, 45, 47, 50, 71, 73, 74, 76, 77, 79, 83, 85, 86, 88, 95, 97, 98, 99, 100, 102, 105, 109, 111, 113, 114, 116, 118, 119, 121], #[0, 0, 4, 16528282690043758247946, 34401066234099861044018491456225332, 23366761970331981086503499691196452, 0, 128, 0, 8589935104, 541730993450281595217904896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 8657043456, 4652673209825930921158330536899379200, 0, 0, 0, 10737418240, 0, 8589934592, 0, 0, 0, 0, 0, 549755813888, 0, 0, 23365335863406724328426815900090368, 609298613087191474051743744, 34398966687793233039072262541541376, 23365335863406724328426815900090368, 0, 541598767188901982640275456, 0, 0, 541598767188761245151920128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16528282690043758247946, 0, 16528282690043758247946, 541730993450281595217904896, 0, 541730993450281595217904896, 4652673209825930921158330536899379200, 0, 4652673209825930921158330536899379200, 0, 0, 0, 609298613087191474051743744, 0, 609298613087191474051743744, 541598767188761245151920128, 0, 541598767188761245151920128, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 0, 23366761970331981086499101644685344, 5234213389422786833242074286202552384, 34401066234099861044013543653900336, 23366761970331981086499101644685344, 0, 4652759410065688630665469512290140160, 0, 0, 4652673209824873111066167736203739136, 0, 0, 0, 34398966687793233039067314739216384, 0, 23365335863406724328422417853579264, 0, 34398966687793233039067314739216384, 23365335863406724328422417853579264, 0, 5234213389422786833242074286202552384, 0, 5234213389422786833242074286202552384, 4652673209824873111066167736203739136, 0, 4652673209824873111066167736203739136, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[7, 13, 29, 32], [2, 3, 4, 5, 11, 13, 14, 23, 26, 27, 35, 37, 39, 42, 43, 44, 45, 51, 54, 71, 73, 77, 79, 95, 97, 98, 99, 100, 102, 105, 109, 111, 113, 114, 116, 118, 119, 121], #[0, 0, 4, 8, 34401066234099861044018491456225332, 23366761970331981086503499691196452, 0, 0, 0, 0, 0, 2048, 0, 137438961664, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 137506062336, 2658821074943301938785052486879150080, 0, 0, 0, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 549755813888, 0, 0, 23365335863406724328426815900090368, 18023194602504192, 34398966687793233039072262541541376, 23365335863406724328426815900090368, 0, 0, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3738908547412756411525379414917382232, 0, 2991130926103390865260123358821875784, 0, 0, 0, 3323521273076726510563709621760950272, 0, 2658821074943301938785052486879150080, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 0, 23366761970331981086499101644685344, 2991130926102776957617350304809877568, 34401066234099861044013543653900336, 23366761970331981086499101644685344, 0, 3323521273075970931926450478384152576, 0, 0, 2658821074942697475875245172157579264, 0, 0, 0, 34398966687793233039067314739216384, 0, 23365335863406724328422417853579264, 0, 34398966687793233039067314739216384, 23365335863406724328422417853579264, 0, 3738908547411989026971913097427550288, 0, 2991130926102776957617350304809877568, 3323521273075970931926450478384152576, 0, 2658821074942697475875245172157579264, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[7, 13, 28, 29], [2, 3, 4, 5, 6, 11, 13, 14, 23, 26, 27, 28, 30, 35, 37, 39, 42, 43, 44, 45, 51, 54, 95, 97, 98, 99, 100, 101, 102, 105, 106, 108, 109, 111, 113, 114], #[0, 0, 4, 8, 673439381371246869545123577872, 23366761970331981086499101644685344, 2991130926102776957617350304809877568, 0, 0, 0, 0, 2048, 0, 137438961664, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 137506062336, 2658821074943301938785052486879150080, 3323521273075970931926450478384152576, 0, 2658821074942697475875245172157579264, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 549755813888, 0, 0, 23365335863406724328426815900090368, 18023194602504192, 34398966687793233039067314739216384, 23365335863406724328422417853579264, 0, 0, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 0, 23366761970331981086499101644685344, 2991130926102776957617350304809877568, 673439381371246869545123577872, 23366761970331981086499101644685344, 2991130926102776957617350304809877568, 3323521273075970931926450478384152576, 0, 0, 2658821074942697475875245172157579264, 3323521273075970931926450478384152576, 0, 2658821074942697475875245172157579264, 34398966687793233039067314739216384, 0, 23365335863406724328422417853579264, 0, 34398966687793233039067314739216384, 23365335863406724328422417853579264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[17, 21, 23, 27, 29, 33], [1, 2, 4, 5, 7, 8, 9, 23, 25, 26, 28, 29, 31, 32, 39, 41, 42, 44, 45, 47, 48, 55, 58, 63, 65, 71, 72, 74, 75, 77, 78, 80, 81, 83, 84, 86, 87, 95, 96, 97, 99, 100, 102, 104, 106, 107, 109, 110, 111, 113, 114, 116, 117, 122, 123], #[0, 16528282690043758247946, 4, 0, 2099546306628004946228914683956, 1426106925256758076683791106084, 0, 128, 132226261520350065984768, 36894051105962459648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 9520290829465226393419776, 182541686432865033815525865553920, 0, 268741927248384633117301951954944, 182541686432865033815525865553920, 0, 8462480737302427845263360, 8462480737302425697779712, 0, 0, 0, 0, 0, 0, 549755813888, 0, 67699845898430228899823616, 23365335863406724328426815900090368, 0, 34398966687793233039071712785727488, 23365335863406724328426815900090368, 0, 541598767188901982640275456, 541598767188761245151920128, 0, 0, 0, 0, 0, 0, 46441828003501572740, 0, 0, 37182285880227791364, 0, 0, 0, 0, 46117563882453074560, 0, 36894051105962459648, 0, 0, 0, 0, 0, 16528282690043758247946, 16528282690043758247946, 0, 132226261520350065984768, 132226261520350065984768, 0, 9520290829465226393419776, 9520290829465226393419776, 0, 8462480737302425697779712, 8462480737302425697779712, 0, 67699845898430228899823616, 67699845898430228899823616, 0, 541598767188761245151920128, 541598767188761245151920128, 0, 0, 0, 0, 0, 0, 0, 673439381371246869545123577872, 37847952807517005319046481697637924928, 1426106925256758076683791106080, 0, 2099546306628004946228914683952, 1426106925256758076683791106080, 0, 268741927248384633117301884846080, 0, 182541686432865033815525798445056, 0, 268741927248384633117301884846080, 182541686432865033815525798445056, 0, 11033630824386508710644896885637120, 37266412627919091596870575147639111680, 23365335863406724328422417853579264, 0, 34398966687793233039067314739216384, 23365335863406724328422417853579264, 0, 37847952807517005319046481697637924928, 37847952807517005319046481697637924928, 0, 0, 0, 0, 37266412627919091596870575147639111680, 37266412627919091596870575147639111680, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[13, 17, 18, 19, 23, 29], [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 39, 41, 42, 43, 44, 45, 47, 48, 51, 54, 55, 57, 58, 63, 65, 67, 68, 69, 71, 72, 74, 75, 83, 84, 86, 87, 95, 97, 99, 100, 109, 111, 113, 114], #[0, 2, 4, 33792940123912206, 34401066234099861055981177966439092, 23366761970331981096073648899367460, 0, 128, 154780283842816966500811008, 36893488147419103744, 0, 2048, 295147905179352829952, 590295810358705659904, 33776997205309440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 174085318024790275157655552, 23365335863406724337996965108252672, 33792940123881472, 34398966687793233051034949051744256, 23365335863406724337996965108252672, 0, 232113757366431014008651776, 154742504910954009339101184, 0, 0, 33776997205278720, 0, 0, 33776997205278720, 36028797018963968, 0, 295292020367428681728, 288230376151711744, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 261191728984703603191054722, 174127819323136101964579074, 0, 232170425764225449751216512, 154780283842816966500811008, 0, 0, 0, 0, 0, 0, 0, 261127977037184862980669440, 174085318024790275157655552, 0, 232113757366431014008651776, 154742504910954009339101184, 0, 0, 0, 0, 0, 0, 0, 34401066234099861055981177966439092, 0, 23366761970331981096073648899367460, 0, 34401066234099861055981177966439092, 23366761970331981096073648899367460, 0, 0, 0, 0, 0, 0, 0, 0, 34398966687793233051034949051744256, 0, 23365335863406724337996965108252672, 0, 34398966687793233051034949051744256, 23365335863406724337996965108252672, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[6, 13, 28, 33], [1, 3, 4, 6, 11, 12, 14, 23, 25, 27, 28, 30, 35, 36, 39, 41, 43, 51, 54, 71, 72, 83, 84, 95, 96, 98, 99, 101, 102, 105, 106, 108, 109, 110, 116, 117, 122, 123], #[0, 2, 0, 8, 3738908547418895487953109973022541016, 0, 2991130926108302126402307807023989832, 0, 0, 0, 0, 2048, 68719480832, 0, 18014398509498368, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 68753031168, 0, 2658821074948137642063511020757843968, 3323521273082771139661782786961833984, 0, 2658821074948137642063511020757843968, 0, 0, 0, 0, 103079215104, 68719476736, 0, 0, 549755813888, 0, 10635122040668046008162379381482717184, 0, 18023194602504192, 0, 0, 0, 0, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16201913429054048261757057476797137282, 10801275619369365507838038684368634114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15952683061002069012243568522468261888, 10635122040668046008162379381482717184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83076789350659749837829651442958464, 10801275619369365507838036485345378560, 0, 2991130926108302126402307805816030208, 3738908547418895487953109971537757312, 0, 2991130926108302126402307805816030208, 3323521273082771139661782785477050368, 0, 0, 2658821074948137642063511019549884416, 3323521273082771139661782785477050368, 0, 2658821074948137642063511019549884416, 15952683061002069012243565773689192448, 10635122040668046008162377182459461632, 0, 0, 0, 0, 0, 16201913429054048261757054728018067840, 10801275619369365507838036485345378560, 0, 0, 0, 0, 15952683061002069012243565773689192448, 10635122040668046008162377182459461632, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[6, 12, 27, 33], [1, 2, 4, 5, 11, 12, 13, 23, 25, 26, 28, 29, 35, 36, 39, 41, 42, 51, 53, 71, 72, 83, 84, 95, 96, 97, 99, 100, 102, 104, 106, 107, 109, 110, 116, 117, 122, 123], #[0, 2, 4, 0, 270841473555012638063530875027508, 183967793358121791892209656660004, 0, 0, 0, 0, 0, 2048, 68719480832, 9007199254749184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 68753031168, 182541686432865033815525865553920, 0, 268741927248384633117301960343552, 182541686432865033815525865553920, 0, 0, 0, 0, 0, 103079215104, 68719476736, 0, 0, 549755813888, 0, 10635122040513303503251425372143616000, 9011597301252096, 0, 0, 0, 0, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16201913428821877835992832027045920770, 10801275619214585223995221717867823106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15952683060769955254877137508459610112, 10635122040513303503251425372143616000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39614081257132168796771975168, 10801275619195237688514902582404055040, 183967793358121791892209052680192, 0, 270841473555012638063529994223616, 183967793358121791892209052680192, 0, 268741927248384633117301079539712, 0, 182541686432865033815525261574144, 0, 268741927248384633117301079539712, 182541686432865033815525261574144, 0, 15952683060740941035206383659487592448, 10635122040493960690137589106325061632, 0, 0, 0, 0, 0, 16201913428792856532772353873606082560, 10801275619195237688514902582404055040, 0, 0, 0, 0, 15952683060740941035206383659487592448, 10635122040493960690137589106325061632, 0]⟩

theorem originalAddress : certificate.witnesses[31]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness031
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[16, 17, 21, 26, 27, 32], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 25, 26, 27, 28, 29, 31, 32, 55, 58, 59, 60, 62, 63, 65, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 89, 91, 92, 94, 95, 97, 98, 99, 100, 102, 104, 105, 106, 107, 116, 118, 119, 121], #[0, 9669045373675631030568846, 4, 8, 16, 163526927429441592793075250364448, 4611686018427387968, 128, 8594706998822786501183360, 36893488147419103744, 19807116260216786607547614208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 9520290829465237206335488, 182541686432865033815525865553920, 2658821074948137642063511295635750912, 243388915243820045087367820738560, 162259276829213363391578547159040, 0, 8462480737302436435197952, 8462480737302436435197952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36028797018963968, 0, 0, 37181718523570814976, 576460752303423488, 5764607523034234880, 0, 4611686018427387904, 9223372036854775808, 0, 36893488147419103232, 19807040702353060693224194048, 0, 0, 0, 0, 106253245864567017309320, 9669045373675630921516936, 85002596691653613847560, 94447329657392904275072, 8594706998822786501183360, 19807116260216786607547614208, 6800207735332308569292800, 9520290829465237097283584, 2658821074948137642063511295635750912, 8462480737302436435197952, 8462480737302436435197952, 0, 0, 0, 0, 0, 0, 0, 27853650967507865269226700800, 0, 22282920781500281995325865984, 24758800868717953829675466752, 0, 19807040702353060693224194048, 86873680196890846171321218367504, 0, 183967793358121791892209656660000, 2991130926108217123805616428288049216, 245290391144162389189612875546672, 163526927429441592793075250364448, 0, 86200240815519599301776094789632, 0, 182541686432865033815525865553920, 2658821074948137642063511295635750912, 243388915243820045087367820738560, 162259276829213363391578547159040, 0, 0, 0, 0, 0, 0, 0, 0, 3738821673738592343861074359664771136, 0, 2991130926108217123805616428288049216, 3323435072841955620062481285744951296, 0, 2658821074948137642063511295635750912, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness033
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 125 35 := ⟨[11, 20, 24, 25], [1, 3, 7, 8, 10, 11, 12, 14, 39, 41, 43, 47, 50, 51, 52, 55, 57, 59, 63, 64, 67, 70, 71, 72, 73, 74, 75, 76, 83, 85, 86, 88, 89, 90, 92, 93], #[0, 2, 0, 8, 0, 0, 0, 21250649172913403461760, 11141502873313512374608593152, 0, 21599954931853138573333695485391668224, 2048, 4503599627374592, 0, 1180591620717411319808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 549755813888, 0, 4505798650626048, 0, 21272840229765359430139591359129976832, 0, 0, 0, 26584559916133530753138674345896312832, 0, 0, 21267647932906824602511052066707734528, 6755399441055744, 4503599627370496, 0, 0, 36028797018963968, 0, 11141460372159281735877525504, 0, 1181168081469714726912, 0, 0, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 0, 1328165573307087716352, 0, 0, 1180591620717411303424, 21250649172913403461760, 11141502873313512374608593152, 21599954931853138573333695485391668224, 21250649172913403461760, 11141502873313512374608593152, 21599954931853138573333695485391668224, 0, 0, 0, 0, 0, 0, 26584559916133530753138674345896312832, 0, 21267647932906824602511052066707734528, 26584559916133530753138674345896312832, 0, 21267647932906824602511052066707734528, 16712190558022749821702504448, 11141460372015166547801669632, 0, 16712190558022749821702504448, 11141460372015166547801669632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161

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
    List (BaseCocycleCoordinateWitness 13 125 35) :=
  (certificate.witnesses.toList.drop 33).take 1

theorem originalWitnessesChecked033To034 :
    (originalWitnessWindow033To034).all originalWitnessChecker = true :=
  OriginalBitwiseWitness033.archivedCoordinatePassed

#print axioms originalWitnessesChecked033To034

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial161
