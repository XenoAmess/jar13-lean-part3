module

public import R865ThreeCore000Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial000MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 107 33 := ⟨[2, 17, 28, 31], [2, 4, 5, 10, 11, 13, 16, 18, 19, 24, 41, 44, 46, 52, 53, 55, 57, 59, 61, 65, 73, 75, 79, 80, 82, 83, 86, 91, 92, 95, 96, 97, 98, 100, 104, 105], #[0, 0, 4, 0, 16, 524320, 0, 0, 0, 0, 1024, 9007199254743040, 0, 8192, 0, 0, 589824, 0, 786432, 524288, 0, 0, 0, 0, 1267727971591365202206225596416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 9024791440785408, 0, 40569771080797278309709305085952, 0, 0, 0, 0, 0, 13510798882111488, 9007199254740992, 0, 39614685720150062502416220168, 0, 40649000452237794537127507132480, 0, 1426189132324901718166905819136, 0, 1584650293061896998641423482880, 0, 0, 0, 1267727971591365202206208819200, 0, 0, 0, 0, 0, 0, 0, 60854656592861718356239853813760, 0, 40569771080797278239340560908288, 0, 0, 0, 39614685720150062502416220168, 40649000452237794537127507132480, 0, 1426189132324901718166905819136, 1584650293061896998641423482880, 0, 0, 1267727971591365202206208819200, 0, 0, 0, 0, 60854656592861718356239853813760, 40569771080797278239340560908288, 0, 0, 39614685720150062502416220168, 40649000452237794537127507132480, 1426189132324901718166905819136, 1584650293061896998641423482880, 0, 1267727971591365202206208819200, 0, 0, 0, 60854656592861718356239853813760, 40569771080797278239340560908288, 0]⟩

theorem originalAddress : certificate.witnesses[16]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 107) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 107).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness016
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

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
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 107 33 := ⟨[16, 20, 25, 32], [3, 4, 6, 7, 9, 10, 27, 31, 32, 34, 35, 41, 45, 49, 51, 52, 55, 56, 57, 58, 59, 67, 68, 69, 70, 73, 77, 79, 81, 82, 87, 89, 91, 94, 95, 97, 104, 106], #[0, 0, 0, 8, 9299428828759954822232, 0, 6199619219360044814408, 128, 0, 2251799813685760, 142281407322658057857146296468496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 0, 6198106009885248323584, 9297159014547760087040, 0, 6198106009885248323584, 618970019642690171809300480, 0, 0, 0, 0, 0, 2199023255552, 0, 0, 0, 2286984185774080, 0, 0, 0, 2814749767106560, 0, 2251799813685248, 142004102104765368190371033513984, 0, 0, 756604737398244368, 6199619219357897330752, 9299428828757673120848, 6199619219357897330752, 142278930838116577287082887611408, 0, 0, 0, 0, 0, 0, 0, 9297159014545478385664, 6198106009883100839936, 9297159014545478385664, 6198106009883100839936, 0, 0, 142001626224686797427622212009984, 0, 0, 0, 142001626224686797427622212009984, 0, 604462909807314587353088, 0, 621387871281919395798974464, 142281407124317904395716404445184, 0, 0, 0, 0, 773712524553362671811952640, 0, 618970019642690137449562112, 0, 142004101906425971333678539735040, 0, 0, 142004101906425971333678539735040, 142278930639776423827852018843648, 0, 142278930639776423827852018843648, 0, 0, 0, 0, 0, 0, 142001626026347400573128741486592, 0, 142001626026347400573128741486592]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 107) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 107).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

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
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 107 33 := ⟨[8, 17, 30, 31], [2, 4, 5, 10, 11, 27, 30, 32, 33, 38, 41, 44, 46, 52, 53, 55, 57, 59, 67, 71, 73, 75, 79, 80, 82, 87, 90, 91, 92, 95, 96, 97, 101, 103, 104, 105], #[0, 0, 4, 0, 16, 8589934624, 0, 0, 0, 0, 1024, 9007199254743040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 9663676416, 0, 12884901888, 8589934592, 0, 0, 0, 0, 10142442748948670317927382122496, 0, 0, 2199023255552, 0, 0, 9024791440785408, 0, 40569771080797278309709305085952, 0, 0, 0, 0, 0, 13510798882111488, 9007199254740992, 0, 39614685720150062502416220168, 0, 40649000452237794537127507132480, 0, 10300903909682206833613201215488, 0, 0, 0, 0, 0, 0, 0, 12677898692352761650951449739264, 0, 0, 0, 10142442748948670317652504215552, 0, 60854656592861718356239853813760, 0, 40569771080797278239340560908288, 0, 0, 0, 39614685720150062502416220168, 40649000452237794537127507132480, 0, 10300903909682206833613201215488, 0, 0, 0, 0, 12677898692352761650951449739264, 0, 0, 10142442748948670317652504215552, 60854656592861718356239853813760, 40569771080797278239340560908288, 0, 0, 39614685720150062502416220168, 40649000452237794537127507132480, 10300903909682206833613201215488, 0, 0, 0, 12677898692352761650951449739264, 0, 10142442748948670317652504215552, 60854656592861718356239853813760, 40569771080797278239340560908288, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 107) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 107).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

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
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 107 33 := ⟨[10, 11, 19, 24, 25, 28], [2, 3, 7, 9, 10, 11, 12, 13, 17, 21, 24, 26, 27, 30, 31, 35, 37, 38, 39, 55, 56, 59, 60, 61, 62, 65, 66, 79, 81, 82, 83, 85, 86, 87, 89, 95, 97, 98, 100], #[0, 0, 18026115797940590910189070195836, 8, 0, 0, 0, 128, 0, 137438953984, 756604737398244368, 18025960450972770430336765009008, 98358615861839794240, 8192, 0, 0, 0, 96845406387043434496, 0, 0, 0, 38685626227668133592694784, 0, 0, 48422703193504612352, 0, 96845406387043303424, 134217728, 0, 0, 17748810580046388033939010748416, 139586437120, 0, 0, 0, 34359738368, 0, 137438953472, 17748655837541477361401292914688, 17748655837541477361401292914688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49179307930902864912, 98358615861839925312, 0, 0, 49179307930902856720, 98358615861839794240, 48422703193504620544, 96845406387043434496, 0, 0, 48422703193504612352, 96845406387043303424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 604462909807314587353088, 0, 2417851639229258349412352, 2495789877893993877676484460544, 9671406556917033397649408, 0, 38685626227668133590597632, 2218485264464970622953207103488, 773712524553362671811952640, 0, 618970019642690137449562112, 0, 0, 0, 0, 0, 2495799549300550794709882109952, 0, 2495789877893993877676484460544, 2218494935871527539986604752896, 0, 2218485264464970622953207103488, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 107) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 107).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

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
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 107 33 := ⟨[11, 14, 29, 32], [2, 4, 5, 10, 11, 27, 30, 32, 38, 39, 41, 44, 46, 47, 52, 55, 57, 59, 67, 69, 73, 77, 79, 80, 82, 87, 88, 91, 94, 95, 96, 97, 101, 102, 104, 106], #[0, 0, 4, 0, 16, 140737488355360, 0, 0, 0, 0, 1024, 549755815936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 550829555712, 0, 5070911887693626382153129394176, 0, 0, 0, 0, 0, 824633720832, 549755813888, 0, 2199023255552, 0, 0, 158329674399744, 0, 211106232532992, 140737488355328, 0, 0, 0, 0, 81149445908582452653671468498944, 0, 0, 39614685720150062502416220168, 0, 5150141259134142679935780651072, 0, 81307907069315984666032538128384, 0, 0, 0, 0, 0, 0, 0, 7606367831097717715447779950592, 0, 5070911887693626382148834426880, 0, 0, 0, 101434331420646888266971134033920, 0, 0, 0, 81149445908582448150071841128448, 0, 39614685720150062502416220168, 5150141259134142679935780651072, 0, 81307907069315984666032538128384, 0, 0, 0, 0, 7606367831097717715447779950592, 5070911887693626382148834426880, 0, 0, 101434331420646888266971134033920, 0, 0, 81149445908582448150071841128448, 39614685720150062502416220168, 5150141259134142679935780651072, 81307907069315984666032538128384, 0, 0, 0, 7606367831097717715447779950592, 5070911887693626382148834426880, 0, 101434331420646888266971134033920, 0, 81149445908582448150071841128448]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 107) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 107).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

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
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow021To045 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 21).take 24

theorem originalWitnessesChecked021To045 :
    (originalWitnessWindow021To045).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked021To045

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow045To069 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 45).take 24

theorem originalWitnessesChecked045To069 :
    (originalWitnessWindow045To069).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked045To069

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow069To093 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 69).take 24

theorem originalWitnessesChecked069To093 :
    (originalWitnessWindow069To093).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked069To093

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow093To117 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 93).take 24

theorem originalWitnessesChecked093To117 :
    (originalWitnessWindow093To117).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked093To117

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow117To141 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 117).take 24

theorem originalWitnessesChecked117To141 :
    (originalWitnessWindow117To141).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked117To141

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow141To165 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 141).take 24

theorem originalWitnessesChecked141To165 :
    (originalWitnessWindow141To165).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked141To165

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow165To189 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 165).take 24

theorem originalWitnessesChecked165To189 :
    (originalWitnessWindow165To189).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked165To189

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow189To213 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 189).take 24

theorem originalWitnessesChecked189To213 :
    (originalWitnessWindow189To213).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked189To213

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow213To237 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 213).take 24

theorem originalWitnessesChecked213To237 :
    (originalWitnessWindow213To237).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked213To237

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow237To261 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 237).take 24

theorem originalWitnessesChecked237To261 :
    (originalWitnessWindow237To261).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked237To261

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow261To285 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 261).take 24

theorem originalWitnessesChecked261To285 :
    (originalWitnessWindow261To285).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked261To285

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow285To309 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 285).take 24

theorem originalWitnessesChecked285To309 :
    (originalWitnessWindow285To309).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked285To309

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow309To333 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 309).take 24

theorem originalWitnessesChecked309To333 :
    (originalWitnessWindow309To333).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked309To333

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow333To357 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 333).take 24

theorem originalWitnessesChecked333To357 :
    (originalWitnessWindow333To357).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked333To357

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow357To367 :
    List (BaseCocycleCoordinateWitness 12 107 33) :=
  (certificate.witnesses.toList.drop 357).take 10

theorem originalWitnessesChecked357To367 :
    (originalWitnessWindow357To367).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked357To367

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000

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
      originalWitnessWindow021To045 ++
      originalWitnessWindow045To069 ++
      originalWitnessWindow069To093 ++
      originalWitnessWindow093To117 ++
      originalWitnessWindow117To141 ++
      originalWitnessWindow141To165 ++
      originalWitnessWindow165To189 ++
      originalWitnessWindow189To213 ++
      originalWitnessWindow213To237 ++
      originalWitnessWindow237To261 ++
      originalWitnessWindow261To285 ++
      originalWitnessWindow285To309 ++
      originalWitnessWindow309To333 ++
      originalWitnessWindow333To357 ++
      originalWitnessWindow357To367 := by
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
      originalWitnessesChecked021To045,
      originalWitnessesChecked045To069,
      originalWitnessesChecked069To093,
      originalWitnessesChecked093To117,
      originalWitnessesChecked117To141,
      originalWitnessesChecked141To165,
      originalWitnessesChecked165To189,
      originalWitnessesChecked189To213,
      originalWitnessesChecked213To237,
      originalWitnessesChecked237To261,
      originalWitnessesChecked261To285,
      originalWitnessesChecked285To309,
      originalWitnessesChecked309To333,
      originalWitnessesChecked333To357,
      originalWitnessesChecked357To367, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 33
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial000
