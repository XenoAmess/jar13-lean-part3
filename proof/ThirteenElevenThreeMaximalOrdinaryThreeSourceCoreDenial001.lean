module

public import R865ThreeCore001Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial001MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import FiniteTopologyR865ThreeRoofOriginalMarkedCoreDenial001MaskPermissionsClauseBinding

@[expose] public section

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[10, 17, 18, 19, 28, 33], [3, 4, 9, 11, 12, 13, 14, 15, 33, 37, 38, 43, 45, 47, 48, 50, 54, 55, 60, 63, 64, 65, 66, 67, 69, 79, 81, 91, 93, 94, 95, 96, 105, 107, 108, 109, 110, 112, 114, 118, 120], #[0, 0, 0, 8, 16, 0, 0, 0, 0, 512, 0, 35184372090880, 9223372036854779904, 8192, 16384, 73786976294838239232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 0, 137438953472, 1332148662789602378198556781232259072, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 1947111321950560361121148588523520, 1298074214633706907414099059015680, 0, 1125899906842624, 0, 0, 0, 36911502545928585216, 36028797018963968, 0, 0, 0, 0, 10376293541461622784, 0, 0, 9223372036854775808, 18446744073709551616, 36893488147419103232, 73786976294838206464, 1691106968313803441175546625188213552, 0, 1352918028487112658469731580373930256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1665145263667795669407338676059373568, 0, 1332148662789602378198556781232259072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689644016485492497484299192246272, 0, 1460422623145748818185607245217792, 1352918028487107345807438352023060480, 1947230164194331757627538904473600, 1298153442796221171751692602982400, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794554952622014464, 0, 1460333491462920270805814508257280, 1332148662789602378198556781232259072, 1947111321950560361121148588523520, 1298074214633706907414099059015680, 0, 1691106968313796800347680089749626880, 0, 1352918028487107345807438352023060480, 0, 0, 0, 1665145263667795669407338676059373568, 0, 1332148662789602378198556781232259072]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[8, 9, 16, 24], [2, 3, 5, 6, 7, 9, 10, 11, 33, 36, 37, 39, 41, 43, 44, 50, 53, 54, 56, 57, 60, 62, 67, 68, 70, 71, 85, 86, 88, 89], #[0, 0, 4, 8, 0, 32, 618972380970046760348024896, 2199023255680, 0, 512, 17592186045440, 4611686018427389952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8589934592, 0, 0, 17660905521152, 2336462209024, 0, 2748779069440, 0, 2199023255552, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 1125899906842624, 0, 0, 696341272251148791961354240, 4629700416936869888, 0, 928455029680207988288126976, 618970019786805325525417984, 0, 0, 5764607523034234880, 0, 4611686018427387904, 0, 0, 0, 0, 1044515892870065409484652644, 696343928582295406136787012, 0, 928458571455070140522037344, 618972380970046760348024896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511908373345488221503488, 696341272251148791961354240, 0, 928455029680207988288126976, 618970019786805325525417984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 121) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 121).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow024To048 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 24).take 24

theorem originalWitnessesChecked024To048 :
    (originalWitnessWindow024To048).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked024To048

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow048To072 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 48).take 24

theorem originalWitnessesChecked048To072 :
    (originalWitnessWindow048To072).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked048To072

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow072To096 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 72).take 24

theorem originalWitnessesChecked072To096 :
    (originalWitnessWindow072To096).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked072To096

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow096To120 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 96).take 24

theorem originalWitnessesChecked096To120 :
    (originalWitnessWindow096To120).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked096To120

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow120To144 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 120).take 24

theorem originalWitnessesChecked120To144 :
    (originalWitnessWindow120To144).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked120To144

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow144To168 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 144).take 24

theorem originalWitnessesChecked144To168 :
    (originalWitnessWindow144To168).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked144To168

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow168To192 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 168).take 24

theorem originalWitnessesChecked168To192 :
    (originalWitnessWindow168To192).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked168To192

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow192To216 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 192).take 24

theorem originalWitnessesChecked192To216 :
    (originalWitnessWindow192To216).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked192To216

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow216To240 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 216).take 24

theorem originalWitnessesChecked216To240 :
    (originalWitnessWindow216To240).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked216To240

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow240To264 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 240).take 24

theorem originalWitnessesChecked240To264 :
    (originalWitnessWindow240To264).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked240To264

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow264To288 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 264).take 24

theorem originalWitnessesChecked264To288 :
    (originalWitnessWindow264To288).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked264To288

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow288To312 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 288).take 24

theorem originalWitnessesChecked288To312 :
    (originalWitnessWindow288To312).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked288To312

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow312To336 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 312).take 24

theorem originalWitnessesChecked312To336 :
    (originalWitnessWindow312To336).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked312To336

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow336To360 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 336).take 24

theorem originalWitnessesChecked336To360 :
    (originalWitnessWindow336To360).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked336To360

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow360To361 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 360).take 1

theorem originalWitnessesChecked360To361 :
    (originalWitnessWindow360To361).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked360To361

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

namespace FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001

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
      originalWitnessWindow024To048 ++
      originalWitnessWindow048To072 ++
      originalWitnessWindow072To096 ++
      originalWitnessWindow096To120 ++
      originalWitnessWindow120To144 ++
      originalWitnessWindow144To168 ++
      originalWitnessWindow168To192 ++
      originalWitnessWindow192To216 ++
      originalWitnessWindow216To240 ++
      originalWitnessWindow240To264 ++
      originalWitnessWindow264To288 ++
      originalWitnessWindow288To312 ++
      originalWitnessWindow312To336 ++
      originalWitnessWindow336To360 ++
      originalWitnessWindow360To361 := by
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
      originalWitnessesChecked024To048,
      originalWitnessesChecked048To072,
      originalWitnessesChecked072To096,
      originalWitnessesChecked096To120,
      originalWitnessesChecked120To144,
      originalWitnessesChecked144To168,
      originalWitnessesChecked168To192,
      originalWitnessesChecked192To216,
      originalWitnessesChecked216To240,
      originalWitnessesChecked240To264,
      originalWitnessesChecked264To288,
      originalWitnessesChecked288To312,
      originalWitnessesChecked312To336,
      originalWitnessesChecked336To360,
      originalWitnessesChecked360To361, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 34
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenThreeMaximalOrdinaryThreeSourceCoreDenial001
