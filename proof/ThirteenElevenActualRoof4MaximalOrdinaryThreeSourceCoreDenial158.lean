module

public import R865MarkedCore158Part012
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial158MaskPermissionsTreeWindow012
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore158Part013
public import R865MarkedCore158Part014
public import R865MarkedCore158Part015

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 38 := ⟨[10, 11, 13, 16, 17, 20], [1, 3, 4, 6, 7, 8, 10, 11, 12, 14, 27, 29, 31, 35, 38, 39, 40, 42, 43, 45, 47, 48, 50, 51, 52, 55, 56], #[0, 2, 0, 8, 346082279958793432, 0, 307511412056409160, 128, 4503599627370752, 0, 274877907968, 2048, 4096, 0, 4398046527488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1100048498688, 0, 2147483648, 0, 0, 0, 309237645312, 0, 0, 274877906944, 549755813888, 1099511627776, 0, 4398046511104, 8796093022208, 0, 35184372088832, 0, 307511412056391680, 346082279958773760, 0, 307511412056391680, 6755399441055744, 4503599627370496, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[94]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness094
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094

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
    ((certificate.witnesses.toList.drop 94).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 94).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness094

def originalWitnessWindow094To095 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 94).take 1

theorem originalWitnessesChecked094To095 :
    (originalWitnessWindow094To095).all originalWitnessChecker = true :=
  OriginalBitwiseWitness094.archivedCoordinatePassed

#print axioms originalWitnessesChecked094To095

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 93 38 := ⟨[18, 20, 21, 24, 26, 29], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 43, 45, 46, 51, 53, 55, 56, 57, 59, 61, 62, 64, 65, 67, 68, 71, 72], #[0, 2, 4, 0, 12604314349114354576052, 10076533950263842578980, 0, 128, 295147905179352826112, 9007199254741504, 0, 2048, 4096, 144115188075864064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 72092778410016768, 70368744177664, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 36028797018963968, 72057594037927936, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 10076533950263842570240, 0, 12604314349114354565120, 10076533950263842570240, 0, 442721857769029238784, 295147905179352825856, 0, 0, 7083549724304467820544, 4722366482869645213696, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[95]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 93) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 93).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness095
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095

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
    ((certificate.witnesses.toList.drop 95).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 95).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness095

def originalWitnessWindow095To096 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 95).take 1

theorem originalWitnessesChecked095To096 :
    (originalWitnessWindow095To096).all originalWitnessChecker = true :=
  OriginalBitwiseWitness095.archivedCoordinatePassed

#print axioms originalWitnessesChecked095To096

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow096To120 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 96).take 24

theorem originalWitnessesChecked096To120 :
    (originalWitnessWindow096To120).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked096To120

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow120To144 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 120).take 24

theorem originalWitnessesChecked120To144 :
    (originalWitnessWindow120To144).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked120To144

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow144To168 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 144).take 24

theorem originalWitnessesChecked144To168 :
    (originalWitnessWindow144To168).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked144To168

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow168To192 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 168).take 24

theorem originalWitnessesChecked168To192 :
    (originalWitnessWindow168To192).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked168To192

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow192To216 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 192).take 24

theorem originalWitnessesChecked192To216 :
    (originalWitnessWindow192To216).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked192To216

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow216To240 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 216).take 24

theorem originalWitnessesChecked216To240 :
    (originalWitnessWindow216To240).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked216To240

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow240To264 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 240).take 24

theorem originalWitnessesChecked240To264 :
    (originalWitnessWindow240To264).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked240To264

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow264To288 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 264).take 24

theorem originalWitnessesChecked264To288 :
    (originalWitnessWindow264To288).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked264To288

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow288To312 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 288).take 24

theorem originalWitnessesChecked288To312 :
    (originalWitnessWindow288To312).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked288To312

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow312To336 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 312).take 24

theorem originalWitnessesChecked312To336 :
    (originalWitnessWindow312To336).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked312To336

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow336To360 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 336).take 24

theorem originalWitnessesChecked336To360 :
    (originalWitnessWindow336To360).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked336To360

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow360To384 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 360).take 24

theorem originalWitnessesChecked360To384 :
    (originalWitnessWindow360To384).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked360To384

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow384To408 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 384).take 24

theorem originalWitnessesChecked384To408 :
    (originalWitnessWindow384To408).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked384To408

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow408To432 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 408).take 24

theorem originalWitnessesChecked408To432 :
    (originalWitnessWindow408To432).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked408To432

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow432To456 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 432).take 24

theorem originalWitnessesChecked432To456 :
    (originalWitnessWindow432To456).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked432To456

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow456To480 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 456).take 24

theorem originalWitnessesChecked456To480 :
    (originalWitnessWindow456To480).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked456To480

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow480To484 :
    List (BaseCocycleCoordinateWitness 13 93 38) :=
  (certificate.witnesses.toList.drop 480).take 4

theorem originalWitnessesChecked480To484 :
    (originalWitnessWindow480To484).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked480To484

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158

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
      originalWitnessWindow044To045 ++
      originalWitnessWindow045To046 ++
      originalWitnessWindow046To047 ++
      originalWitnessWindow047To048 ++
      originalWitnessWindow048To049 ++
      originalWitnessWindow049To050 ++
      originalWitnessWindow050To051 ++
      originalWitnessWindow051To052 ++
      originalWitnessWindow052To053 ++
      originalWitnessWindow053To054 ++
      originalWitnessWindow054To055 ++
      originalWitnessWindow055To056 ++
      originalWitnessWindow056To057 ++
      originalWitnessWindow057To058 ++
      originalWitnessWindow058To059 ++
      originalWitnessWindow059To060 ++
      originalWitnessWindow060To061 ++
      originalWitnessWindow061To062 ++
      originalWitnessWindow062To063 ++
      originalWitnessWindow063To064 ++
      originalWitnessWindow064To065 ++
      originalWitnessWindow065To066 ++
      originalWitnessWindow066To067 ++
      originalWitnessWindow067To068 ++
      originalWitnessWindow068To069 ++
      originalWitnessWindow069To070 ++
      originalWitnessWindow070To071 ++
      originalWitnessWindow071To072 ++
      originalWitnessWindow072To073 ++
      originalWitnessWindow073To074 ++
      originalWitnessWindow074To075 ++
      originalWitnessWindow075To076 ++
      originalWitnessWindow076To077 ++
      originalWitnessWindow077To078 ++
      originalWitnessWindow078To079 ++
      originalWitnessWindow079To080 ++
      originalWitnessWindow080To081 ++
      originalWitnessWindow081To082 ++
      originalWitnessWindow082To083 ++
      originalWitnessWindow083To084 ++
      originalWitnessWindow084To085 ++
      originalWitnessWindow085To086 ++
      originalWitnessWindow086To087 ++
      originalWitnessWindow087To088 ++
      originalWitnessWindow088To089 ++
      originalWitnessWindow089To090 ++
      originalWitnessWindow090To091 ++
      originalWitnessWindow091To092 ++
      originalWitnessWindow092To093 ++
      originalWitnessWindow093To094 ++
      originalWitnessWindow094To095 ++
      originalWitnessWindow095To096 ++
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
      originalWitnessWindow360To384 ++
      originalWitnessWindow384To408 ++
      originalWitnessWindow408To432 ++
      originalWitnessWindow432To456 ++
      originalWitnessWindow456To480 ++
      originalWitnessWindow480To484 := by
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
      originalWitnessesChecked044To045,
      originalWitnessesChecked045To046,
      originalWitnessesChecked046To047,
      originalWitnessesChecked047To048,
      originalWitnessesChecked048To049,
      originalWitnessesChecked049To050,
      originalWitnessesChecked050To051,
      originalWitnessesChecked051To052,
      originalWitnessesChecked052To053,
      originalWitnessesChecked053To054,
      originalWitnessesChecked054To055,
      originalWitnessesChecked055To056,
      originalWitnessesChecked056To057,
      originalWitnessesChecked057To058,
      originalWitnessesChecked058To059,
      originalWitnessesChecked059To060,
      originalWitnessesChecked060To061,
      originalWitnessesChecked061To062,
      originalWitnessesChecked062To063,
      originalWitnessesChecked063To064,
      originalWitnessesChecked064To065,
      originalWitnessesChecked065To066,
      originalWitnessesChecked066To067,
      originalWitnessesChecked067To068,
      originalWitnessesChecked068To069,
      originalWitnessesChecked069To070,
      originalWitnessesChecked070To071,
      originalWitnessesChecked071To072,
      originalWitnessesChecked072To073,
      originalWitnessesChecked073To074,
      originalWitnessesChecked074To075,
      originalWitnessesChecked075To076,
      originalWitnessesChecked076To077,
      originalWitnessesChecked077To078,
      originalWitnessesChecked078To079,
      originalWitnessesChecked079To080,
      originalWitnessesChecked080To081,
      originalWitnessesChecked081To082,
      originalWitnessesChecked082To083,
      originalWitnessesChecked083To084,
      originalWitnessesChecked084To085,
      originalWitnessesChecked085To086,
      originalWitnessesChecked086To087,
      originalWitnessesChecked087To088,
      originalWitnessesChecked088To089,
      originalWitnessesChecked089To090,
      originalWitnessesChecked090To091,
      originalWitnessesChecked091To092,
      originalWitnessesChecked092To093,
      originalWitnessesChecked093To094,
      originalWitnessesChecked094To095,
      originalWitnessesChecked095To096,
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
      originalWitnessesChecked360To384,
      originalWitnessesChecked384To408,
      originalWitnessesChecked408To432,
      originalWitnessesChecked432To456,
      originalWitnessesChecked456To480,
      originalWitnessesChecked480To484, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 38
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial158
