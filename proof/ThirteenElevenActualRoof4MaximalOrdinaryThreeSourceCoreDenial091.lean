module

public import R865MarkedCore091Part003
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial091MaskPermissionsTreeWindow010
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[13, 15, 17, 23], [3, 4, 5, 7, 8, 9, 12, 13, 19, 23, 24, 25, 27, 29, 33, 49, 53, 54, 55, 58, 59, 62, 64, 66, 67, 69, 70, 72, 73, 75, 88, 91, 93, 95, 97, 100, 102, 104], #[0, 0, 0, 8, 16, 32, 0, 20322023684908802592744157479040, 288230376151712000, 512, 0, 0, 4611686018427392000, 38369227673324457304064, 0, 0, 0, 0, 0, 524288, 0, 0, 0, 21550060203879899825444097097728, 42501298345835413635072, 25353012004564588029934231879680, 0, 20282409603651670423947385503744, 0, 47223664828705578942464, 0, 0, 0, 37778931862965751644160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 562949953421312, 0, 0, 0, 4620693217682128896, 306244774661193728, 324259173170675712, 0, 0, 288230376151711744, 5188146770730811392, 0, 0, 4611686018427387904, 0, 53956726415609582592528, 0, 43165381132488957501456, 47961534591653961015808, 0, 38369227673324457304064, 53126622932292652761088, 0, 42501298345835413635072, 47223664828705578942464, 0, 37778931862965751644160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26831421896481153423232519897256, 0, 0, 21592150165215602754790667321480, 0, 25402529606136003240930196848800, 0, 20322023684908802592744157479040, 0, 26779118929821346106618031898624, 0, 0, 21550060203879899825444097097728, 0, 25353012004564588029934231879680, 0, 20282409603651670423947385503744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[5, 19, 25, 29], [2, 4, 5, 6, 9, 11, 13, 19, 22, 24, 29, 31, 34, 37, 39, 40, 41, 44, 48, 64, 66, 67, 69, 70, 72, 76, 78, 79, 81, 88, 90, 92, 93, 94, 97, 101, 106, 108, 111, 112, 115, 117, 118, 120], #[0, 0, 4, 0, 129127208515966861330, 8194124737861266807130083876143204, 5516836457173922206780662097117252, 0, 0, 512, 0, 2147485696, 0, 4232273386635989195170816, 0, 0, 0, 0, 0, 524288, 0, 0, 2151677952, 0, 2326192409656668858580008639741820928, 0, 0, 0, 0, 2684354560, 0, 2147483648, 0, 0, 17179869184, 0, 0, 5516815412193254355315988812005376, 0, 4760145415049880199495680, 8194093479875274851278142673256448, 5516815412193254355315988812005376, 0, 0, 4231240368985453646315520, 0, 0, 0, 4231240368967861460271104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129127208515966861330, 0, 129127208515966861330, 4232273386635989195170816, 0, 4232273386635989195170816, 2326192409656668858580008639741820928, 0, 2326192409656668858580008639741820928, 0, 0, 0, 4760145415049880199495680, 0, 4760145415049880199495680, 4231240368967861460271104, 0, 4231240368967861460271104, 0, 0, 0, 0, 0, 0, 10213005324104387267917774880, 0, 5516836457173922206780524658163776, 0, 2616961118533503632684920242870157568, 8194124737861266807129929257320544, 5516836457173922206780524658163776, 0, 0, 2326197638715386535884944791778099200, 0, 0, 0, 2326192409656660594438663617843822592, 0, 0, 0, 0, 8194093479875274851277988054433792, 0, 5516815412193254355315851373051904, 0, 0, 8194093479875274851277988054433792, 5516815412193254355315851373051904, 0, 0, 2616961118533503632684920242870157568, 0, 2616961118533503632684920242870157568, 2326192409656660594438663617843822592, 0, 2326192409656660594438663617843822592, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[5]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness005
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 5).take 1

theorem originalWitnessesChecked005To006 :
    (originalWitnessWindow005To006).all originalWitnessChecker = true :=
  OriginalBitwiseWitness005.archivedCoordinatePassed

#print axioms originalWitnessesChecked005To006

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[6, 12, 21, 24], [3, 4, 5, 7, 8, 9, 12, 13, 19, 23, 24, 25, 28, 29, 32, 49, 53, 54, 55, 57, 59, 63, 64, 66, 67, 69, 82, 84, 85, 87, 88, 92, 93, 96, 97, 101, 102, 105], #[0, 0, 0, 8, 16, 32, 0, 144115188075856000, 40644047369817605185488314958080, 512, 0, 0, 4294971392, 154743104429854929922826240, 0, 0, 0, 0, 0, 524288, 0, 0, 0, 4303355904, 43100120407759799650888194195456, 45635421608216258453881617383424, 0, 0, 40564819207303340847894771007488, 4831838208, 0, 0, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 562949953421312, 0, 0, 0, 153122387330596864, 174085327265893036521947136, 180143985094819840, 0, 144115188075855872, 0, 193428140938173457111187456, 0, 0, 0, 154742514134044571217166336, 217607487452526705998045712, 0, 174085991348679690065813520, 193428878807936405493260800, 0, 154743104429854929922826240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 217606657349043389068214272, 0, 174085327265893036521947136, 193428140938173457111187456, 0, 154742514134044571217166336, 48423572061696756178023187218736, 0, 0, 0, 43184300330431205509581334642960, 45724553291044805833674354327840, 0, 0, 40644047369817605185488314958080, 48329179133701245932062128996352, 0, 0, 0, 43100120407759799650888194195456, 45635421608216258453881617383424, 0, 0, 40564819207303340847894771007488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[5, 11, 21, 24], [2, 4, 5, 6, 8, 9, 11, 13, 19, 22, 24, 25, 28, 29, 31, 49, 52, 54, 55, 56, 59, 63, 64, 66, 67, 69, 82, 84, 85, 87, 88, 92, 93, 96, 97, 101, 102, 105], #[0, 0, 4, 0, 16, 32, 72057594037928000, 0, 40644047369817605185488314958080, 512, 0, 2147485696, 0, 154743104429854929922826240, 0, 0, 0, 0, 0, 524288, 0, 0, 2151677952, 0, 43100120407759799650888194195456, 45635421608216258453881617383424, 0, 0, 40564819207303340847894771007488, 2684354560, 0, 2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 562949953421312, 0, 0, 76561193665298432, 0, 174085327265893036521947136, 108086391056891904, 72057594037927936, 0, 0, 193428140938173457111187456, 0, 0, 0, 154742514134044571217166336, 217607487452526705998045712, 0, 174085991348679690065813520, 193428878807936405493260800, 0, 154743104429854929922826240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 217606657349043389068214272, 0, 174085327265893036521947136, 193428140938173457111187456, 0, 154742514134044571217166336, 48423572061696756178023187218736, 0, 0, 0, 43184300330431205509581334642960, 45724553291044805833674354327840, 0, 0, 40644047369817605185488314958080, 48329179133701245932062128996352, 0, 0, 0, 43100120407759799650888194195456, 45635421608216258453881617383424, 0, 0, 40564819207303340847894771007488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness007
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 7).take 1

theorem originalWitnessesChecked007To008 :
    (originalWitnessWindow007To008).all originalWitnessChecker = true :=
  OriginalBitwiseWitness007.archivedCoordinatePassed

#print axioms originalWitnessesChecked007To008

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness008
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[8, 17, 22, 31], [2, 4, 5, 6, 9, 11, 13, 19, 22, 24, 25, 26, 29, 33, 34, 37, 39, 44, 46, 64, 66, 67, 69, 70, 72, 73, 75, 76, 78, 88, 90, 92, 93, 94, 97, 99, 102, 103, 106, 110, 115, 117, 121, 123], #[0, 0, 4, 0, 129127208515966861330, 16035346813873352045837186236516, 10796075082607801377395333660740, 0, 0, 512, 0, 70368744179712, 0, 67146148428312431567872, 0, 0, 0, 0, 0, 524288, 0, 0, 10775030101939949912722048548864, 0, 74377272105206594666496, 16004088827881396193895983349760, 10775030101939949912722048548864, 0, 0, 66113130760185233539072, 0, 0, 0, 66113130760184696668160, 17179869184, 0, 0, 70506183131136, 0, 18631421461914953356484035846166544384, 0, 0, 0, 0, 87960930222080, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129127208515966861330, 0, 129127208515966861330, 67146148428312431567872, 0, 67146148428312431567872, 74377272105206594666496, 0, 74377272105206594666496, 66113130760184696668160, 0, 66113130760184696668160, 18631421461914953356484035846166544384, 0, 18631421461914953356484035846166544384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10213005324104387267917774880, 0, 10796075082607801377395329466432, 0, 18922190170791267489684210452453654784, 16035346813873352045837181517920, 10796075082607801377395329466432, 0, 0, 16004088827881396193895978631168, 0, 10775030101939949912722044354560, 0, 0, 16004088827881396193895978631168, 10775030101939949912722044354560, 0, 0, 18634098739982106471933915964108701696, 0, 0, 0, 18631421461914424451437953827427319808, 0, 0, 0, 0, 18922190170791267489684210452453654784, 0, 18922190170791267489684210452453654784, 0, 0, 0, 18631421461914424451437953827427319808, 0, 18631421461914424451437953827427319808]⟩

theorem originalAddress : certificate.witnesses[8]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness008
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 8).take 1

theorem originalWitnessesChecked008To009 :
    (originalWitnessWindow008To009).all originalWitnessChecker = true :=
  OriginalBitwiseWitness008.archivedCoordinatePassed

#print axioms originalWitnessesChecked008To009

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness009
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[13, 15, 19, 26], [3, 4, 5, 7, 8, 9, 12, 13, 34, 38, 39, 40, 42, 44, 48, 49, 53, 54, 55, 58, 59, 62, 64, 66, 67, 69, 76, 78, 79, 81, 88, 91, 93, 95, 106, 109, 111, 113], #[0, 0, 0, 8, 16, 32, 0, 10384633331150912389234187476926592, 288230376151712000, 512, 0, 0, 4611686018427392000, 2418441935321092031782912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17179869184, 0, 0, 0, 11033630824386508710631977624010752, 2720083094414940375613440, 12980742146337069071331738381189120, 0, 10384593717069655257065390704951296, 0, 3022314549335640099520512, 0, 0, 0, 2417851639510733326123008, 562949953421312, 0, 0, 0, 4620693217682128896, 306244774661193728, 324259173170675712, 0, 0, 288230376151711744, 5188146770730811392, 0, 0, 4611686018427387904, 0, 3400933971449095582130704, 0, 2720747177201593919479824, 3023052419098588481593856, 0, 2418441935321092031782912, 0, 0, 0, 0, 0, 0, 3400103867965778652299264, 0, 2720083094414940375613440, 3022314549335640099520512, 0, 2417851639510733326123008, 0, 0, 0, 0, 0, 0, 13710961195035189013910745973260456, 0, 0, 11033672914347844413561324194234504, 0, 12980791663938640486542734346158240, 0, 10384633331150912389234187476926592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13710908892068529206594131485261824, 0, 0, 11033630824386508710631977624010752, 0, 12980742146337069071331738381189120, 0, 10384593717069655257065390704951296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[9]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness009
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness009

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
    ((certificate.witnesses.toList.drop 9).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 9).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness009

def originalWitnessWindow009To010 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 9).take 1

theorem originalWitnessesChecked009To010 :
    (originalWitnessWindow009To010).all originalWitnessChecker = true :=
  OriginalBitwiseWitness009.archivedCoordinatePassed

#print axioms originalWitnessesChecked009To010

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness010
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[13, 14, 19, 25], [2, 4, 5, 6, 8, 9, 11, 13, 34, 37, 39, 40, 41, 44, 48, 49, 52, 54, 55, 58, 59, 61, 64, 66, 67, 69, 76, 78, 79, 81, 88, 90, 93, 94, 106, 108, 111, 112], #[0, 0, 4, 0, 16, 32, 5192316665575456194617093738463296, 0, 288230376151712000, 512, 0, 2305843009213696000, 0, 2418441935321092031782912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17179869184, 0, 0, 5516815412193254355315988812005376, 0, 2720083094414940375613440, 7788445287802241442799043028713472, 5192296858534827628532695352475648, 0, 0, 3022314549335640099520512, 0, 0, 0, 2417851639510733326123008, 562949953421312, 0, 0, 2310346608841064448, 0, 306244774661193728, 324259173170675712, 0, 0, 288230376151711744, 2882303761517117440, 0, 2305843009213693952, 0, 0, 3400933971449095582130704, 0, 2720747177201593919479824, 3023052419098588481593856, 0, 2418441935321092031782912, 0, 0, 0, 0, 0, 0, 3400103867965778652299264, 0, 2720083094414940375613440, 3022314549335640099520512, 0, 2417851639510733326123008, 0, 0, 0, 0, 0, 0, 8194124737861266807130083876143204, 0, 5516836457173922206780662097117252, 0, 0, 7788474998363184291925640607694944, 5192316665575456194617093738463296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8194093479875274851278142673256448, 0, 5516815412193254355315988812005376, 0, 0, 7788445287802241442799043028713472, 5192296858534827628532695352475648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[10]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness010
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness010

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
    ((certificate.witnesses.toList.drop 10).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 10).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness010

def originalWitnessWindow010To011 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 10).take 1

theorem originalWitnessesChecked010To011 :
    (originalWitnessWindow010To011).all originalWitnessChecker = true :=
  OriginalBitwiseWitness010.archivedCoordinatePassed

#print axioms originalWitnessesChecked010To011

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[8, 11, 21, 27], [2, 4, 5, 6, 8, 9, 11, 13, 34, 37, 39, 40, 43, 44, 46, 49, 52, 54, 55, 56, 59, 63, 64, 66, 67, 69, 82, 84, 85, 87, 88, 92, 93, 96, 106, 110, 111, 114], #[0, 0, 4, 0, 16, 32, 72057594037928000, 0, 20769266662301824778468374953853184, 512, 0, 70368744179712, 0, 154743104429854929922826240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17179869184, 0, 0, 70506183131136, 0, 22067261648773017421263955248021504, 23365335863406724328397129086140416, 0, 0, 20769187434139310514130781409902592, 87960930222080, 0, 70368744177664, 0, 0, 562949953421312, 0, 0, 76561193665298432, 0, 174085327265893036521947136, 108086391056891904, 72057594037927936, 0, 0, 193428140938173457111187456, 0, 0, 0, 154742514134044571217166336, 217607487452526705998045712, 0, 174085991348679690065813520, 193428878807936405493260800, 0, 154743104429854929922826240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 217606657349043389068214272, 0, 174085327265893036521947136, 193428140938173457111187456, 0, 154742514134044571217166336, 24744634109383033427472070167494960, 0, 0, 0, 22067345828695688827122648388469008, 23365424995089552875776921823084832, 0, 0, 20769266662301824778468374953853184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24744539716455037917226109109272576, 0, 0, 0, 22067261648773017421263955248021504, 23365335863406724328397129086140416, 0, 0, 20769187434139310514130781409902592, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 124 32 := ⟨[9, 12, 21, 27], [3, 4, 5, 7, 8, 9, 12, 13, 34, 38, 39, 40, 43, 44, 47, 49, 53, 54, 55, 57, 59, 63, 64, 66, 67, 69, 82, 84, 85, 87, 88, 92, 93, 96, 106, 110, 111, 114], #[0, 0, 0, 8, 16, 32, 0, 144115188075856000, 20769266662301824778468374953853184, 512, 0, 0, 140737488359424, 154743104429854929922826240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17179869184, 0, 0, 0, 141012366262272, 22067261648773017421263955248021504, 23365335863406724328397129086140416, 0, 0, 20769187434139310514130781409902592, 158329674399744, 0, 0, 140737488355328, 0, 562949953421312, 0, 0, 0, 153122387330596864, 174085327265893036521947136, 180143985094819840, 0, 144115188075855872, 0, 193428140938173457111187456, 0, 0, 0, 154742514134044571217166336, 217607487452526705998045712, 0, 174085991348679690065813520, 193428878807936405493260800, 0, 154743104429854929922826240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 217606657349043389068214272, 0, 174085327265893036521947136, 193428140938173457111187456, 0, 154742514134044571217166336, 24744634109383033427472070167494960, 0, 0, 0, 22067345828695688827122648388469008, 23365424995089552875776921823084832, 0, 0, 20769266662301824778468374953853184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24744539716455037917226109109272576, 0, 0, 0, 22067261648773017421263955248021504, 23365335863406724328397129086140416, 0, 0, 20769187434139310514130781409902592, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 124) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 124).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow013To037 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 13).take 24

theorem originalWitnessesChecked013To037 :
    (originalWitnessWindow013To037).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked013To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow037To061 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 37).take 24

theorem originalWitnessesChecked037To061 :
    (originalWitnessWindow037To061).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked037To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow061To085 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 61).take 24

theorem originalWitnessesChecked061To085 :
    (originalWitnessWindow061To085).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked061To085

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow085To109 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 85).take 24

theorem originalWitnessesChecked085To109 :
    (originalWitnessWindow085To109).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked085To109

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow109To133 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 109).take 24

theorem originalWitnessesChecked109To133 :
    (originalWitnessWindow109To133).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked109To133

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow133To157 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 133).take 24

theorem originalWitnessesChecked133To157 :
    (originalWitnessWindow133To157).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked133To157

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow157To181 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 157).take 24

theorem originalWitnessesChecked157To181 :
    (originalWitnessWindow157To181).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked157To181

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow181To205 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 181).take 24

theorem originalWitnessesChecked181To205 :
    (originalWitnessWindow181To205).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked181To205

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow205To229 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 205).take 24

theorem originalWitnessesChecked205To229 :
    (originalWitnessWindow205To229).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked205To229

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow229To253 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 229).take 24

theorem originalWitnessesChecked229To253 :
    (originalWitnessWindow229To253).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked229To253

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow253To277 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 253).take 24

theorem originalWitnessesChecked253To277 :
    (originalWitnessWindow253To277).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked253To277

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow277To301 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 277).take 24

theorem originalWitnessesChecked277To301 :
    (originalWitnessWindow277To301).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked277To301

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow301To325 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 301).take 24

theorem originalWitnessesChecked301To325 :
    (originalWitnessWindow301To325).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked301To325

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow325To349 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 325).take 24

theorem originalWitnessesChecked325To349 :
    (originalWitnessWindow325To349).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked325To349

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow349To362 :
    List (BaseCocycleCoordinateWitness 13 124 32) :=
  (certificate.witnesses.toList.drop 349).take 13

theorem originalWitnessesChecked349To362 :
    (originalWitnessWindow349To362).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked349To362

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091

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
      originalWitnessWindow013To037 ++
      originalWitnessWindow037To061 ++
      originalWitnessWindow061To085 ++
      originalWitnessWindow085To109 ++
      originalWitnessWindow109To133 ++
      originalWitnessWindow133To157 ++
      originalWitnessWindow157To181 ++
      originalWitnessWindow181To205 ++
      originalWitnessWindow205To229 ++
      originalWitnessWindow229To253 ++
      originalWitnessWindow253To277 ++
      originalWitnessWindow277To301 ++
      originalWitnessWindow301To325 ++
      originalWitnessWindow325To349 ++
      originalWitnessWindow349To362 := by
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
      originalWitnessesChecked013To037,
      originalWitnessesChecked037To061,
      originalWitnessesChecked061To085,
      originalWitnessesChecked085To109,
      originalWitnessesChecked109To133,
      originalWitnessesChecked133To157,
      originalWitnessesChecked157To181,
      originalWitnessesChecked181To205,
      originalWitnessesChecked205To229,
      originalWitnessesChecked229To253,
      originalWitnessesChecked253To277,
      originalWitnessesChecked277To301,
      originalWitnessesChecked301To325,
      originalWitnessesChecked325To349,
      originalWitnessesChecked349To362, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 32
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial091
