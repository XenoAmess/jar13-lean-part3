module

public import R865MarkedCore136Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial136MaskPermissionsTreeWindow009
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore136Part006

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[9, 21, 31, 38], [1, 3, 7, 10, 11, 12, 14, 31, 33, 35, 43, 46, 63, 65, 67, 71, 74, 75, 76, 79, 80, 81, 82, 84, 91, 92, 103, 105, 106, 108, 109, 110, 123, 124, 130, 131, 136, 137], #[0, 2, 0, 8, 0, 0, 0, 456354243304400972365509519475848, 0, 0, 365083394645431860578443925128200, 2048, 75557863725914323423232, 0, 70368744194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 174245839511497617788628533609034279813120, 0, 70403103916032, 0, 0, 0, 0, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 75594757214061742522368, 0, 365083372884767107515118780416000, 0, 0, 0, 456354216103570031036353088585728, 0, 0, 365083372884767107515118780416000, 113336795588871485128704, 75557863725914323419136, 0, 0, 5440166188265831286177920, 176946830798932577722701446087177922412800, 365083394645284286625854248715264, 456354243304244175040882988287104, 0, 365083394645284286625854248715264, 0, 0, 0, 0, 0, 0, 261336857795347588701993109044091806547968, 174224571863565059134662072696061204365312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 456354216103413233711726557396992, 0, 365083372884619533562529104003072, 456354216103413233711726557396992, 0, 365083372884619533562529104003072, 265452149617409026515562221199160472764802, 176968099744939351010374814132775080165634, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 261368759267246426682942800413549272236032, 174245839511497617788628533609034279813120, 0, 0, 0, 0, 0, 265420246198398866584052169130766883619200, 176946830798932577722701446087177922412800, 0, 0, 0, 0, 261336857795347588701993109044091806547968, 174224571863565059134662072696061204365312, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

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
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[8, 19, 22, 23, 34, 35], [2, 3, 4, 5, 6, 11, 13, 14, 31, 34, 35, 36, 37, 38, 43, 45, 63, 66, 67, 68, 70, 75, 77, 78, 109, 111, 112, 113, 114, 115, 123, 125, 126, 127, 128, 129], #[0, 0, 4, 8, 16, 340303136108372602773888729554524045344, 64, 0, 0, 0, 0, 2048, 0, 8192, 302231454903657293692928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 17179869184, 765635325572111542792592867030716121088, 170141183460469231731687303784603582464, 340282366920938463463374607569207164928, 680564733841876926926749215138414329856, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 151189514428123485044736, 147573952589676412928, 1475739525896764129280, 0, 1180591620717411303424, 0, 0, 0, 0, 37778931862957161709568, 0, 151115727451828646838272, 302231454903657293676544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180786041057572945223628387573693415440, 0, 382841028121919178120624820748839551008, 765682056243838356241249641497679102016, 170151568054186301386944364777262022672, 340303136108372602773888729554524045344, 680606272216745205547777459109048090688, 0, 0, 0, 0, 0, 0, 0, 180775007426748558714917760268993822720, 0, 382817662786055771396296433515358060544, 765635325572111542792592867030716121088, 170141183460469231731687303784603582464, 340282366920938463463374607569207164928, 680564733841876926926749215138414329856, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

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
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[9, 19, 22, 34], [2, 3, 4, 5, 6, 11, 13, 14, 31, 34, 35, 36, 37, 43, 46, 63, 66, 67, 68, 70, 75, 77, 109, 111, 113, 114, 123, 125, 127, 128], #[0, 0, 4, 8, 16, 340303136108372602773888729554524045344, 1180591620717411303488, 0, 0, 0, 0, 2048, 0, 151115727451828646846464, 70368744194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 382817662786055771396296433515358060544, 70403103916032, 510423550381407695195061911353810747392, 340282366920938463463374607569207164928, 0, 0, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 151189514428123485044736, 1328165573307087716352, 1475739525896764129280, 0, 1180591620717411303424, 0, 0, 0, 0, 188894659314785808547840, 0, 151115727451828646838272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 563627069179492123344253208322532966452, 0, 382841028121919178120624820748839551012, 0, 510454704162558904160833094331786068016, 340303136108372602773888729554524045344, 0, 0, 0, 0, 0, 0, 0, 0, 563592670212804330111214193784351883264, 0, 382817662786055771396296433515358060544, 0, 510423550381407695195061911353810747392, 340282366920938463463374607569207164928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039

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
    ((certificate.witnesses.toList.drop 39).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 39).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness039

def originalWitnessWindow039To040 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[7, 23, 30, 39], [1, 3, 7, 8, 11, 12, 14, 31, 33, 35, 43, 44, 63, 65, 67, 71, 72, 75, 78, 79, 80, 81, 82, 83, 91, 93, 103, 104, 106, 107, 109, 112, 123, 126, 130, 132, 136, 138], #[0, 2, 0, 8, 0, 0, 0, 273812545976925782105270492594562, 182541697317956670318204898246914, 0, 0, 2048, 17592186048512, 0, 302231454903657293692928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 17600775979008, 0, 348534214318860352885189989046213733777408, 0, 0, 0, 0, 0, 0, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 182541686437624293786542325891072, 0, 302379028856246970089472, 0, 0, 0, 273812529656427217307776634060800, 182541686437624293786542325891072, 0, 0, 340010386766614455386112, 0, 0, 302231454903657293676544, 5440166188265831286177920, 182541697317919776830057479143680, 353893661597865155445402892176554868081664, 273812545976879665245086218715520, 182541697317919776830057479143680, 0, 0, 0, 0, 0, 0, 0, 435561429658912647836655181742352034168832, 0, 348449143727130118269324145394321431986176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 273812529656381100447592360181760, 182541686437587400298394906787840, 0, 273812529656381100447592360181760, 182541686437587400298394906787840, 0, 442462787254361924101283771425328891692168, 0, 0, 353978737381892248596096364358943499093000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 435657134074609161779504255850728726200320, 0, 0, 348534214318860352885189989046213733777408, 0, 0, 0, 442367076997331444306753615220143829288064, 0, 353893661597865155445402892176554868081664, 0, 0, 0, 435561429658912647836655181742352034168832, 0, 348449143727130118269324145394321431986176]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040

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
    ((certificate.witnesses.toList.drop 40).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 40).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness040

def originalWitnessWindow040To041 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[8, 21, 23, 31, 35, 38], [1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 14, 31, 33, 34, 35, 36, 38, 43, 45, 63, 65, 67, 71, 74, 75, 76, 78, 79, 80, 81, 82, 84, 91, 92, 103, 105, 106, 108, 109, 110, 112, 113, 115, 123, 124, 126, 127, 129, 130, 131, 136, 137], #[0, 2, 132003672389646, 8, 443313545094632855608218493328380039023832, 0, 354659343654108993801644141888421291377736, 456354243304400972365509519475848, 0, 0, 365083394645431860578443925128200, 2048, 75557863725914323423232, 131941395363840, 302231454903657293692928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 174245839511497617788628533609034279813120, 132003672358912, 349214779052702229812116738331720892284928, 436507839991911507938162692448816581312512, 0, 349214779052702229812116738331720892284928, 0, 0, 0, 0, 131941395333120, 0, 131941395333120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 75594757214061742522368, 0, 147573952589676412928, 0, 0, 0, 456354216103570031036353088585728, 0, 0, 365083372884767107515118780416000, 37778931862957161709568, 75557863725914323419136, 0, 302231454903657293676544, 5440166188265831286177920, 176946830798932577722701446087177922412800, 365083394645284286625854248715264, 456354243304244175040882988287104, 0, 365083394645284286625854248715264, 0, 0, 0, 0, 0, 0, 261336857795347588701993109044091806547968, 174224571863565059134662072696061204365312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 456354216103413233711726557396992, 0, 365083372884619533562529104003072, 456354216103413233711726557396992, 0, 365083372884619533562529104003072, 88484049872469675505187407066385392599168, 176968099744939351010374814132775080165632, 0, 354659343654108993801644141888421291361280, 443313545094632855608218493328380039005312, 0, 354659343654108993801644141888421291361280, 0, 0, 0, 0, 0, 0, 0, 87122919755748808894314266804514992422912, 174245839511497617788628533609034279813120, 0, 349214779052702229812116738331720892284928, 436507839991911507938162692448816581312512, 0, 349214779052702229812116738331720892284928, 265420246198398866584052169130766883619200, 176946830798932577722701446087177922412800, 0, 0, 0, 0, 261336857795347588701993109044091806547968, 174224571863565059134662072696061204365312, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041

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
    ((certificate.witnesses.toList.drop 41).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 41).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness041

def originalWitnessWindow041To042 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[8, 20, 23, 27], [2, 3, 7, 9, 10, 11, 13, 14, 31, 34, 35, 39, 42, 43, 45, 63, 66, 67, 71, 73, 75, 78, 79, 81, 82, 84, 91, 93, 94, 96], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 9444732965739290427904, 79247505327378176058385761280, 2048, 0, 35184372097024, 302231454903657293692928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 35201551958016, 89131682828547384225143193600, 0, 0, 0, 99035203142830426939732262912, 0, 0, 79228162514264341991590461440, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 9518519942034128633856, 302379028856246970089472, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 340010386766614455386112, 0, 0, 302231454903657293676544, 111441804366625558881661617288, 0, 89153443493300447550287905800, 99059381659222719523226387584, 0, 79247505327378176058385761280, 0, 0, 0, 0, 0, 0, 111414603535684229725230727168, 0, 89131682828547384225143193600, 99035203142830426939732262912, 0, 79228162514264341991590461440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042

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
    ((certificate.witnesses.toList.drop 42).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 42).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness042

def originalWitnessWindow042To043 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[6, 18, 31, 35], [2, 3, 4, 5, 6, 7, 9, 10, 31, 34, 35, 36, 38, 39, 41, 63, 66, 67, 68, 69, 71, 74, 79, 81, 82, 84, 103, 105, 106, 108, 109, 112, 113, 115, 123, 126, 127, 129], #[0, 0, 4, 8, 16, 590295810358705651744, 680606272216745205547777459109048090688, 128, 0, 2199023256064, 324518573020129306548701396730880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 2216203124736, 765635325572111542792592867030716121088, 850705917302346158658436518923017912320, 0, 680564733841876926926749215138414329856, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 664082786653543858176, 365083372884767107515118780416000, 885443715538058477568, 590295810358705651712, 0, 405648192094284057651858429181952, 0, 0, 324518553677316192714634601431040, 0, 0, 0, 0, 456354243304400972365509519475848, 0, 365083394645431860578443925128200, 405648216272800449944441923306624, 0, 324518573020129306548701396730880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 456354216103570031036353088585728, 0, 365083372884767107515118780416000, 405648192094284057651858429181952, 0, 324518553677316192714634601431040, 946468097301411301464878029071372517464, 0, 0, 765682056243838356241249641497679102024, 850757840270931506934721823886310113360, 0, 680606272216745205547777459109048090688, 0, 0, 0, 0, 0, 0, 0, 946410332998860101507510627299709943808, 0, 0, 765635325572111542792592867030716121088, 850705917302346158658436518923017912320, 0, 680564733841876926926749215138414329856, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043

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
    ((certificate.witnesses.toList.drop 43).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 43).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness043

def originalWitnessWindow043To044 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[6, 9, 22, 31], [2, 3, 7, 9, 10, 11, 13, 14, 31, 34, 35, 39, 41, 43, 46, 63, 66, 67, 71, 74, 75, 77, 79, 81, 82, 84, 103, 105, 106, 108], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 2199023256064, 324518573020129306548701396730880, 2048, 0, 151115727451828646846464, 70368744194048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 2216203124736, 70403103916032, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 0, 151189514428123485044736, 365083372884767107515118780416000, 0, 0, 0, 405648192094284057651858429181952, 0, 0, 324518553677316192714634601431040, 188894659314785808547840, 0, 151115727451828646838272, 0, 456354243304400972365509519475848, 0, 365083394645431860578443925128200, 405648216272800449944441923306624, 0, 324518573020129306548701396730880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 456354216103570031036353088585728, 0, 365083372884767107515118780416000, 405648192094284057651858429181952, 0, 324518553677316192714634601431040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044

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
    ((certificate.witnesses.toList.drop 44).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 44).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness044

def originalWitnessWindow044To045 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[11, 13, 27, 29, 34, 35], [2, 3, 4, 5, 6, 7, 9, 10, 31, 34, 35, 36, 37, 38, 39, 42, 47, 50, 51, 52, 53, 55, 57, 58, 79, 81, 82, 84, 91, 93, 94, 96, 97, 99, 100, 102, 109, 111, 112, 113, 114, 115, 123, 125, 126, 127, 128, 129], #[0, 0, 4, 8, 16, 32, 680606272216745205547777459109048090688, 128, 0, 144115188075856384, 19342813113834066795299840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 382817662786055771396296433515358060544, 34359738368, 170141183460469231731687303784603582464, 340282366920938463463374607569207164928, 680564733841876926926749215138414329856, 99035203142830426939732262912, 0, 0, 79228162514264341991590461440, 0, 0, 0, 0, 140737488355328, 0, 0, 1125899906842624, 5704427701027322788911129821184, 13510798882111488, 9007199254740992, 0, 36028797018963968, 0, 144115188075855872, 5070602400913205836362964533248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27200830941329156430890120, 0, 21760664753063325144712200, 24178516392292583494124672, 0, 19342813113834066795299840, 0, 0, 0, 0, 0, 0, 111414603535684229723083243520, 0, 89131682828547384225143193600, 99035203142830426939732262912, 0, 79228162514264341991590461440, 7130534626284116894391939891200, 0, 5704427701027322788911129821184, 6338253001141471266656686702592, 0, 5070602400913205836362964533248, 0, 0, 0, 0, 0, 0, 180786041057572945223628387573693415440, 0, 382841028121919178120624820748839551008, 765682056243838356241249641497679102016, 170151568054186301386944364777262022672, 340303136108372602773888729554524045344, 680606272216745205547777459109048090688, 0, 0, 0, 0, 0, 0, 0, 180775007426748558714917760268993822720, 0, 382817662786055771396296433515358060544, 765635325572111542792592867030716121088, 170141183460469231731687303784603582464, 340282366920938463463374607569207164928, 680564733841876926926749215138414329856, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045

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
    ((certificate.witnesses.toList.drop 45).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 45).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness045

def originalWitnessWindow045To046 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[11, 13, 16, 27, 34, 35], [2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 31, 34, 35, 36, 37, 38, 39, 42, 47, 50, 51, 52, 53, 55, 57, 59, 62, 79, 81, 82, 84, 91, 93, 94, 96, 109, 111, 112, 113, 114, 115, 123, 125, 126, 127, 128, 129], #[0, 0, 4, 8, 16, 32, 680606272216745205547777459109048090688, 128, 0, 144115188075856384, 79247505327378176058385761280, 7130561827120269029054726819032, 0, 0, 5704449461696705552653211419720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 0, 382817662786055771396296433515358060544, 34359738368, 170141183460469231731687303784603582464, 340282366920938463463374607569207164928, 680564733841876926926749215138414329856, 99035203142830426939732262912, 0, 0, 79228162514264341991590461440, 0, 0, 0, 0, 140737488355328, 0, 0, 1125899906842624, 5704427701031952489328066691072, 13510798882111488, 9007199254740992, 0, 180143985094819840, 0, 144115188075855872, 0, 7130534626289327699898295910400, 0, 0, 5704427701031952489328066691072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 111441804366625558881661617288, 0, 89153443493300447550287905800, 99059381659222719523226387584, 0, 79247505327378176058385761280, 0, 0, 0, 0, 0, 0, 111414603535684229725230727168, 0, 89131682828547384225143193600, 99035203142830426939732262912, 0, 79228162514264341991590461440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 180786041057572945223628387573693415440, 0, 382841028121919178120624820748839551008, 765682056243838356241249641497679102016, 170151568054186301386944364777262022672, 340303136108372602773888729554524045344, 680606272216745205547777459109048090688, 0, 0, 0, 0, 0, 0, 0, 180775007426748558714917760268993822720, 0, 382817662786055771396296433515358060544, 765635325572111542792592867030716121088, 170141183460469231731687303784603582464, 340282366920938463463374607569207164928, 680564733841876926926749215138414329856, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046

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
    ((certificate.witnesses.toList.drop 46).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 46).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness046

def originalWitnessWindow046To047 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[3, 7, 34, 36], [1, 2, 4, 5, 11, 12, 13, 15, 17, 18, 27, 29, 31, 33, 34, 36, 37, 43, 44, 79, 80, 85, 86, 109, 110, 111, 113, 114, 116, 117, 123, 125, 127, 128, 130, 131, 133, 134], #[0, 2, 4, 0, 563627069179492123344253208322532966452, 382841028121919178120624820748839551012, 0, 0, 0, 0, 0, 2048, 17592186048512, 536879104, 0, 32768, 0, 21778237636439612147392543187782881902592, 537133056, 0, 0, 0, 0, 0, 0, 0, 0, 671088640, 0, 536870912, 0, 2147483648, 0, 17600775979008, 382817662786055771396296433515358060544, 0, 563592670212804330111214193784351883264, 382817662786055771396296433515358060544, 0, 0, 0, 0, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36750746804822003546598400191735426875394, 24500497869881335697732266794490284605442, 0, 0, 0, 0, 32667356454659418221088814781674322821120, 21778237636439612147392543187782881902592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 649037107316853453566312041152512, 24500497869881257117553991843593928572928, 382841028121919178120624820594220728320, 0, 563627069179492123344253208097047183360, 382841028121919178120624820594220728320, 0, 32667356454659302164210131777273550864384, 21778237636439534776140087851515700576256, 0, 0, 0, 0, 0, 563592670212804330111214193558866100224, 0, 382817662786055771396296433360739237888, 0, 563592670212804330111214193558866100224, 382817662786055771396296433360739237888, 0, 36750746804821885676330987765390892859392, 24500497869881257117553991843593928572928, 0, 32667356454659302164210131777273550864384, 21778237636439534776140087851515700576256, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047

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
    ((certificate.witnesses.toList.drop 47).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 47).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness047

def originalWitnessWindow047To048 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[8, 20, 21, 26], [1, 2, 7, 8, 9, 11, 12, 13, 31, 33, 34, 39, 40, 43, 45, 63, 65, 66, 71, 73, 75, 76, 79, 80, 82, 83, 91, 92, 94, 95], #[0, 2, 4, 0, 0, 0, 0, 128, 39623752663689086929681252608, 9444732965739290427904, 0, 2048, 75557863725914323423232, 35184372097024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 44565841414273691004470034432, 35201551958016, 0, 0, 0, 0, 59421121885698254844425404416, 39614081257132169896283602944, 0, 0, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 75594757214061742522368, 9518519942034128633856, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 113336795588871485128704, 75557863725914323419136, 0, 0, 66865082619975333998416101762, 44576721746650222667042390274, 0, 59435628995533630394521878912, 39623752663689086929681252608, 0, 0, 0, 0, 0, 0, 0, 66848762121410536504557568000, 44565841414273691004470034432, 0, 59421121885698254844425404416, 39614081257132169896283602944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048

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
    ((certificate.witnesses.toList.drop 48).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 48).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness048

def originalWitnessWindow048To049 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[7, 19, 22, 30, 34, 37], [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 19, 31, 33, 34, 36, 37, 43, 44, 63, 65, 66, 67, 68, 70, 71, 72, 75, 77, 79, 80, 81, 82, 83, 85, 87, 103, 104, 106, 107, 109, 111, 112, 113, 114, 116, 119, 123, 125, 127, 128, 130, 132, 133, 135], #[0, 2, 4, 8, 16, 340303136108372602773888729554524045344, 1180591620717411303488, 273812545976925782105270492594562, 182541697317956670318204898246914, 0, 0, 2048, 17592186048512, 151115727451828646846464, 0, 496908713652459900698733355346551166764168, 0, 0, 0, 397535544961770419119849676686274333246472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, 0, 17600775979008, 382817662786055771396296433515358060544, 0, 510423550381407695195061911353810747392, 340282366920938463463374607569207164928, 0, 0, 0, 0, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 182541686437624293786542325891072, 151189514428123485044736, 1328165573307087716352, 1475739525896764129280, 0, 1180591620717411303424, 273812529656427217307776634060800, 182541686437624293786542325891072, 0, 0, 188894659314785808547840, 0, 151115727451828646838272, 0, 5440166188265831286177920, 182541697317919776830057479143680, 397449804563745433511219752600355561538560, 273812545976879665245086218715520, 182541697317919776830057479143680, 0, 496812255704681791889024690749894696109184, 0, 397449804563745433511219752600355561538560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 273812529656381100447592360181760, 182541686437587400298394906787840, 0, 273812529656381100447592360181760, 182541686437587400298394906787840, 0, 10634473003386643836684022796431392768, 0, 382841028121919178120624820748839550976, 397535544961770242616680012950414825619456, 510454704162558904160833094331786067968, 340303136108372602773888729554524045312, 0, 496908713652459680069771275676726782328832, 0, 0, 397535544961770242616680012950414825619456, 0, 0, 0, 563592670212804330111214193784351883264, 0, 382817662786055771396296433515358060544, 0, 510423550381407695195061911353810747392, 340282366920938463463374607569207164928, 0, 496812255704681571260062611080070312230912, 0, 397449804563745257008050088864496054435840, 496812255704681571260062611080070312230912, 0, 397449804563745257008050088864496054435840, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049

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
    ((certificate.witnesses.toList.drop 49).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 49).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness049

def originalWitnessWindow049To050 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 139 40 := ⟨[4, 21, 24, 31], [1, 3, 7, 8, 10, 11, 12, 14, 15, 17, 19, 23, 24, 27, 30, 63, 65, 67, 71, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 103, 105, 106, 108], #[0, 2, 0, 8, 0, 0, 0, 5440166188265831286177920, 24500330418308276590967446293154531115264, 0, 365083394645284286625854248715264, 2048, 75557863725914323423232, 0, 1073758208, 32768, 0, 21778237636440231117412185877920348241920, 0, 1074266112, 0, 0, 0, 32667107224411137004392109353056719601664, 21778071482940758002928072902037813067776, 0, 0, 1207959552, 0, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9223372036854775808, 0, 75594757214061742522368, 0, 365083372884767107515118780416000, 0, 0, 0, 456354216103413233711726557396992, 0, 0, 365083372884619533562529104003072, 113336795588871485128704, 75557863725914323419136, 0, 0, 5440166188265831286177920, 24500330418308276590967446293154531115264, 365083394645284286625854248715264, 5440166188265831286177920, 24500330418308276590967446293154531115264, 365083394645284286625854248715264, 32667107224411137004392109353056719601664, 21778071482940758002928072902037813067776, 0, 32667107224411137004392109353056719601664, 21778071482940758002928072902037813067776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 456354216103413233711726557396992, 0, 365083372884619533562529104003072, 456354216103413233711726557396992, 0, 365083372884619533562529104003072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 139) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 139).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050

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
    ((certificate.witnesses.toList.drop 50).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 50).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness050

def originalWitnessWindow050To051 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow051To075 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 51).take 24

theorem originalWitnessesChecked051To075 :
    (originalWitnessWindow051To075).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked051To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow075To099 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 75).take 24

theorem originalWitnessesChecked075To099 :
    (originalWitnessWindow075To099).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked075To099

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow099To123 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 99).take 24

theorem originalWitnessesChecked099To123 :
    (originalWitnessWindow099To123).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked099To123

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow123To147 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 123).take 24

theorem originalWitnessesChecked123To147 :
    (originalWitnessWindow123To147).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked123To147

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow147To171 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 147).take 24

theorem originalWitnessesChecked147To171 :
    (originalWitnessWindow147To171).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked147To171

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow171To195 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 171).take 24

theorem originalWitnessesChecked171To195 :
    (originalWitnessWindow171To195).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked171To195

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow195To219 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 195).take 24

theorem originalWitnessesChecked195To219 :
    (originalWitnessWindow195To219).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked195To219

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow219To243 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 219).take 24

theorem originalWitnessesChecked219To243 :
    (originalWitnessWindow219To243).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked219To243

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow243To267 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 243).take 24

theorem originalWitnessesChecked243To267 :
    (originalWitnessWindow243To267).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked243To267

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow267To291 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 267).take 24

theorem originalWitnessesChecked267To291 :
    (originalWitnessWindow267To291).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked267To291

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow291To315 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 291).take 24

theorem originalWitnessesChecked291To315 :
    (originalWitnessWindow291To315).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked291To315

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow315To339 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 315).take 24

theorem originalWitnessesChecked315To339 :
    (originalWitnessWindow315To339).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked315To339

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow339To363 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 339).take 24

theorem originalWitnessesChecked339To363 :
    (originalWitnessWindow339To363).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked339To363

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow363To387 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 363).take 24

theorem originalWitnessesChecked363To387 :
    (originalWitnessWindow363To387).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked363To387

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow387To411 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 387).take 24

theorem originalWitnessesChecked387To411 :
    (originalWitnessWindow387To411).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked387To411

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow411To435 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 411).take 24

theorem originalWitnessesChecked411To435 :
    (originalWitnessWindow411To435).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked411To435

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow435To459 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 435).take 24

theorem originalWitnessesChecked435To459 :
    (originalWitnessWindow435To459).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked435To459

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow459To483 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 459).take 24

theorem originalWitnessesChecked459To483 :
    (originalWitnessWindow459To483).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked459To483

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow483To495 :
    List (BaseCocycleCoordinateWitness 13 139 40) :=
  (certificate.witnesses.toList.drop 483).take 12

theorem originalWitnessesChecked483To495 :
    (originalWitnessWindow483To495).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked483To495

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136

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
      originalWitnessWindow315To339 ++
      originalWitnessWindow339To363 ++
      originalWitnessWindow363To387 ++
      originalWitnessWindow387To411 ++
      originalWitnessWindow411To435 ++
      originalWitnessWindow435To459 ++
      originalWitnessWindow459To483 ++
      originalWitnessWindow483To495 := by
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
      originalWitnessesChecked315To339,
      originalWitnessesChecked339To363,
      originalWitnessesChecked363To387,
      originalWitnessesChecked387To411,
      originalWitnessesChecked411To435,
      originalWitnessesChecked435To459,
      originalWitnessesChecked459To483,
      originalWitnessesChecked483To495, Bool.and_self]

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 40
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial136
