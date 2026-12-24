module

public import R865MarkedCore152Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 14, 17, 18, 29, 36], [2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 27, 30, 31, 32, 33, 35, 37, 59, 62, 63, 64, 66, 67, 70, 71, 73, 75, 77, 87, 89, 105, 107, 108, 109, 110, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 128, 0, 137438953984, 1180591620717411304448, 12604314349114354576052, 0, 10076533950263842578980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 10076533950263842570240, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 1328165573307087716352, 0, 0, 1180591620717411303424, 12604314349114354565120, 0, 10076533950263842570240, 0, 3538995770233848323338210386269581984419032, 0, 2831197147910728828002760143217272916296776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916229258034021179784816064724992, 0, 2787641002024181720393566105351144578482176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11299127566098309076476774223355838480, 0, 23927564257619948632539051296802471968, 2831197147910728826642718596150815094734912, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682360016812113920, 0, 23926103924128485712268527094709878784, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 3538995770233848321638158452436509707468880, 0, 2831197147910728826642718596150815094734912, 0, 0, 0, 3484550587916229258034021179784816064724992, 0, 2787641002024181720393566105351144578482176, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 14, 18, 26, 29, 30], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 34, 39, 41, 59, 62, 63, 64, 66, 71, 73, 74, 75, 77, 78, 80, 99, 101, 102, 104, 105, 107, 108, 109, 110, 111, 119, 121, 122, 123, 124, 125], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 64, 0, 0, 0, 0, 2048, 0, 8192, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 47852207848256971424537054189419757568, 10633823966279326983230456486537723904, 21267647932558653966460912973075447808, 42535295865117307932921825946150895616, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 0, 0, 0, 0, 2361183241434822606848, 0, 9444732965739290427392, 20282409622541136355425832140800, 28522140226447544372450660730888, 0, 22817712183048365596913914888200, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395610539378383781888, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 11299127566098309076476774223355838480, 0, 23927564257619948632539051296802471968, 47855128515239897265078102593604943936, 10634473003386643836684022798578876432, 21268946006773287673368045597157752864, 42537892013546575346736091194315505728, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682360016812113920, 0, 23926103924128485712268527094709878784, 47852207848256971424537054189419757568, 10633823966279326983230456486537723904, 21267647932558653966460912973075447808, 42535295865117307932921825946150895616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[18, 20, 21, 27, 29, 34], [1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 29, 30, 32, 33, 39, 40, 59, 62, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 90, 91, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 119, 121, 123, 124, 133, 135, 136, 138], #[0, 9751157882079742016150853642, 4, 17189413997645508578541578, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 0, 0, 0, 0, 2048, 8667695895181993572663580672, 9444877083126423101440, 137515311981164068715122688, 32768, 0, 0, 186922686907253794627097867854282752, 16924961474604808446574592, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467659366400, 134217728, 0, 9748777809372375714963128320, 23926103924128485712268527094709878784, 0, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 0, 0, 0, 0, 8665580274997667971607822336, 8665580274997667971607822336, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11811284579844805142532, 0, 0, 9449488839514668670980, 0, 0, 0, 0, 0, 0, 0, 0, 11806096353908028876800, 0, 9444877083126423101440, 0, 264452523040700131966986, 9751157882079741466260819978, 17189413997645508578508810, 2115620184325601055756288, 8667695895181993022907764736, 137515311981164068706734080, 16924961474604808446541824, 0, 16924961474604808446541824, 135399691796838467650977792, 0, 135399691796838467650977792, 9748777809372375165073096704, 9748777809372375165073096704, 0, 8665580274997667421852008448, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 686009727213422690351924627601803868897344, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 88269046595092069685018437597790208, 0, 186922686907253794627097867854020608, 609786474021335853195681492792894599200768, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 35224541888300270631950887110314033152, 0, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 0, 0, 0, 686009638944376095259854942583366271107136, 0, 686009638944376095259854942583366271107136, 609786385752289258103611807774457001410560, 0, 609786385752289258103611807774457001410560, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness013
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[14, 18, 20, 27], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 59, 62, 63, 64, 66, 71, 73, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 0, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 0, 0, 0, 0, 2048, 0, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 110503375699149698076559368, 0, 88402700559319758468038664, 98225222843688620520392704, 0, 78580178274950896423026688, 108803323765316625799610368, 0, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377054714088423476, 0, 188383020398716714897622069946875940, 0, 251177360531622286530162759929167920, 167451573687748191020108506619445280, 0, 275191733502345864312116305452105728, 0, 186922686907253794627097867854282752, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness014
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 14).take 1

theorem originalWitnessesChecked014To015 :
    (originalWitnessWindow014To015).all originalWitnessChecker = true :=
  OriginalBitwiseWitness014.archivedCoordinatePassed

#print axioms originalWitnessesChecked014To015

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[14, 18, 22, 29], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 39, 42, 59, 62, 63, 64, 66, 71, 73, 75, 77, 78, 80, 87, 89, 90, 92, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 0, 0, 0, 0, 2048, 0, 9444732965739290435584, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 5570730176784215637240053760, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 0, 0, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 6965112772914102068668549128, 0, 5572090218331282095061614600, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996391600128, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709015825520158310452, 0, 23927564257619948632539051296802471972, 0, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887111521992704, 0, 23926103924128485712268527094709878784, 0, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[15]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness015
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 15).take 1

theorem originalWitnessesChecked015To016 :
    (originalWitnessWindow015To016).all originalWitnessChecker = true :=
  OriginalBitwiseWitness015.archivedCoordinatePassed

#print axioms originalWitnessesChecked015To016

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 14, 18, 26, 29, 36], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 39, 41, 59, 62, 63, 64, 66, 71, 73, 74, 75, 77, 78, 80, 87, 89, 99, 101, 102, 104, 105, 107, 108, 109, 110, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 0, 0, 0, 0, 2048, 0, 8192, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 9449344651757717815296, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 0, 0, 0, 0, 2361183241434822606848, 0, 9444732965739290427392, 20282409622541136355425832140800, 1700051933833072276949000, 0, 1360041547066457821560840, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 3484539289478265086249101497424764892872704, 0, 2787641002024181720393566105351144578482176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395034078626080358400, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 11299127566098309076476774223355838480, 0, 23927564257619948632539051296802471968, 2831197147910728826642718596150815094734912, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682360016812113920, 0, 23926103924128485712268527094709878784, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 3538984471106282223329081975662251991892032, 0, 2831197147910728826642718596150815094734912, 0, 0, 0, 3484539289478265086249101497424764892872704, 0, 2787641002024181720393566105351144578482176, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[16]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness016
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[3, 6, 16, 25], [1, 2, 7, 8, 9, 11, 12, 13, 27, 29, 30, 35, 36, 39, 41, 59, 61, 62, 67, 69, 71, 72, 75, 76, 78, 79, 99, 100, 102, 103], #[0, 2, 4, 0, 0, 0, 0, 128, 68719476992, 590295810358705652224, 0, 2048, 10141205411011111502157858213888, 2199023263744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 2200096997376, 0, 0, 0, 0, 103079215104, 68719476736, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 11408855406778736939349187756032, 594907496377133039616, 0, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 15211808116516667253236787320832, 10141205411011111502157858213888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 14, 16, 29], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 35, 38, 59, 62, 63, 64, 66, 67, 69, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 0, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 128, 0, 590295810358705652224, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 277025390592, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709015825520158310452, 0, 23927564257619948632539051296802471972, 0, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887111521992704, 0, 23926103924128485712268527094709878784, 0, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[10, 14, 16, 31], [2, 3, 4, 5, 6, 7, 9, 10, 43, 46, 47, 48, 49, 51, 54, 59, 62, 63, 64, 66, 67, 69, 105, 107, 109, 110, 126, 128, 130, 131], #[0, 0, 4, 8, 16, 2722260233441722341413904555028181418016, 73786976294838206528, 128, 0, 590295810358705652224, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 3062541302288446171170372100204611502080, 18155135997837312, 4083388403051261561560496133606148669440, 2722258935367507707706997422404099112960, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4508743511637852627966779410469332451380, 0, 3062542762621937634090642624406704095268, 0, 4083390350162583512120856832542272127024, 2722260233441722341413904555028181418016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4508741361702434640889714472060696133632, 0, 3062541302288446171170372100204611502080, 0, 4083388403051261561560496133606148669440, 2722258935367507707706997422404099112960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[10, 15, 26, 37], [1, 3, 7, 8, 10, 11, 14, 43, 45, 47, 51, 54, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 80, 93, 94, 99, 101, 102, 104, 105, 106, 126, 127, 133, 134, 142, 143], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 18014398509483008, 28522140226447544372450660730888, 0, 0, 22817712183048365596913914888200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 11150542740448950303365247990480260521000960, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 28522138526395610539378383781888, 0, 0, 22817710823006818530456093327360, 340010386766614455388160, 11172150670748429896475193051550222341115904, 22817712183039142224877060112384, 28522140226437744539661502531584, 0, 22817712183039142224877060112384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16725558898898234751200274454712040397209600, 11150372599265489834133516303141360264806400, 0, 0, 0, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 16758481218019530006182297130868571310659586, 11172320812013020004121531420584911602454530, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16725814110673425455047871985711594688479232, 11150542740448950303365247990480260521000960, 0, 0, 0, 0, 0, 16758226006122644844712789577325333511673856, 11172150670748429896475193051550222341115904, 0, 0, 0, 0, 0, 0, 0, 16725558898898234751200274454712040397209600, 11150372599265489834133516303141360264806400, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 14, 16, 26, 27, 34], [2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 18, 19, 20, 21, 23, 25, 59, 62, 63, 64, 66, 67, 69, 71, 74, 75, 77, 78, 80, 81, 83, 99, 101, 102, 104, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 133, 135, 136, 138], #[0, 0, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 12604314349114354576052, 0, 10076533950263842578980, 0, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 0, 262144, 348449517572414888136743864459167003049984, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 10076533950263842570240, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 12604314349114354565120, 0, 10076533950263842570240, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 1700051933833072276949000, 0, 1360041547066457821560840, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 435561803504175156544032517025024818282496, 0, 348449517572414888136743864459167003049984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395034078626080358400, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 88958648521616226479432644141547536, 0, 188383020398716714897622069946875936, 392005663458961994385896355258837519302720, 251177360531622286530162759929167920, 167451573687748191020108506619445280, 0, 88269046595092069685018437597822976, 0, 186922686907253794627097867854282752, 348449517572414888136743864459167003049984, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490006985132192293624012995262511917301824, 0, 392005663458961994385896355258837519302720, 435561803504175156544032517025024818282496, 0, 348449517572414888136743864459167003049984, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 13, 26, 28], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 59, 62, 63, 64, 65, 71, 74, 75, 77, 78, 80, 99, 101, 102, 104, 105, 108, 109, 111, 112, 115, 116, 118], #[0, 0, 4, 8, 16, 36893488147419103264, 334903147375496382040217013238890560, 0, 0, 0, 0, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 0, 33816576, 373845373814507589254195735708565504, 415383748682786210282439706342850560, 0, 332306998946228968225951765074280448, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 41505174165846491136, 22817710823006818530456093327360, 55340232221128654848, 36893488147419103232, 0, 0, 0, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 28522140226447544372450660730888, 0, 22817712183048365596913914888200, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395610539378383781888, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 465724689319049656274676784035299416, 0, 0, 376766040797433429795244139893751880, 418628934219370477550271266548613200, 0, 334903147375496382040217013238890560, 462114420409599658939214173306388480, 0, 0, 373845373814507589254195735708565504, 415383748682786210282439706342850560, 0, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[22]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness022
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 22).take 1

theorem originalWitnessesChecked022To023 :
    (originalWitnessWindow022To023).all originalWitnessChecker = true :=
  OriginalBitwiseWitness022.archivedCoordinatePassed

#print axioms originalWitnessesChecked022To023

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 14, 16, 24, 25, 27, 34], [1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 25, 43, 47, 55, 58, 59, 61, 62, 63, 64, 66, 67, 69, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 93, 95, 96, 98, 99, 100, 102, 103, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 133, 135, 136, 138], #[0, 39930996322696399496786477086734, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 12604314349114354576052, 0, 10076533950263842578980, 0, 2048, 35494218957428356189031084619776, 33562624, 20604352612933898412570225688576, 32768, 0, 0, 262144, 348449517572414888136743864459167003049984, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28974870856635351265743288715272, 0, 0, 0, 23179896687198639956136389263368, 0, 0, 0, 0, 0, 0, 0, 25755440763806153744931176335360, 0, 0, 20604352612933898412570225688576, 576460752303423488, 0, 39930993942623692130485289353216, 10076533950263842570240, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 12604314349114354565120, 0, 10076533950263842570240, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 0, 1700051933833072276949000, 39930996322688905507006532581384, 88402700559319758468038664, 25353013536972511721133935970304, 35494218957428356189031084619776, 20604352612933898412570225688576, 435561803504175156544032517025024818282496, 0, 348449517572414888136743864459167003049984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28974870856634774796194758019080, 0, 23179896687198639956136389263368, 25755440763806153744931176335360, 0, 20604352612933898412570225688576, 39930993942616198140705344847872, 39930993942616198140705344847872, 0, 35494216841808171863430028853248, 35494216841808171863430028853248, 0, 88958648521616226479432644141547536, 0, 188383020398716714897622069946875936, 392005663458961994385896355258837519302720, 251177360531622286530162759929167920, 167451573687748191020108506619445280, 0, 88269046595092069685018437597822976, 0, 186922686907253794627097867854282752, 348449517572414888136743864459167003049984, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490006985132192293624012995262511917301824, 0, 392005663458961994385896355258837519302720, 435561803504175156544032517025024818282496, 0, 348449517572414888136743864459167003049984, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[23]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness023
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 23).take 1

theorem originalWitnessesChecked023To024 :
    (originalWitnessWindow023To024).all originalWitnessChecker = true :=
  OriginalBitwiseWitness023.archivedCoordinatePassed

#print axioms originalWitnessesChecked023To024

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness024
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[11, 22, 29, 32], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 39, 42, 43, 46, 47, 48, 50, 55, 57, 75, 77, 78, 80, 87, 89, 90, 92, 105, 107, 108, 109, 110, 111, 119, 121, 123, 124, 126, 129, 130, 132], #[0, 0, 4, 264452523040700131966986, 689601926524156794414206543724560, 23927564257619948632539051295728730144, 39108822574408714696417822543306929523916864, 0, 0, 0, 0, 2048, 0, 144115188075864064, 8667695895181993022907764736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 9748777809372375165073096704, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 8665580274997667971607822336, 0, 0, 8665580274997667421852008448, 8796093022208, 0, 0, 144185556820033536, 39032599321216697183903779389969336465620992, 39034045521276041847731298750861080245829632, 0, 39032599321216627859261579408498020254220288, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9751157882079742016150853642, 0, 9751157882079741466260819978, 8667695895181993572663580672, 0, 8667695895181993022907764736, 0, 0, 0, 0, 0, 0, 9748777809372375714963128320, 0, 9748777809372375165073096704, 8665580274997667971607822336, 0, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539051295728730144, 39108822574408714696417822543306929523916864, 689601926524156794414206543724560, 23927564257619948632539051295728730144, 39108822574408714696417822543306929523916864, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631950887110314033152, 0, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 39034045521276041847731298750861080245829632, 0, 0, 39032599321216627859261579408498020254220288, 39034045521276041847731298750861080245829632, 0, 39032599321216627859261579408498020254220288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[24]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness024
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 24).take 1

theorem originalWitnessesChecked024To025 :
    (originalWitnessWindow024To025).all originalWitnessChecker = true :=
  OriginalBitwiseWitness024.archivedCoordinatePassed

#print axioms originalWitnessesChecked024To025

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness025
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[11, 20, 27, 38], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 46, 47, 55, 57, 75, 77, 78, 80, 81, 83, 84, 86, 93, 95, 105, 107, 108, 109, 110, 112, 114, 116, 117, 126, 129, 133, 135, 142, 144], #[0, 0, 4, 264452523040700131966986, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 0, 0, 0, 0, 2048, 0, 144115188075864064, 137515311981164068706734080, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276097519616, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 39032599321216697183903779389969336465620992, 0, 0, 0, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 137515311981164068706734080, 0, 137515311981164068706734080, 152324653271443276097519616, 0, 152324653271443276097519616, 135399691796838467650977792, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 39032599321216697183903779389969336465620992, 0, 39032599321216697183903779389969336465620992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622069946613792, 39108822574408714696417822543306929523916864, 277341668920332941377054714088128560, 188383020398716714897622069946613792, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 39034045521276041847731298750861080245829632, 0, 0, 39032599321216627859261579408498020254220288, 0, 0, 0, 39108822574408714696417822543306929523916864, 0, 39108822574408714696417822543306929523916864, 0, 0, 0, 0, 0, 0, 39032599321216627859261579408498020254220288, 0, 39032599321216627859261579408498020254220288]⟩

theorem originalAddress : certificate.witnesses[25]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness025
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 25).take 1

theorem originalWitnessesChecked025To026 :
    (originalWitnessWindow025To026).all originalWitnessChecker = true :=
  OriginalBitwiseWitness025.archivedCoordinatePassed

#print axioms originalWitnessesChecked025To026

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness026
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[11, 20, 27, 37], [1, 2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 45, 46, 55, 57, 75, 76, 77, 78, 80, 81, 83, 84, 86, 93, 94, 105, 106, 107, 109, 110, 112, 114, 116, 117, 126, 127, 133, 134, 142, 143], #[0, 39110268775157799936318351184605008495640666, 4, 154704725978809577293666314, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 0, 0, 0, 0, 2048, 0, 144115188075864064, 137515311981164068715124736, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276105940992, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467659366400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 39034045521276111172373498732341192550252544, 144185556820033536, 0, 0, 0, 0, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 39108822574408784021324475047818945867284554, 154704725978809577285242890, 137515311981164068706734080, 0, 137515311981164068706734080, 152324653271443276097519616, 0, 152324653271443276097519616, 135399691796838467650977792, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 39032599321216697183903779389969336465620992, 39032599321216697183903779389969336465620992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 39110268775157730611411698680084196059250768, 188383020398716714897622069946613792, 0, 277341668920332941377054714088128560, 188383020398716714897622069946613792, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 39034045521276041847731298750861080245829632, 39034045521276041847731298750861080245829632, 0, 0, 0, 0, 0, 39108822574408714696417822543306929523916864, 39108822574408714696417822543306929523916864, 0, 0, 0, 0, 0, 0, 0, 39032599321216627859261579408498020254220288, 39032599321216627859261579408498020254220288, 0]⟩

theorem originalAddress : certificate.witnesses[26]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness026
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 26).take 1

theorem originalWitnessesChecked026To027 :
    (originalWitnessWindow026To027).all originalWitnessChecker = true :=
  OriginalBitwiseWitness026.archivedCoordinatePassed

#print axioms originalWitnessesChecked026To027

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness027
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 8, 14, 16, 24, 27, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 20, 21, 23, 25, 43, 45, 47, 51, 52, 55, 58, 59, 62, 63, 64, 66, 67, 69, 75, 76, 77, 78, 80, 81, 82, 93, 95, 96, 98, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 133, 134, 136, 137], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 128, 4503599627370752, 590295810358705652224, 0, 2048, 0, 33562624, 316913858983165195379502235648, 32768, 0, 174224582248114253884232562192708289036288, 262144, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 356526731314477890284587843584, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455388160, 196002643346460599156254053540577706774528, 356528091356024816004921049088, 396142323728920465427358828544, 0, 316913858983165195379502235648, 261336857795280805221865957697573445697536, 174224571863520536814577305131715630465024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 396140812571645947140890427392, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 196002653812183953960495218764130459713536, 188383020398716714897622069946875904, 0, 251177360531622286530162759929167872, 167451573687748191020108506619445248, 0, 5192296858534827628530496329252864, 174224582248114253884232562192708289036288, 186922686907253794627097867854282752, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 294003965019690897714349920011023193997312, 196002643346460598476233280007348795998208, 0, 261336857795280805221865957697573445697536, 174224571863520536814577305131715630465024, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[27]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness027
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 27).take 1

theorem originalWitnessesChecked027To028 :
    (originalWitnessWindow027To028).all originalWitnessChecker = true :=
  OriginalBitwiseWitness027.archivedCoordinatePassed

#print axioms originalWitnessesChecked027To028

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness028
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[10, 15, 18, 20, 27, 37], [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 45, 47, 51, 54, 59, 61, 62, 67, 68, 71, 73, 75, 76, 77, 78, 80, 81, 83, 84, 86, 93, 94, 105, 106, 107, 109, 110, 112, 114, 116, 117, 126, 127, 133, 134, 142, 143], #[0, 2, 4, 8, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 128, 295147905179352826112, 0, 18014398509483008, 2048, 0, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 11150542740448791847040219389747479395172352, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 37778931862957161709568, 11172150670748271439545701541010126627930112, 88402700559319758400389120, 98225222843688620444876800, 0, 78580178274950896355901440, 108803323765316625723555840, 0, 87042659012253300578844672, 96714065569170333976494080, 0, 77371252455336267181195264, 0, 0, 0, 0, 0, 0, 16725558898897997066712731553612868708466688, 11150372599265331377808487702408579138977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 11172320812012841740075853480199318807773184, 188383020398716714897622069944516608, 0, 277341668920332941377054714084982784, 188383020398716714897622069944516608, 0, 275191733502345864312116305448665088, 0, 186922686907253794627097867851923456, 0, 275191733502345864312116305448665088, 186922686907253794627097867851923456, 0, 0, 0, 0, 0, 0, 0, 0, 16725814110673158059999386235441844955643904, 11150542740448772039999590823627896637095936, 0, 0, 0, 0, 0, 16758226006122377448644272666799720877785088, 11172150670748251632429515111199813918523392, 0, 0, 0, 0, 0, 0, 0, 16725558898897967356151788704486271129485312, 11150372599265311570767859136324180752990208, 0]⟩

theorem originalAddress : certificate.witnesses[28]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness028
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 28).take 1

theorem originalWitnessesChecked028To029 :
    (originalWitnessWindow028To029).all originalWitnessChecker = true :=
  OriginalBitwiseWitness028.archivedCoordinatePassed

#print axioms originalWitnessesChecked028To029

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness029
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 20, 24, 27, 31, 38], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 39, 41, 43, 46, 47, 48, 49, 55, 58, 75, 77, 78, 80, 81, 83, 84, 86, 93, 95, 96, 98, 105, 107, 108, 109, 110, 112, 114, 116, 117, 126, 128, 129, 130, 131, 133, 135, 142, 144], #[0, 0, 4, 264452523040700131966986, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 0, 0, 0, 0, 2048, 0, 9444877083126423101440, 2115620184325601055756288, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276097519616, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 11811284579844805142532, 0, 0, 9449488839514668670980, 0, 0, 0, 0, 0, 0, 0, 0, 11806096353908028876800, 0, 9444877083126423101440, 0, 8796093022208, 0, 0, 3062541302288446171170372100204611502080, 69324642199981471316211400704, 4508741361702434640889714463264603111424, 3062541302288446171170372100204611502080, 0, 0, 0, 0, 0, 554597137600246679922016256000, 0, 0, 554597137600210651124997292032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 0, 264452523040700131966986, 2115620184325601055756288, 0, 2115620184325601055756288, 152324653271443276097519616, 0, 152324653271443276097519616, 135399691796838467650977792, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 69324642199981471316211400704, 0, 69324642199981471316211400704, 554597137600210651124997292032, 0, 554597137600210651124997292032, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 39108822574408714696417822543306929523916864, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 1446200059413988469719342363059991609344, 0, 3062541302288446171170372029835867324416, 39032599321216627859261579408498020254220288, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 39108822574408714696417822543306929523916864, 0, 39108822574408714696417822543306929523916864, 0, 0, 0, 0, 0, 0, 39032599321216627859261579408498020254220288, 0, 39032599321216627859261579408498020254220288]⟩

theorem originalAddress : certificate.witnesses[29]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness029
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 29).take 1

theorem originalWitnessesChecked029To030 :
    (originalWitnessWindow029To030).all originalWitnessChecker = true :=
  OriginalBitwiseWitness029.archivedCoordinatePassed

#print axioms originalWitnessesChecked029To030

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness030
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 20, 27, 30], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 34, 39, 41, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 122, 123, 125], #[0, 0, 4, 264452523040700131966986, 689601926524156794414206543724560, 188383020398716714897622069946613792, 4954560446806504691254478947811985901748288, 0, 0, 0, 0, 2048, 0, 2199023263744, 137515311981164068706734080, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276097519616, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 134217728, 0, 0, 2200096997376, 4878337193614418937295770187710819853139968, 4878348492052382025883155495363093309947904, 0, 4878337193614417854098235813003076632051712, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154704725978809577293666314, 0, 154704725978809577285242890, 137515311981164068715124736, 0, 137515311981164068706734080, 152324653271443276105940992, 0, 152324653271443276097519616, 135399691796838467659366400, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622069946613792, 4954560446806504691254478947811985901748288, 689601926524156794414206543724560, 188383020398716714897622069946613792, 4954560446806504691254478947811985901748288, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 4878348492052382025883155495363093309947904, 0, 0, 4878337193614417854098235813003076632051712, 4878348492052382025883155495363093309947904, 0, 4878337193614417854098235813003076632051712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[30]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness030
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 30).take 1

theorem originalWitnessesChecked030To031 :
    (originalWitnessWindow030To031).all originalWitnessChecker = true :=
  OriginalBitwiseWitness030.archivedCoordinatePassed

#print axioms originalWitnessesChecked030To031

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness031
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 8, 24, 35], [1, 3, 7, 8, 10, 11, 14, 27, 29, 31, 35, 38, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 105, 106, 119, 120, 133, 134, 139, 140], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 274877907968, 27937947963145334531450040195025619965200472, 0, 0, 22350426427022103668218567532464446166286408, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 22306870281135556560609373494598317828472832, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 27883502780827715466145850988540854045507584, 0, 0, 22306870281135556560609373494598317828472832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 1415575975700232217383227118058951990579200, 22350426427022103668218567531197808771088384, 27937947963145334531450040193468711500269568, 0, 22350426427022103668218567531197808771088384, 0, 0, 0, 0, 0, 0, 2090696856204243774940415531931451363688448, 1393797904136162516626943687954300909125632, 0, 0, 0, 0, 27883502780827715466145850986983945580576768, 0, 22306870281135556560609373493331680433274880, 27883502780827715466145850986983945580576768, 0, 22306870281135556560609373493331680433274880, 0, 0, 0, 0, 0, 0, 2123363963550348326074840677088428656957442, 1415575975700232217383227118058952527450114, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2090696856204243774940415531931452034777088, 1393797904136162516626943687954301445996544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2123363963550348326074840677088427985868800, 1415575975700232217383227118058951990579200, 0, 0, 0, 0, 2090696856204243774940415531931451363688448, 1393797904136162516626943687954300909125632, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[31]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness031
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 31).take 1

theorem originalWitnessesChecked031To032 :
    (originalWitnessWindow031To032).all originalWitnessChecker = true :=
  OriginalBitwiseWitness031.archivedCoordinatePassed

#print axioms originalWitnessesChecked031To032

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness032
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[11, 20, 27, 32], [2, 3, 4, 5, 6, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 43, 46, 47, 48, 50, 55, 57, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 126, 129, 130, 132], #[0, 0, 4, 264452523040700131966986, 689601926524156794414206543724560, 188383020398716714897622069946613792, 39108822574408714696417822543306929523916864, 0, 0, 0, 0, 2048, 0, 144115188075864064, 137515311981164068706734080, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276097519616, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 144185556820033536, 39032599321216697183903779389969336465620992, 39034045521276041847731298750861080245829632, 0, 39032599321216627859261579408498020254220288, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 154704725978809577293666314, 0, 154704725978809577285242890, 137515311981164068715124736, 0, 137515311981164068706734080, 152324653271443276105940992, 0, 152324653271443276097519616, 135399691796838467659366400, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622069946613792, 39108822574408714696417822543306929523916864, 689601926524156794414206543724560, 188383020398716714897622069946613792, 39108822574408714696417822543306929523916864, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 0, 0, 0, 0, 0, 0, 0, 39034045521276041847731298750861080245829632, 0, 0, 39032599321216627859261579408498020254220288, 39034045521276041847731298750861080245829632, 0, 39032599321216627859261579408498020254220288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[32]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 145) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 145).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness032
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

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
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 32).take 1

theorem originalWitnessesChecked032To033 :
    (originalWitnessWindow032To033).all originalWitnessChecker = true :=
  OriginalBitwiseWitness032.archivedCoordinatePassed

#print axioms originalWitnessesChecked032To033

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152
