module

public import R865MarkedCore152Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[13, 17, 18, 20, 27, 28], [2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 26, 59, 62, 63, 64, 65, 67, 70, 71, 73, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118], #[0, 0, 4, 8, 16, 32, 334903147375496382040217013238890560, 28522140227867943666126296206552, 0, 0, 22817712184302744193926164399176, 2048, 0, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 524288, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 22817710824261197127468342837248, 55340232221128654848, 36893488147419103232, 0, 28522138527816009833054019256320, 0, 0, 22817710824261197127468342837248, 11805916207174113034240, 0, 9444732965739290427392, 0, 110503375699149698076559368, 0, 88402700559319758468038664, 98225222843688620520392704, 0, 78580178274950896423026688, 108803323765316625799610368, 0, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432644141547536, 0, 188383020398716714897622069946875936, 376766040797433429795244139893751872, 83725786843874095510054253309722640, 167451573687748191020108506619445280, 334903147375496382040217013238890560, 88269046595092069685018437597822976, 0, 186922686907253794627097867854282752, 373845373814507589254195735708565504, 83076749736557242056487941268570112, 166153499473114484112975882537140224, 332306998946228968225951765074280448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055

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
    ((certificate.witnesses.toList.drop 55).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 55).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness055

def originalWitnessWindow055To056 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 15, 17, 18, 21, 22], [1, 2, 3, 7, 8, 10, 11, 12, 13, 14, 27, 29, 31, 35, 38, 39, 40, 42, 59, 61, 62, 63, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 80, 87, 88, 89, 90, 91, 92], #[0, 2, 39930996322696399496786477086734, 8, 0, 0, 0, 128, 295147905179352826112, 0, 1024, 340010386766614455388160, 1415574646391106794052747532556102705090560, 39930996322679682134969677805568, 2831149292782213588105495065114404433444864, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 0, 2147483648, 0, 0, 0, 309237645312, 0, 0, 274877906944, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 0, 2787593149816333463422141568296680280817664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 39930993942623692130485289353216, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 39930993942606974768668490072064, 0, 39930993942606974768668490072064, 0, 707787987850116108691613559029476129507328, 1415575975700232217383227118058952527450112, 2831154610018715281427413407125803722883072, 707787323195553397026373766278051352545280, 1415574646391106794052747532556102705090560, 2831149292782213588105495065114404433444864, 0, 0, 0, 0, 0, 0, 696898952068081258313471843977150588780544, 1393797904136162516626943687954301445996544, 2787598466728316603085633183524923549679616, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[56]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness056
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness056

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
    ((certificate.witnesses.toList.drop 56).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 56).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness056

def originalWitnessWindow056To057 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 56).take 1

theorem originalWitnessesChecked056To057 :
    (originalWitnessWindow056To057).all originalWitnessChecker = true :=
  OriginalBitwiseWitness056.archivedCoordinatePassed

#print axioms originalWitnessesChecked056To057

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 16, 26], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 38, 39, 41, 59, 62, 63, 67, 69, 71, 74, 75, 77, 78, 80, 99, 101, 102, 104], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 590295810358705652224, 274877907968, 2048, 0, 2199023263744, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 22817710823006818530456093327360, 0, 0, 0, 737869762948382064640, 0, 590295810358705651712, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 28522140226447544372450660730888, 0, 22817712183048365596913914888200, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138526395610539378383781888, 0, 22817710823006818530456093327360, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[57]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness057
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness057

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
    ((certificate.witnesses.toList.drop 57).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 57).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness057

def originalWitnessWindow057To058 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 57).take 1

theorem originalWitnessesChecked057To058 :
    (originalWitnessWindow057To058).all originalWitnessChecker = true :=
  OriginalBitwiseWitness057.archivedCoordinatePassed

#print axioms originalWitnessesChecked057To058

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 20, 27, 29, 34], [2, 3, 4, 5, 7, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 33, 35, 38, 39, 41, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 119, 121, 123, 124, 133, 135, 136, 138], #[0, 0, 4, 264452523040700131966986, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 4954571745934080540721437504328603231346138, 0, 0, 4954560446806514442412361027553795759953226, 2048, 0, 2199023263744, 137515311981164068706734080, 32768, 0, 0, 186922686907253794627097867854282752, 16924961474604808446541824, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 134217728, 0, 0, 1073741824, 4878337193614427602876045185378585302532096, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 4878348492052391774660964867739186230198272, 0, 0, 4878337193614427602876045185378585302532096, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17189413997645508578541578, 0, 17189413997645508578508810, 137515311981164068715122688, 0, 137515311981164068706734080, 16924961474604808446574592, 0, 16924961474604808446541824, 135399691796838467659366400, 0, 135399691796838467650977792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 686009638944376095259854942583366271107136, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 88269046595092069685018437597790208, 0, 186922686907253794627097867854020608, 609786385752289258103611807774457001410560, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 35224541888300270631950887110314033152, 0, 23926103924128485712268527093636136960, 0, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 0, 0, 0, 686009727213422690351924627601803868897344, 0, 686009638944376095259854942583366271107136, 609786474021335853195681492792894599200768, 0, 609786385752289258103611807774457001410560, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[58]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness058
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness058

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
    ((certificate.witnesses.toList.drop 58).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 58).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness058

def originalWitnessWindow058To059 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 58).take 1

theorem originalWitnessesChecked058To059 :
    (originalWitnessWindow058To059).all originalWitnessChecker = true :=
  OriginalBitwiseWitness058.archivedCoordinatePassed

#print axioms originalWitnessesChecked058To059

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 5, 15, 17, 25, 29, 33, 36], [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 17, 18, 23, 25, 27, 30, 31, 32, 33, 35, 38, 59, 61, 63, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 82, 87, 89, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 119, 121, 122, 123, 124, 133, 134, 135, 136, 137, 139, 141], #[0, 2, 4, 8, 35226691823718257709015825520158310452, 23927564257619948632539051296802471972, 0, 128, 295147905179352826112, 0, 1024, 2048, 10141205411011111502157858213888, 33562624, 0, 32768, 0, 174224582248114215198606334524574681661440, 33816576, 0, 0, 0, 0, 41943040, 0, 33554432, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 2147483648, 35224541888300270631950887111521992704, 23926103924128485712268527094709878784, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 15211807209822302542264906285056, 10141204806548201694843270856704, 0, 0, 37778931862957161709568, 75557863725914323419136, 2831149292782208635136412103974277615714304, 15211808109433117528932319494144, 10141205406288745019288212996096, 0, 261336857795280747193426616195373034635264, 174224571863520498128951077463582023090176, 0, 0, 0, 0, 3484491437270410639577480533463978297262080, 0, 2787593149816328511661984426771182637809664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283103081096920205493272576, 11408855402054064613470328848384, 0, 15211807202738752817960438464512, 10141204801825835211973625643008, 0, 40564819207303340847894502572032, 196002653812183910439165712637480153382912, 23927564257619948632539051287138795520, 2831154610018709709337195075843708661268480, 35226691823718257709015825506065448960, 23927564257619948632539051287138795520, 0, 261336873372171315544354584099086974058496, 174224582248114210362903056066057982705664, 0, 0, 0, 0, 0, 664613997892457936451903530140172288, 0, 23926103924128485712268527085046202368, 2787598466728311032355456399309286309625856, 35224541888300270631950887097429131264, 23926103924128485712268527085046202368, 0, 0, 0, 0, 0, 0, 0, 0, 10889035741470030830827987437816582766592, 196002643346460554954903773880698489798656, 2831149292782208016015276733832311519313920, 261336857795280739939871698507597986398208, 174224571863520493293247799005065324265472, 0, 3484491437270409865864955980101306485309440, 0, 2787593149816327892691964784081045188247552, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[59]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness059
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness059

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
    ((certificate.witnesses.toList.drop 59).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 59).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness059

def originalWitnessWindow059To060 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 59).take 1

theorem originalWitnessesChecked059To060 :
    (originalWitnessWindow059To060).all originalWitnessChecker = true :=
  OriginalBitwiseWitness059.archivedCoordinatePassed

#print axioms originalWitnessesChecked059To060

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 5, 15, 26, 29, 33], [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 23, 25, 27, 30, 31, 32, 33, 35, 38, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 80, 81, 82, 99, 101, 102, 104, 105, 106, 107, 109, 110, 112, 113, 119, 121, 123, 124, 133, 134, 136, 137], #[0, 2, 4, 8, 35226691823718257709015825520158310452, 23927564257619948632539051296802471972, 0, 128, 295147905179352826112, 0, 274877907968, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 174224582248114215198606334524574681661440, 33816576, 0, 0, 0, 0, 41943040, 0, 33554432, 0, 134217728, 0, 0, 23926103924128485712268527094709878784, 277025390592, 35224541888300270631950887111521992704, 23926103924128485712268527094709878784, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 37778931862957161709568, 196002643346460559866164916065129512042496, 22817712164149676293398479241216, 25353013515721862548220532490240, 0, 20282410812577490038576425992192, 261336857795280747193426616195373034635264, 174224571863520498128951077463582023090176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28522138505135161533675822120960, 0, 22817710804108129226940657696768, 25353012004564588029934064107520, 0, 20282409603651670423947251286016, 40564819207303340847894502572032, 196002653812183910439165712637480153382912, 23927564257619948632539051287138795520, 0, 35226691823718257709015825506065448960, 23927564257619948632539051287138795520, 0, 261336873372171315544354584099086974058496, 174224582248114210362903056066057982705664, 0, 0, 0, 0, 0, 35224541888300270631950887097429131264, 0, 23926103924128485712268527085046202368, 0, 35224541888300270631950887097429131264, 23926103924128485712268527085046202368, 0, 0, 0, 0, 0, 0, 0, 0, 294003965019690832432355660821047734697984, 196002643346460554954903773880698489798656, 0, 261336857795280739939871698507597986398208, 174224571863520493293247799005065324265472, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[60]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness060
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness060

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
    ((certificate.witnesses.toList.drop 60).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 60).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness060

def originalWitnessWindow060To061 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 60).take 1

theorem originalWitnessesChecked060To061 :
    (originalWitnessWindow060To061).all originalWitnessChecker = true :=
  OriginalBitwiseWitness060.archivedCoordinatePassed

#print axioms originalWitnessesChecked060To061

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 14, 15, 25, 35, 36], [1, 3, 4, 6, 7, 8, 10, 11, 12, 27, 29, 31, 35, 38, 59, 61, 63, 64, 66, 67, 68, 71, 72, 75, 76, 77, 78, 79, 87, 88, 89, 99, 100, 102, 103, 105, 106, 108, 119, 120, 122, 133, 134, 135, 139, 140, 141], #[0, 2, 0, 8, 28522140227867943666126296206552, 0, 22817712184302744193926164399176, 128, 295147905179352826112, 0, 274877907968, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 0, 2147483648, 0, 0, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 22817710824261197127468342837248, 28522138527816009833054019256320, 0, 22817710824261197127468342837248, 442721857769029238784, 295147905179352825856, 0, 0, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 2831149292782213588105495065114404433444864, 17113284130195806944353327257600, 11408856086797204629568884838400, 0, 0, 0, 0, 0, 0, 0, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 707787987850116108691613559029476129507328, 1415575975700232217383227118058952527450112, 0, 2831154610018715281427413407125803722883072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696898952068081258313471843977150588780544, 1393797904136162516626943687954301445996544, 0, 2787598466728316603085633183524923549679616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 707787323195553397026373766278051352545280, 1415574646391106794052747532556102705090560, 2831149292782213588105495065114404433444864, 0, 0, 0, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[61]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness061
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness061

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
    ((certificate.witnesses.toList.drop 61).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 61).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness061

def originalWitnessWindow061To062 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 61).take 1

theorem originalWitnessesChecked061To062 :
    (originalWitnessWindow061To062).all originalWitnessChecker = true :=
  OriginalBitwiseWitness061.archivedCoordinatePassed

#print axioms originalWitnessesChecked061To062

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 5, 8, 30, 31, 38], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 30, 31, 32, 34, 35, 37, 38, 43, 45, 46, 47, 48, 49, 51, 52, 75, 77, 93, 95, 105, 107, 108, 109, 110, 111, 119, 122, 123, 125, 126, 128, 129, 130, 131, 133, 135, 142, 144], #[0, 34032083902924686, 4, 8, 689601926524156794414206543724560, 3062542762621937634090642554037959917600, 2831197147910723255912541811934902976774208, 128, 33776997205280640, 137438953984, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2147483648, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 34359738368, 0, 137438953472, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 34032083902922752, 3062541302288446171170372100204611502080, 22306870281135239647959316149017567500959744, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 33776997205278720, 33776997205278720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27937947963144938389126311274560192606371928, 0, 22350426427021786754359584367269066664050760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27883502780827319325333279342593713155080192, 0, 22306870281135239647959316149017567500959744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 3062542762621937634090642554037959917600, 43556145886547106249152490799670516252736, 689601926524156794414206543724560, 3062542762621937634090642554037959917600, 2831197147910723255912541811934902976774208, 0, 0, 0, 0, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 0, 2787641002024176149663389321135232460521472, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 1446200059413988469719342363059991609344, 0, 3062541302288446171170372029835867324416, 22306870281135200033878059016708033240629248, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 27937947963144888871335845199884877251477584, 0, 22350426427021747140127211507507703756881984, 0, 0, 0, 0, 0, 0, 27883502780827269807731707927233183608733696, 0, 22306870281135200033878059016708033240629248]⟩

theorem originalAddress : certificate.witnesses[62]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness062
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness062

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
    ((certificate.witnesses.toList.drop 62).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 62).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness062

def originalWitnessWindow062To063 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 62).take 1

theorem originalWitnessesChecked062To063 :
    (originalWitnessWindow062To063).all originalWitnessChecker = true :=
  OriginalBitwiseWitness062.archivedCoordinatePassed

#print axioms originalWitnessesChecked062To063

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[3, 10, 36, 37], [1, 3, 7, 8, 10, 27, 29, 31, 35, 36, 43, 45, 47, 51, 54, 75, 76, 77, 87, 89, 93, 94, 105, 106, 108, 119, 122, 126, 127, 133, 134, 135, 139, 141, 142, 143], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2787641002024181720393566105350869700575232, 0, 0, 0, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 11150542740448950303365247990480260521000960, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 11172320812013020004121531420549727230365696, 2831197147910728828002760143216978711035904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916229258034021179784483070541824, 0, 2787641002024181720393566105350850373222400, 0, 0, 0, 16725814110673425455047871985667614223368192, 11150542740448950303365247990445076148912128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 11172320812013020004121531420549727230365696, 0, 2831197147910728828002760143216978711035904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916229258034021179784483070541824, 0, 0, 2787641002024181720393566105350850373222400, 0, 0, 0, 16725814110673425455047871985667614223368192, 11150542740448950303365247990445076148912128, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 11172320812013020004121531420549727230365696, 2831197147910728828002760143216978711035904, 0, 0, 0, 3484550587916229258034021179784483070541824, 0, 2787641002024181720393566105350850373222400, 16725814110673425455047871985667614223368192, 11150542740448950303365247990445076148912128, 0]⟩

theorem originalAddress : certificate.witnesses[63]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness063
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness063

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
    ((certificate.witnesses.toList.drop 63).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 63).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness063

def originalWitnessWindow063To064 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 63).take 1

theorem originalWitnessesChecked063To064 :
    (originalWitnessWindow063To064).all originalWitnessChecker = true :=
  OriginalBitwiseWitness063.archivedCoordinatePassed

#print axioms originalWitnessesChecked063To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[3, 10, 30, 37], [1, 3, 4, 6, 7, 8, 10, 27, 29, 31, 32, 34, 35, 36, 43, 45, 47, 51, 54, 75, 76, 93, 94, 105, 106, 108, 109, 111, 119, 122, 123, 125, 126, 127, 133, 134, 142, 143], #[0, 2, 0, 8, 3538995770233848323338210386269272746772568, 0, 2831197147910728828002760143216998038388808, 128, 68719476992, 0, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2787641002024181720393566105350869700575232, 3484550587916229258034021179784506827079680, 0, 2787641002024181720393566105350869700575232, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 11150542740448950303365247990480260521000960, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16758481218019530006182297130868571310659586, 11172320812013020004121531420584911602454530, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16725814110673425455047871985711594688479232, 11150542740448950303365247990480260521000960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 11172320812013020004121531420549727230365696, 0, 2831197147910728828002760143216978711035904, 3538995770233848323338210386269248990234624, 0, 2831197147910728828002760143216978711035904, 0, 0, 0, 0, 0, 0, 0, 3484550587916229258034021179784483070541824, 0, 0, 2787641002024181720393566105350850373222400, 3484550587916229258034021179784483070541824, 0, 2787641002024181720393566105350850373222400, 16725814110673425455047871985667614223368192, 11150542740448950303365247990445076148912128, 0, 0, 0, 0, 0, 16758481218019530006182297130824590845548544, 11172320812013020004121531420549727230365696, 0, 0, 0, 0, 0, 0, 0, 16725814110673425455047871985667614223368192, 11150542740448950303365247990445076148912128, 0]⟩

theorem originalAddress : certificate.witnesses[64]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness064
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness064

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
    ((certificate.witnesses.toList.drop 64).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 64).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness064

def originalWitnessWindow064To065 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 64).take 1

theorem originalWitnessesChecked064To065 :
    (originalWitnessWindow064To065).all originalWitnessChecker = true :=
  OriginalBitwiseWitness064.archivedCoordinatePassed

#print axioms originalWitnessesChecked064To065

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[3, 10, 23, 30, 33, 38], [1, 3, 4, 6, 7, 8, 10, 11, 12, 15, 17, 27, 29, 31, 32, 34, 35, 36, 43, 45, 47, 51, 54, 55, 56, 75, 76, 77, 78, 79, 81, 82, 93, 94, 95, 96, 97, 105, 106, 108, 109, 111, 112, 113, 119, 122, 123, 125, 126, 129, 133, 134, 135, 136, 137, 142, 144], #[0, 2, 0, 8, 3538995770233848323338210386269272746772568, 0, 2831197147910728828002760143216998038388808, 128, 68719476992, 0, 18014398509483008, 16758481218019530006182297137623970751715714, 11172320812013020004121531425088511229825282, 0, 0, 19110514947613058445059229035037357257168898, 0, 12740343298408705630039486407671270525243394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2787641002024181720393566105350869700575232, 3484550587916229258034021179784506827079680, 0, 2787641002024181720393566105350869700575232, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 11150542740448950303365247994983860148371456, 0, 140737488355328, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 16725814110673425455047871992466994129534976, 11150542740448950303365247994983860148371456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5586160406006510002060765710283659708205056, 11172320812013020004121531420584911602454528, 22350426427022103668218567532464446166286336, 16758481218019530006182297137623970751715328, 11172320812013020004121531425088511229825024, 0, 19110514947613058445059226152733595068798976, 12740343298408705630039484101828260774547456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5575271370224475151682623995231334167478272, 11150542740448950303365247994983860148371456, 22306870281135556560609373494598317828472832, 16725814110673425455047871992466994129534976, 11150542740448950303365247994983860148371456, 0, 0, 0, 0, 0, 0, 0, 10889035782034850378141715052325540726784, 12740343298408705630039484101793076402458624, 0, 43556145886547107609194037866128337813504, 3538995770233848323338210386269248990234624, 0, 2831197147910728828002760143216978711035904, 19110514947613058445059226152689614603687936, 12740343298408705630039484101793076402458624, 0, 0, 0, 0, 0, 3484550587916229258034021179784483070541824, 0, 0, 2787641002024181720393566105350850373222400, 3484550587916229258034021179784483070541824, 0, 2787641002024181720393566105350850373222400, 27883502780827715466145850986983945580576768, 0, 0, 22306870281135556560609373493331680433274880, 0, 0, 0, 5586160406006510002060765710274863615182848, 12740343298408705630039484101793076402458624, 22350426427022103668218567531197808771088384, 19110514947613058445059226152689614603687936, 12740343298408705630039484101793076402458624, 0, 0, 0, 0, 27883502780827715466145850986983945580576768, 0, 22306870281135556560609373493331680433274880]⟩

theorem originalAddress : certificate.witnesses[65]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness065
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness065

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
    ((certificate.witnesses.toList.drop 65).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 65).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness065

def originalWitnessWindow065To066 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 65).take 1

theorem originalWitnessesChecked065To066 :
    (originalWitnessWindow065To066).all originalWitnessChecker = true :=
  OriginalBitwiseWitness065.archivedCoordinatePassed

#print axioms originalWitnessesChecked065To066

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 16, 17, 18, 20, 27, 29, 36], [2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 33, 35, 38, 59, 62, 63, 67, 69, 70, 71, 73, 75, 77, 78, 80, 81, 83, 84, 86, 87, 89, 105, 107, 108, 109, 110, 112, 114, 116, 117, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 0, 4, 8, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 128, 0, 590295810358705652224, 1024, 2048, 0, 9444732965739290435584, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 23926103924128485712268527094709878784, 2147483648, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 4611686018427387904, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 11805916207174113034240, 0, 9444732965739290427392, 0, 188894659314785808547848, 0, 151115727451828646838280, 98225222843688620512002048, 0, 78580178274950896423026688, 108803323765316625791188992, 0, 87042659012253300646477824, 96714065569170334043602944, 0, 77371252455336267248304128, 3484539289478258896548905070518167717019648, 0, 2787641002024176768633408963825372057567232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 2831197147910723255912541811934902976774208, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 11298437964171784919682360016677896192, 0, 23926103924128485712268527093636136960, 2787641002024176149663389321135232460521472, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 0, 0, 0, 3538984471106275259916360995392980856602688, 0, 2831197147910723255912541811934902976774208, 0, 0, 0, 3484539289478258122836380517155493757583360, 0, 2787641002024176149663389321135232460521472, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[66]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness066
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness066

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
    ((certificate.witnesses.toList.drop 66).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 66).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness066

def originalWitnessWindow066To067 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 66).take 1

theorem originalWitnessesChecked066To067 :
    (originalWitnessWindow066To067).all originalWitnessChecker = true :=
  OriginalBitwiseWitness066.archivedCoordinatePassed

#print axioms originalWitnessesChecked066To067

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[18, 20, 22, 27, 29, 36], [2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 32, 33, 39, 42, 59, 62, 71, 73, 75, 77, 78, 80, 81, 83, 84, 86, 87, 89, 90, 92, 105, 107, 108, 109, 110, 112, 114, 116, 117, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 0, 4, 264452523040700131966986, 2149935417987077064938408636317748, 1460333491462920270524202092593188, 0, 0, 0, 0, 0, 2048, 0, 9444877083126423101440, 2115620184325601055756288, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276097519616, 275191733502345864312116305452072960, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467650977792, 134217728, 0, 0, 23926103924128485712268527094709878784, 1083197534374707743221088256, 35224541888300270631950887111387774976, 23926103924128485712268527094709878784, 0, 0, 0, 0, 0, 8665580274997667971607822336, 0, 0, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11811284579844805142532, 0, 0, 9449488839514668670980, 0, 0, 0, 0, 0, 0, 0, 0, 11806096353908028876800, 0, 9444877083126423101440, 0, 264452523040700131966986, 0, 264452523040700131966986, 2115620184325601055756288, 0, 2115620184325601055756288, 152324653271443276097519616, 0, 152324653271443276097519616, 135399691796838467650977792, 0, 135399691796838467650977792, 1083197534374707743221088256, 0, 1083197534374707743221088256, 8665580274997667421852008448, 0, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 1460333491462920270524202092593184, 4954560446806504691254478947811985901748288, 2149935417987077064938408636317744, 1460333491462920270524202092593184, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 11298437964171784919682360016677896192, 0, 23926103924128485712268527093636136960, 4878337193614417854098235813003076632051712, 35224541888300270631950887110314033152, 23926103924128485712268527093636136960, 0, 0, 0, 0, 0, 0, 0, 0, 4954560446806504691254478947811985901748288, 0, 4954560446806504691254478947811985901748288, 0, 0, 0, 4878337193614417854098235813003076632051712, 0, 4878337193614417854098235813003076632051712, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[67]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness067
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness067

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
    ((certificate.witnesses.toList.drop 67).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 67).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness067

def originalWitnessWindow067To068 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 67).take 1

theorem originalWitnessesChecked067To068 :
    (originalWitnessWindow067To068).all originalWitnessChecker = true :=
  OriginalBitwiseWitness067.archivedCoordinatePassed

#print axioms originalWitnessesChecked067To068

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 15, 17, 25, 35, 36], [1, 2, 3, 7, 8, 9, 10, 11, 12, 27, 29, 30, 31, 35, 37, 59, 61, 63, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 87, 88, 89, 99, 100, 102, 103, 105, 106, 108, 119, 120, 122, 133, 134, 135, 139, 140, 141], #[0, 2, 519288391566, 8, 0, 0, 0, 128, 295147905179352826112, 515396077440, 1180591620717411304448, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 519288389632, 2787598466728316603085633183524923549679616, 0, 0, 0, 515396075520, 0, 515396075520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 2831149292782213588105495065114404433444864, 17113284130195806944353327257600, 11408856086797204629568884838400, 0, 0, 0, 0, 0, 0, 0, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 707787987850116108691613559029476129507328, 1415575975700232217383227118058952527450112, 0, 2831154610018715281427413407125803722883072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 696898952068081258313471843977150588780544, 1393797904136162516626943687954301445996544, 0, 2787598466728316603085633183524923549679616, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 707787323195553397026373766278051352545280, 1415574646391106794052747532556102705090560, 2831149292782213588105495065114404433444864, 0, 0, 0, 696898287454083365855535392073620314390528, 1393796574908166731711070784147240628781056, 2787593149816333463422141568296680280817664, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[68]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness068
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness068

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
    ((certificate.witnesses.toList.drop 68).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 68).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness068

def originalWitnessWindow068To069 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 68).take 1

theorem originalWitnessesChecked068To069 :
    (originalWitnessWindow068To069).all originalWitnessChecker = true :=
  OriginalBitwiseWitness068.archivedCoordinatePassed

#print axioms originalWitnessesChecked068To069

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[6, 20, 27, 35], [1, 2, 3, 4, 5, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 29, 30, 39, 41, 75, 76, 77, 78, 80, 81, 83, 84, 86, 87, 88, 105, 106, 107, 109, 110, 112, 114, 116, 117, 119, 120, 133, 134, 139, 140], #[0, 4954571745934071873025542322334652610642010, 4, 154704725978809577293666314, 277341668920332941377054714088423476, 188383020398716714897622069946875940, 0, 0, 0, 0, 0, 2048, 0, 2199023263744, 137515311981164068715124736, 32768, 0, 0, 186922686907253794627097867854282752, 152324653271443276105940992, 275191733502345864312116305452105728, 186922686907253794627097867854282752, 0, 135399691796838467659366400, 0, 0, 135399691796838467659366400, 134217728, 0, 4878348492052383109080689870070836665253888, 2200096997376, 0, 0, 0, 0, 0, 0, 0, 0, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 264452523040700131966986, 4954560446806505774716465845560429254803530, 154704725978809577285242890, 137515311981164068706734080, 0, 137515311981164068706734080, 152324653271443276097519616, 0, 152324653271443276097519616, 135399691796838467650977792, 0, 135399691796838467650977792, 4878337193614418937295770187710819853139968, 4878337193614418937295770187710819853139968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 4954571745934070789563555424586209123369040, 188383020398716714897622069946613792, 0, 277341668920332941377054714088128560, 188383020398716714897622069946613792, 0, 275191733502345864312116305451810816, 0, 186922686907253794627097867854020608, 0, 275191733502345864312116305451810816, 186922686907253794627097867854020608, 0, 4878348492052382025883155495363093309947904, 4878348492052382025883155495363093309947904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4954560446806504691254478947811985901748288, 4954560446806504691254478947811985901748288, 0, 0, 0, 0, 4878337193614417854098235813003076632051712, 4878337193614417854098235813003076632051712, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[69]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness069
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness069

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
    ((certificate.witnesses.toList.drop 69).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 69).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness069

def originalWitnessWindow069To070 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 69).take 1

theorem originalWitnessesChecked069To070 :
    (originalWitnessWindow069To070).all originalWitnessChecker = true :=
  OriginalBitwiseWitness069.archivedCoordinatePassed

#print axioms originalWitnessesChecked069To070

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 15, 17, 21, 25, 34], [1, 3, 7, 8, 10, 11, 12, 15, 19, 27, 29, 31, 35, 38, 39, 40, 59, 61, 63, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 99, 100, 102, 103, 105, 108, 112, 115, 133, 135, 136, 138], #[0, 2, 0, 8, 0, 0, 0, 128, 295147905179352826112, 0, 1024, 1020031160299843366164482, 680020773533228910776322, 0, 0, 31851201207776123294371897991283258107152392, 0, 0, 0, 25481029558571770479352155363917171375226888, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1393797904136162516626943687954301445996544, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2090696191590245882482479080027921760387072, 1393797904136162516626943687954301445996544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 17113283110166952487519174787072, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 25480343635063052040824680020934163571949568, 1020031160299843366164480, 680020773533228910776320, 0, 31850429543828815051028488806896922859161600, 0, 25480343635063052040824680020934163571949568, 0, 0, 0, 2090694862362250097566606176220860943171584, 1393796574908166731711070784147240628781056, 0, 2090694862362250097566606176220860943171584, 1393796574908166731711070784147240628781056, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 31851201207776123294371897991283258107152392, 0, 0, 25481029558571770479352155363917171375226888, 0, 0, 0, 31851201207776123294371897991283258107152392, 0, 0, 25481029558571770479352155363917171375226888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31850429543828815051028488806896922859161600, 0, 25480343635063052040824680020934163571949568, 31850429543828815051028488806896922859161600, 0, 25480343635063052040824680020934163571949568, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[70]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness070
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness070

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
    ((certificate.witnesses.toList.drop 70).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 70).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness070

def originalWitnessWindow070To071 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 70).take 1

theorem originalWitnessesChecked070To071 :
    (originalWitnessWindow070To071).all originalWitnessChecker = true :=
  OriginalBitwiseWitness070.archivedCoordinatePassed

#print axioms originalWitnessesChecked070To071

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[5, 6, 14, 16, 20, 27], [2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 26, 27, 30, 31, 35, 38, 39, 41, 59, 62, 63, 64, 66, 67, 69, 75, 77, 78, 80, 81, 83, 84, 86, 105, 107, 109, 110, 112, 114, 116, 117], #[0, 0, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 128, 0, 590295810358705652224, 274877907968, 2048, 0, 2199023263744, 78580178274950896423026688, 32768, 0, 0, 186922686907253794627097867854282752, 87042659012253300646477824, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 96714065569170334051991552, 0, 0, 77371252455336267248304128, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 737869762948382064640, 0, 590295810358705651712, 0, 0, 0, 0, 0, 110503375699149698076559368, 0, 88402700559319758468038664, 98225222843688620520392704, 0, 78580178274950896423026688, 108803323765316625799610368, 0, 87042659012253300646477824, 96714065569170334051991552, 0, 77371252455336267248304128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 277341668920332941377054714088423476, 0, 188383020398716714897622069946875940, 0, 251177360531622286530162759929167920, 167451573687748191020108506619445280, 0, 275191733502345864312116305452105728, 0, 186922686907253794627097867854282752, 0, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[71]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness071
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness071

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
    ((certificate.witnesses.toList.drop 71).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 71).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness071

def originalWitnessWindow071To072 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 71).take 1

theorem originalWitnessesChecked071To072 :
    (originalWitnessWindow071To072).all originalWitnessChecker = true :=
  OriginalBitwiseWitness071.archivedCoordinatePassed

#print axioms originalWitnessesChecked071To072

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 5, 14, 15, 16, 22, 27, 34, 35], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 23, 25, 27, 29, 31, 35, 38, 39, 42, 59, 61, 62, 63, 64, 66, 67, 68, 69, 75, 76, 77, 78, 80, 81, 83, 87, 88, 89, 90, 92, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 119, 120, 133, 134, 135, 136, 138, 139, 140], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 128, 295147905179352826112, 590295810358705652224, 274877907968, 2048, 0, 33562624, 4952969082961140126817730560, 32768, 0, 0, 262144, 348449185265415864536523183171134680465408, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 134217728, 0, 1393797904136160040746865117192652136120320, 0, 2147483648, 0, 0, 0, 309237645312, 0, 0, 274877906944, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 37778931862957161709568, 1415574646391104317568206051987138807857152, 151115727451828646838272, 6191211353701419660964003840, 0, 4952969082961135728771203072, 435561429658801245322377693658955057725440, 0, 348449143727040996257902154927164046180352, 0, 0, 0, 154742504910672534362390528, 1393796574908164255830992213385591318904832, 5570730176784211237046059008, 6189700196426901374495621120, 0, 4951760157141521099596496896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 1415575975700229431338117952419005045145600, 188383020398716714897622069944516608, 392005328555814531846855302788523633934336, 251177360531622286530162759926022144, 167451573687748191020108506617348096, 0, 5192296858534827628530496329220096, 0, 186922686907253794627097867851923456, 348449185265415854865116626254101282291712, 249230249209671726169463823802564608, 166153499473114484112975882535043072, 0, 2090696856204239596892782943771374311702528, 1393797904136159731261855295847582874468352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10889035741470030830827987437816582766592, 1415574646391104008007638366916155759656960, 392005286692921109909807547761396979597312, 435561429658801233233119497512663310663680, 0, 348449143727040986586495598010130648530944, 2090694862362245919518973588060783891185664, 1393796574908163946345982392040522594123776, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[72]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness072
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness072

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
    ((certificate.witnesses.toList.drop 72).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 72).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness072

def originalWitnessWindow072To073 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 72).take 1

theorem originalWitnessesChecked072To073 :
    (originalWitnessWindow072To073).all originalWitnessChecker = true :=
  OriginalBitwiseWitness072.archivedCoordinatePassed

#print axioms originalWitnessesChecked072To073

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[1, 5, 14, 15, 16, 21, 27, 34], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 23, 25, 27, 29, 31, 35, 38, 39, 40, 59, 61, 62, 63, 64, 66, 67, 68, 69, 75, 76, 77, 78, 79, 81, 83, 87, 88, 90, 91, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 133, 135, 136, 138], #[0, 2, 4, 8, 16, 167451573687748191020108506619445280, 73786976294838206528, 128, 295147905179352826112, 590295810358705652224, 274877907968, 2048, 2476484541480568963897233408, 33562624, 0, 32768, 0, 0, 262144, 348449185265415941907775638507401928769536, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 41943040, 0, 33554432, 0, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 594907496377133039616, 83010348331692982272, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 295147905179352825856, 590295810358705651712, 0, 0, 0, 0, 0, 340010386766614455388160, 2786045109165639946945433600, 392005286692921198312508107081155447111680, 3714726812220853445845850112, 2476484541480568963897233408, 0, 435561429658801342036443262829289109716992, 0, 348449143727041073629154610263431294484480, 0, 0, 0, 4178047632588160077051985920, 2785365088392106718034657280, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5232861677742130969378390831824896, 0, 188383020398716714897622069946875904, 392005328555814618889514315041824280412160, 251177360531622286530162759929167872, 167451573687748191020108506619445248, 0, 5192296858534827628530496329252864, 0, 186922686907253794627097867854282752, 348449185265415941907775638507401928769536, 249230249209671726169463823805710336, 166153499473114484112975882537140224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 490006608366151496190583200018372023549952, 0, 392005286692921196952466560014697625550848, 435561429658801342036443262829289109716992, 0, 348449143727041073629154610263431294484480, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[73]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness073
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness073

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
    ((certificate.witnesses.toList.drop 73).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 73).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness073

def originalWitnessWindow073To074 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 73).take 1

theorem originalWitnessesChecked073To074 :
    (originalWitnessWindow073To074).all originalWitnessChecker = true :=
  OriginalBitwiseWitness073.archivedCoordinatePassed

#print axioms originalWitnessesChecked073To074

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[3, 14, 16, 17, 29, 36], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 27, 29, 30, 31, 32, 33, 35, 36, 59, 62, 63, 64, 66, 67, 69, 70, 75, 77, 87, 89, 105, 107, 108, 109, 110, 119, 121, 122, 123, 124, 133, 135, 139, 141], #[0, 519288391566, 4, 8, 16, 21268946006773287673368045597157752864, 73786976294838206528, 128, 515396077440, 590295810358705652224, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 519288389632, 23926103924128485712268527094709878784, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 515396075520, 515396075520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 3538995770233848323338210386269581984419032, 0, 2831197147910728828002760143217272916296776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916229258034021179784816064724992, 0, 2787641002024181720393566105351144578482176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11299127566098309076476774223355838480, 0, 23927564257619948632539051296802471968, 2831197147910728826642718596150815094734912, 31903419010159931510052068395736629296, 21268946006773287673368045597157752864, 0, 0, 0, 0, 0, 0, 0, 0, 11298437964171784919682360016812113920, 0, 23926103924128485712268527094709878784, 2787641002024181720393566105351144578482176, 31901471898837980949691369459613171712, 21267647932558653966460912973075447808, 0, 0, 0, 0, 0, 0, 0, 0, 3538995770233848321638158452436509707468880, 0, 2831197147910728826642718596150815094734912, 0, 0, 0, 3484550587916229258034021179784816064724992, 0, 2787641002024181720393566105351144578482176, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[74]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness074
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness074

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
    ((certificate.witnesses.toList.drop 74).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 74).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness074

def originalWitnessWindow074To075 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 74).take 1

theorem originalWitnessesChecked074To075 :
    (originalWitnessWindow074To075).all originalWitnessChecker = true :=
  OriginalBitwiseWitness074.archivedCoordinatePassed

#print axioms originalWitnessesChecked074To075

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 145 39 := ⟨[4, 10, 31, 36], [2, 3, 4, 5, 7, 9, 10, 27, 30, 31, 35, 37, 43, 46, 47, 48, 49, 51, 54, 75, 77, 87, 89, 105, 107, 108, 109, 110, 119, 122, 126, 128, 130, 131, 133, 135, 139, 141], #[0, 0, 4, 8, 4508743511637852627966779410469332451380, 3062542762621937634090642624406704095268, 0, 128, 0, 137438953984, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2787641002024176768633408963825372057567232, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 3062541302288446171170372100204611502080, 18155135997837312, 4508741361702434640889714472060696133632, 3062541302288446171170372100204611502080, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3538995770233842132126856684844663980425304, 0, 2831197147910723875033677182076871220658248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916223068333824752878184529133568, 0, 2787641002024176768633408963825372057567232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 3062542762621937634090642554037959917600, 2831197147910723255912541811934902976774208, 4508743511637852627966779331304495251504, 3062542762621937634090642554037959917600, 0, 0, 0, 0, 0, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 0, 2787641002024176149663389321135232460521472, 0, 0, 0, 4508741361702434640889714392895858933760, 0, 3062541302288446171170372029835867324416, 0, 4508741361702434640889714392895858933760, 3062541302288446171170372029835867324416, 0, 3538995770233841358225437472167204078223440, 0, 2831197147910723255912541811934902976774208, 0, 0, 0, 3484550587916222294621300199515510435479552, 0, 2787641002024176149663389321135232460521472, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[75]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness075
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness075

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
    ((certificate.witnesses.toList.drop 75).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 75).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness075

def originalWitnessWindow075To076 :
    List (BaseCocycleCoordinateWitness 13 145 39) :=
  (certificate.witnesses.toList.drop 75).take 1

theorem originalWitnessesChecked075To076 :
    (originalWitnessWindow075To076).all originalWitnessChecker = true :=
  OriginalBitwiseWitness075.archivedCoordinatePassed

#print axioms originalWitnessesChecked075To076

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial152
