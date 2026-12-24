module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial171MaskPermissionsCoordinateTables
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness000
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[9, 20, 26, 32], [1, 2, 4, 5, 7, 8, 9, 19, 21, 22, 24, 25, 27, 28, 35, 37, 38, 43, 45, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 91, 92, 93, 95, 96, 98, 100, 102, 103, 105, 106, 112, 113, 118, 119], #[0, 1033017668127734890506, 4, 0, 16927592097188289878970679689268, 11497987084882611993263103541284, 0, 128, 537169187426423485236480, 35184372089344, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 0, 595018176841576649588736, 11408855402054064613470366597120, 0, 16796370453024039569831372521472, 11408855402054064613470366597120, 0, 528905046081401740328960, 528905046081401606111232, 0, 0, 0, 0, 0, 0, 34359738368, 0, 2329150789249174465173062836033683456, 35459249995776, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1033017668127734890506, 1033017668127734890506, 0, 537169187426423485236480, 537169187426423485236480, 0, 595018176841576649588736, 595018176841576649588736, 0, 528905046081401606111232, 528905046081401606111232, 0, 2329150789249174465173062836033683456, 2329150789249174465173062836033683456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 2365497050469812832440405106102370368, 11497987084882611993263099346976, 0, 16927592097188289878970674970672, 11497987084882611993263099346976, 0, 16796370453024039569831367802880, 0, 11408855402054064613470362402816, 0, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 2329840391171467381598826252782796800, 2329150789244943224804410946727444480, 0, 0, 0, 0, 0, 2365497050469812832440405106102370368, 2365497050469812832440405106102370368, 0, 0, 0, 0, 2329150789244943224804410946727444480, 2329150789244943224804410946727444480, 0]⟩

theorem originalAddress : certificate.witnesses[0]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness000
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness000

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
    ((certificate.witnesses.toList.drop 0).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 0).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness000

def originalWitnessWindow000To001 :
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 0).take 1

theorem originalWitnessesChecked000To001 :
    (originalWitnessWindow000To001).all originalWitnessChecker = true :=
  OriginalBitwiseWitness000.archivedCoordinatePassed

#print axioms originalWitnessesChecked000To001

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness001
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[15, 16, 23, 28], [2, 3, 4, 5, 6, 7, 9, 10, 35, 38, 39, 40, 41, 43, 46, 51, 54, 55, 56, 58, 59, 61, 67, 69, 70, 72, 79, 81, 82, 84, 91, 93, 95, 96, 105, 107, 109, 110], #[0, 0, 4, 8, 16, 1298153442796221171472416649510944, 288230376151711808, 128, 0, 2305843009213694464, 19347535480387305184691200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 1460333491462920270526675993755648, 21760664753134243644702720, 1947111321950560360702234658340864, 1298074214633706907134823105560576, 0, 24178516392371748331323392, 0, 0, 19342813113904435539476480, 0, 0, 0, 0, 2251799813685248, 0, 0, 2323857407723175936, 324259173170675712, 360287970189639680, 0, 288230376151711744, 2882303761517117440, 0, 2305843009213693952, 0, 0, 0, 0, 0, 27207471769275440822224008, 0, 21765977415427471995569160, 24184419350475335387841664, 0, 19347535480387305184691200, 0, 0, 0, 0, 0, 0, 27200830941408905383641088, 0, 21760664753134243644702720, 24178516392371748331323392, 0, 19342813113904435539476480, 0, 0, 0, 0, 0, 0, 2150066639631241315251155716014132, 0, 1460422623145748817906468730699812, 0, 1947230164194331757208624974266416, 1298153442796221171472416649510944, 0, 0, 0, 0, 0, 0, 0, 0, 2149935417987077064942016408846336, 0, 1460333491462920270526675993755648, 0, 1947111321950560360702234658340864, 1298074214633706907134823105560576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[1]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness001
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 1).take 1

theorem originalWitnessesChecked001To002 :
    (originalWitnessWindow001To002).all originalWitnessChecker = true :=
  OriginalBitwiseWitness001.archivedCoordinatePassed

#print axioms originalWitnessesChecked001To002

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness002
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[12, 15, 17, 24, 32, 33], [1, 3, 4, 6, 7, 8, 11, 12, 14, 35, 37, 39, 47, 50, 51, 53, 55, 56, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 79, 80, 81, 85, 86, 88, 89, 91, 92, 94, 105, 106, 108, 112, 113, 114, 118, 119, 120], #[0, 2, 0, 8, 1740859909669996216461577432, 0, 1392687935581267524048667720, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 18446744073709555712, 0, 1125899906859008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 664695127541752875510148711342669824, 0, 549755813888, 0, 0, 0, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 2251799813685248, 0, 9007199254740992, 0, 1392682622918974295697784832, 1740853268842129681022976000, 0, 1392682622918974295697784832, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716480, 2656331146614175432960, 1349997183240821160833355967836980224, 1044515894373141785119555968, 696343929582094523413037312, 0, 0, 0, 0, 0, 0, 0, 332306998951669134414226392449286144, 664613997903338268828452784898572288, 1329227995806676537656940754169233408, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 337539863105292672119938674526781568, 675079726210585344239877417773039872, 0, 1350321721601520216126224071999357952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 332347563770876437755074321311596544, 664695127541752875510148711342669824, 0, 1329552514360334964383724459945623552, 0, 0, 0, 337499295810205290208330195866222720, 674998591620410580416660391732445440, 1349997183240821160833355967836980224, 0, 0, 0, 332306998951669134414226392449286144, 664613997903338268828452784898572288, 1329227995806676537656940754169233408]⟩

theorem originalAddress : certificate.witnesses[2]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness002
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 2).take 1

theorem originalWitnessesChecked002To003 :
    (originalWitnessWindow002To003).all originalWitnessChecker = true :=
  OriginalBitwiseWitness002.archivedCoordinatePassed

#print axioms originalWitnessesChecked002To003

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness003
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[9, 11, 14, 17, 24, 32], [1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 35, 37, 38, 43, 45, 47, 49, 51, 53, 54, 56, 57, 59, 60, 63, 64, 67, 68, 70, 71, 79, 80, 85, 86, 88, 89, 91, 92, 105, 106, 112, 113, 118, 119], #[0, 2, 4, 0, 49235602926227958452, 39361460743218143780, 0, 128, 618972381978853076879016192, 35184372089344, 0, 2048, 18446744073709555712, 562949953429504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 664695127541752875510430186319380480, 274877906944, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 9007199254740992, 39361460743218135040, 0, 49235602926227947520, 39361460743218135040, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 3984496719921263149442, 2656331146614175432962, 0, 928458572968279615318524288, 618972381978853076879016192, 0, 0, 0, 0, 0, 0, 0, 997002126493422009924656578768666624, 664695127541752875510430186319380480, 0, 0, 0, 0, 1044511909885429063111147520, 696341273259955108492345344, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 1012619589315878016360238304764893570, 675079726210585344240158892749754626, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 997042691312629313265645245119332352, 664695127541752875510430186319380480, 0, 0, 0, 0, 0, 1012579022020790634448489088615977346, 675079726210585344240158892749754626, 0, 0, 0, 0, 997002126493422009924656578768666624, 664695127541752875510430186319380480, 0]⟩

theorem originalAddress : certificate.witnesses[3]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness003
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 3).take 1

theorem originalWitnessesChecked003To004 :
    (originalWitnessWindow003To004).all originalWitnessChecker = true :=
  OriginalBitwiseWitness003.archivedCoordinatePassed

#print axioms originalWitnessesChecked003To004

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness004
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[14, 16, 19, 21, 26, 27], [2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 19, 22, 23, 24, 25, 26, 27, 30, 51, 54, 55, 56, 57, 59, 61, 63, 66, 67, 69, 70, 72, 73, 75, 76, 78, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104], #[0, 0, 4, 8, 16, 32, 20440865928680199099134406295616, 128, 0, 2305843009213694464, 306953821386528012633088, 1740859909669996216461577432, 0, 0, 1392687935581267524048667720, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 8388608, 5070602400912917605986829598720, 10141204801825835211973659197440, 20282409603651670423947318394880, 377789318629572825055232, 0, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 18014398509481984, 1392682622918974295697784832, 216172782113783808, 144115188075855872, 0, 2882303761517117440, 0, 2305843009213693952, 0, 1740853268842129681022976000, 0, 0, 1392682622918974295697784832, 431653811324804724688008, 0, 345323049059843888382984, 383692276733159881573504, 0, 306953821386528012633088, 425012983458269286105088, 0, 340010386766615537516544, 377789318629572825055232, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5429605012305677885707576147984, 0, 11497987084882611993263103541280, 22995974169765223986526207082560, 5110216482170049774783601573904, 10220432964340099549567203147808, 20440865928680199099134406295616, 5387515050969974956361005924352, 0, 11408855402054064613470366597120, 22817710804108129226940733194240, 5070602400912917605986829598720, 10141204801825835211973659197440, 20282409603651670423947318394880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[4]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness004
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 4).take 1

theorem originalWitnessesChecked004To005 :
    (originalWitnessWindow004To005).all originalWitnessChecker = true :=
  OriginalBitwiseWitness004.archivedCoordinatePassed

#print axioms originalWitnessesChecked004To005

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness005
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[12, 17, 25, 32], [1, 3, 7, 10, 11, 12, 14, 35, 37, 39, 47, 50, 51, 53, 55, 59, 62, 63, 64, 67, 68, 69, 70, 72, 79, 80, 85, 87, 88, 90, 91, 92, 105, 106, 112, 113, 118, 119], #[0, 2, 0, 8, 0, 0, 0, 1740859826299359914578936968, 0, 0, 1392687861506060853058733064, 2048, 18446744073709555712, 0, 1125899906859008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 664695127541752875510148711342669824, 0, 1126449662656512, 0, 0, 0, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 2251799813685248, 0, 18455751272964292608, 0, 1392682548843767624707866624, 0, 0, 0, 1740853185471493379140354048, 0, 0, 1392682548843767624707866624, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716480, 674998591620410580416660391732445440, 1392687861470032056039769088, 1740859826261079317746287744, 0, 1392687861470032056039769088, 0, 0, 0, 0, 0, 0, 996920996855007403242679177347858432, 664613997903338268828452784898572288, 0, 0, 0, 0, 1740853185433212782307704832, 0, 1392682548807738827688902656, 1740853185433212782307704832, 0, 1392682548807738827688902656, 1012619589315878016359816092299821442, 675079726210585344239877417773039874, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 997042691312629313265223032654266368, 664695127541752875510148711342669824, 0, 0, 0, 0, 0, 1012497887430615870624990587598668160, 674998591620410580416660391732445440, 0, 0, 0, 0, 996920996855007403242679177347858432, 664613997903338268828452784898572288, 0]⟩

theorem originalAddress : certificate.witnesses[5]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness005
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 5).take 1

theorem originalWitnessesChecked005To006 :
    (originalWitnessWindow005To006).all originalWitnessChecker = true :=
  OriginalBitwiseWitness005.archivedCoordinatePassed

#print axioms originalWitnessesChecked005To006

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness006
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[6, 16, 17, 20], [1, 2, 7, 8, 9, 11, 12, 13, 19, 21, 22, 27, 28, 31, 33, 51, 53, 54, 59, 61, 63, 64, 67, 68, 70, 71, 73, 74, 76, 77], #[0, 2, 4, 0, 0, 0, 0, 128, 153476910693263737880832, 2305843009213694464, 0, 2048, 18446744073709555712, 8589942784, 0, 0, 0, 0, 0, 524288, 0, 170005193383307498225664, 8594128896, 0, 0, 0, 0, 226673591177743372910592, 151115727451828915273728, 0, 0, 10737418240, 0, 8589934592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 18455751272964292608, 2323857407723175936, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 27670116110564327424, 18446744073709551616, 0, 0, 258992286794882509963650, 172661524529921673658626, 0, 230215366039895606821248, 153476910693263737880832, 0, 255007790074961246814208, 170005193383307498225664, 0, 226673591177743372910592, 151115727451828915273728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[6]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness006
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 6).take 1

theorem originalWitnessesChecked006To007 :
    (originalWitnessWindow006To007).all originalWitnessChecker = true :=
  OriginalBitwiseWitness006.archivedCoordinatePassed

#print axioms originalWitnessesChecked006To007

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness007
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 15, 17, 24, 30, 31], [1, 3, 4, 6, 7, 8, 11, 12, 14, 19, 21, 23, 31, 34, 51, 53, 55, 56, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 75, 85, 86, 88, 89, 91, 92, 94, 98, 99, 101, 112, 113, 114, 115, 116, 117], #[0, 2, 0, 8, 1740859909669996216461577432, 0, 1392687935581267524048667720, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 18446744073709555712, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 8388608, 0, 0, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 9007199254740992, 0, 1392682622918974295697784832, 1740853268842129681022976000, 0, 1392682622918974295697784832, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716480, 2656331146614175432960, 186922686907599117676157711731917824, 1044515894373141785119555968, 696343929582094523413037312, 0, 41538374868363623624935624381825024, 83076749736727247249871248763650048, 166153499473454494499742498064171008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 46730991115429915047150351773335680, 93461982230859830094300703547719936, 0, 186925242015840202701045103532704768, 0, 0, 0, 41538691781013680682285998558150656, 83077383562027361364571997117349888, 0, 166156034774654950958545491478970368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46730671726899779419039427798761600, 93461343453799558838078855597523200, 186922686907599117676157711731917824, 41538374868363623624935624381825024, 83076749736727247249871248763650048, 166153499473454494499742498064171008, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[7]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness007
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 7).take 1

theorem originalWitnessesChecked007To008 :
    (originalWitnessWindow007To008).all originalWitnessChecker = true :=
  OriginalBitwiseWitness007.archivedCoordinatePassed

#print axioms originalWitnessesChecked007To008

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness008
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[10, 19, 24, 29, 31, 32], [1, 3, 4, 6, 7, 8, 11, 12, 14, 19, 23, 35, 37, 39, 40, 42, 47, 48, 51, 53, 55, 59, 60, 63, 66, 67, 68, 69, 70, 71, 73, 75, 79, 80, 85, 86, 88, 89, 91, 92, 94, 95, 97, 98, 101, 105, 106, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119], #[0, 2, 0, 8, 1691106968313803441176110425545133272, 0, 1352918028487112658470294805205238856, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 281474976714752, 0, 73786976294838222848, 0, 0, 0, 0, 1895556313003334705358487615703614600, 0, 0, 0, 1516477757768857715928537188186194952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 137438953472, 0, 1332148662789602378199120006063587328, 1665145263667795669407902476416319488, 0, 1332148662789602378199120006063587328, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 0, 73823005091857170432, 0, 0, 0, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 1328165573307087716480, 2656331146614175432960, 1516150684106958204140837293590053888, 1044515894373141785119555968, 696343929582094523413037312, 0, 1895188355133697754599577068456903808, 0, 1516150684106958204140837293590053888, 0, 0, 0, 996920996855007403242679177347858432, 664613997903338268828452784898572288, 0, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 337539863105292672119938674526781568, 675079726210585344239877417773039872, 0, 1350321721601520216126224071999357952, 1691106968313803441176110425545114752, 0, 1352918028487112658470294805205222400, 1895556313003334705320207018862052480, 0, 0, 1516477757768857715892508391158842368, 0, 0, 0, 332347563770876437755074321311596544, 664695127541752875510148711342669824, 0, 1332148662789602378199120006063587328, 1665145263667795669407902476416319488, 0, 1332148662789602378199120006063587328, 337499295810205290208330195866222720, 674998591620410580416660391732445440, 1516150684106958204140837293590053888, 1895188355133697754599577068456903808, 0, 1516150684106958204140837293590053888, 996920996855007403242679177347858432, 664613997903338268828452784898572288, 0]⟩

theorem originalAddress : certificate.witnesses[8]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness008
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 8).take 1

theorem originalWitnessesChecked008To009 :
    (originalWitnessWindow008To009).all originalWitnessChecker = true :=
  OriginalBitwiseWitness008.archivedCoordinatePassed

#print axioms originalWitnessesChecked008To009

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness009
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[10, 19, 24, 33], [1, 3, 7, 8, 11, 12, 14, 35, 37, 39, 47, 48, 51, 53, 55, 59, 60, 63, 66, 67, 68, 69, 70, 71, 79, 81, 85, 86, 88, 89, 91, 94, 105, 108, 112, 114, 118, 120], #[0, 2, 0, 8, 0, 0, 0, 1044515894384400784187982210, 696343929591101722667778306, 0, 0, 2048, 281474976714752, 0, 73786976294838222848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 281612415664128, 0, 1329552514360334964383724459945623552, 0, 0, 0, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 0, 73823005091857170432, 0, 0, 0, 1044511909887680862924832768, 696341273259955108492345344, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 1328165573307087716480, 696343929582094523413037312, 1349997183240821160833355967836980224, 1044515894373141785119555968, 696343929582094523413037312, 0, 0, 0, 0, 0, 0, 0, 1661534994758345672071167146618519552, 0, 1329227995806676537656940754169233408, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 1687861584706812888246162746526139528, 0, 0, 1350321721601520216126224071999357960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1661900078131211402138798781257220096, 0, 0, 1329552514360334964383724459945623552, 0, 0, 0, 1687496479051026451041686163703202944, 0, 1349997183240821160833355967836980224, 0, 0, 0, 1661534994758345672071167146618519552, 0, 1329227995806676537656940754169233408]⟩

theorem originalAddress : certificate.witnesses[9]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness009
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 9).take 1

theorem originalWitnessesChecked009To010 :
    (originalWitnessWindow009To010).all originalWitnessChecker = true :=
  OriginalBitwiseWitness009.archivedCoordinatePassed

#print axioms originalWitnessesChecked009To010

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness010
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[10, 19, 23, 24], [1, 3, 7, 8, 10, 11, 12, 14, 35, 37, 39, 43, 46, 47, 48, 51, 53, 55, 59, 60, 63, 66, 67, 68, 69, 70, 71, 72, 79, 81, 82, 84, 85, 86, 88, 89], #[0, 2, 0, 8, 0, 0, 0, 1328165573307087716480, 696343929582094523413037312, 0, 1349997183240821160833355967836980224, 2048, 281474976714752, 0, 73786976294838222848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 281612415664128, 0, 1329552514360334964383724459945623552, 0, 0, 0, 1661534994758345672071167146618519552, 0, 0, 1329227995806676537656940754169233408, 422212465065984, 281474976710656, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 0, 73823005091857170432, 0, 0, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 0, 83010348331692982272, 0, 0, 73786976294838206464, 1328165573307087716480, 696343929582094523413037312, 1349997183240821160833355967836980224, 1328165573307087716480, 696343929582094523413037312, 1349997183240821160833355967836980224, 0, 0, 0, 0, 0, 0, 1661534994758345672071167146618519552, 0, 1329227995806676537656940754169233408, 1661534994758345672071167146618519552, 0, 1329227995806676537656940754169233408, 1044511909876421863856406528, 696341273250947909237604352, 0, 1044511909876421863856406528, 696341273250947909237604352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[10]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness010
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 10).take 1

theorem originalWitnessesChecked010To011 :
    (originalWitnessWindow010To011).all originalWitnessChecker = true :=
  OriginalBitwiseWitness010.archivedCoordinatePassed

#print axioms originalWitnessesChecked010To011

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness011
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[11, 16, 20, 22, 26, 32], [1, 2, 4, 5, 7, 8, 9, 11, 13, 19, 21, 22, 24, 25, 27, 28, 35, 37, 38, 43, 44, 47, 49, 51, 54, 59, 61, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83, 91, 92, 93, 95, 96, 98, 100, 102, 103, 105, 106, 112, 113, 118, 119], #[0, 1033017668127734890506, 4, 0, 16927592097188289878970679689268, 11497987084882611993263103541284, 0, 128, 8264141345021879125248, 2305878194122654208, 0, 2150066639631241315998823622912692, 0, 1460422623145748818504603056218660, 0, 0, 0, 0, 0, 524288, 0, 595018176841576649588736, 11408855402054064613470366597120, 0, 16796370453024039569831372521472, 11408855402054064613470366597120, 0, 528905046081401740328960, 528905046081401606111232, 0, 0, 0, 0, 0, 0, 34359738368, 0, 4231240368651889306238976, 1460333491462920271124810319265792, 0, 0, 0, 0, 33849922949306373915017216, 33849922949297577821995008, 0, 0, 2149935417987077065689684315734016, 0, 1460333491462920271124810319265792, 0, 2902614250218848900, 0, 0, 2323892867514237444, 0, 0, 0, 0, 2882347742653317760, 0, 2305878194122654208, 0, 0, 0, 0, 0, 1033017668127734890506, 1033017668127734890506, 0, 8264141345021879125248, 8264141345021879125248, 0, 595018176841576649588736, 595018176841576649588736, 0, 528905046081401606111232, 528905046081401606111232, 0, 4231240368651889306238976, 4231240368651889306238976, 0, 33849922949297577821995008, 33849922949297577821995008, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 2365497050469812832440405106102370368, 11497987084882611993263099346976, 0, 16927592097188289878970674970672, 11497987084882611993263099346976, 0, 16796370453024039569831367802880, 0, 11408855402054064613470362402816, 0, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 2329840391171467381598826252782796800, 2329150789244943224804410946727444480, 0, 0, 0, 0, 0, 2365497050469812832440405106102370368, 2365497050469812832440405106102370368, 0, 0, 0, 0, 2329150789244943224804410946727444480, 2329150789244943224804410946727444480, 0]⟩

theorem originalAddress : certificate.witnesses[11]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness011
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 11).take 1

theorem originalWitnessesChecked011To012 :
    (originalWitnessWindow011To012).all originalWitnessChecker = true :=
  OriginalBitwiseWitness011.archivedCoordinatePassed

#print axioms originalWitnessesChecked011To012

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness012
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 17, 25, 30], [1, 3, 7, 10, 11, 12, 14, 19, 21, 23, 31, 34, 51, 53, 55, 59, 62, 63, 64, 67, 68, 69, 70, 72, 73, 74, 85, 87, 88, 90, 91, 92, 98, 99, 112, 113, 115, 116], #[0, 2, 0, 8, 0, 0, 0, 1740859826299359914578936968, 0, 0, 1392687861506060853058733064, 2048, 18446744073709555712, 0, 17179885568, 0, 0, 0, 0, 524288, 0, 83077383562027361364571997117349888, 0, 17188257792, 0, 0, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 18455751272964292608, 0, 1392682548843767624707866624, 0, 0, 0, 1740853185471493379140354048, 0, 0, 1392682548843767624707866624, 27670116110564327424, 18446744073709551616, 0, 0, 1328165573307087716480, 93461343453799558838078855597523200, 1392687861470032056039769088, 1740859826261079317746287744, 0, 1392687861470032056039769088, 124615124605090870874806873145475072, 83076749736727247249871248763650048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1740853185433212782307704832, 0, 1392682548807738827688902656, 1740853185433212782307704832, 0, 1392682548807738827688902656, 140192973346289745141451055321055618, 93461982230859830094300703547719938, 0, 0, 0, 0, 0, 124616075343041042046857995675500544, 83077383562027361364571997117349888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140192015180699338257118283396284800, 93461343453799558838078855597523200, 0, 124615124605090870874806873145475072, 83076749736727247249871248763650048, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[12]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness012
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 12).take 1

theorem originalWitnessesChecked012To013 :
    (originalWitnessWindow012To013).all originalWitnessChecker = true :=
  OriginalBitwiseWitness012.archivedCoordinatePassed

#print axioms originalWitnessesChecked012To013

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness013
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 11, 26, 33], [2, 3, 4, 5, 11, 13, 14, 19, 22, 23, 24, 25, 31, 34, 35, 38, 39, 47, 49, 67, 69, 79, 81, 91, 93, 94, 95, 96, 98, 100, 102, 103, 105, 108, 112, 114, 118, 120], #[0, 0, 4, 8, 16927592097188289878970679689268, 11497987084882611993263103541284, 0, 0, 0, 0, 0, 2048, 0, 562949953429504, 17179885568, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 17188257792, 16796370453024039569831372521472, 11408855402054064613470366597120, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 0, 563224831328256, 1332148662770259565084089670617268224, 0, 0, 0, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1691106968289619021824368452762075224, 0, 1352918028467765122988781600113688648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1665145263643617153014264090689798144, 0, 1332148662770259565084089670617268224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 0, 11497987084882611993263099346976, 1352918028465346681053741433302810688, 16927592097188289878970674970672, 11497987084882611993263099346976, 0, 16796370453024039569831367802880, 0, 11408855402054064613470362402816, 0, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 1665145263640594838465226933637480448, 0, 0, 1332148662767841713444859862512041984, 0, 0, 0, 1691106968286595969405568347327692880, 0, 1352918028465346681053741433302810688, 0, 0, 0, 1665145263640594838465226933637480448, 0, 1332148662767841713444859862512041984]⟩

theorem originalAddress : certificate.witnesses[13]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness013
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 13).take 1

theorem originalWitnessesChecked013To014 :
    (originalWitnessWindow013To014).all originalWitnessChecker = true :=
  OriginalBitwiseWitness013.archivedCoordinatePassed

#print axioms originalWitnessesChecked013To014

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness014
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 11, 26, 29], [2, 3, 4, 5, 6, 11, 13, 14, 19, 22, 23, 24, 25, 31, 34, 35, 38, 39, 40, 42, 47, 49, 91, 93, 94, 95, 96, 97, 98, 100, 102, 103, 105, 108, 109, 111], #[0, 0, 4, 8, 42089961335702929346570223632, 11497987084882611993263099346976, 1352918028465346681053741433302810688, 0, 0, 0, 0, 2048, 0, 562949953429504, 17179885568, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 17188257792, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 34359738368, 0, 0, 563224831328256, 1332148662770259565084089670617268224, 1665145263640594838465226933637480448, 0, 1332148662767841713444859862512041984, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42089961335702929346570223632, 0, 11497987084882611993263099346976, 1352918028465346681053741433302810688, 42089961335702929346570223632, 11497987084882611993263099346976, 1352918028465346681053741433302810688, 16796370453024039569831367802880, 0, 11408855402054064613470362402816, 0, 16796370453024039569831367802880, 11408855402054064613470362402816, 0, 1665145263640594838465226933637480448, 0, 0, 1332148662767841713444859862512041984, 1665145263640594838465226933637480448, 0, 1332148662767841713444859862512041984, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[14]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness014
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 14).take 1

theorem originalWitnessesChecked014To015 :
    (originalWitnessWindow014To015).all originalWitnessChecker = true :=
  OriginalBitwiseWitness014.archivedCoordinatePassed

#print axioms originalWitnessesChecked014To015

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness015
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[11, 16, 17, 22], [1, 2, 7, 8, 9, 11, 12, 13, 35, 37, 38, 43, 44, 47, 49, 51, 53, 54, 59, 61, 63, 64, 67, 68, 70, 71, 79, 80, 82, 83], #[0, 2, 4, 0, 0, 0, 0, 128, 9673767740176060406300928, 2305843009213694464, 0, 2048, 18446744073709555712, 562949953429504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 10880332376549392197353472, 563224831328256, 0, 0, 0, 0, 14507109835401938375540736, 9671406556934625583693824, 0, 0, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 18455751272964292608, 2323857407723175936, 0, 0, 0, 0, 2882303761517117440, 0, 2305843009213693952, 0, 27670116110564327424, 18446744073709551616, 0, 0, 16324483061543975199441282, 10882988707696006372786434, 0, 14510651610264090609451392, 9673767740176060406300928, 0, 0, 0, 0, 0, 0, 0, 16320498564824053936291840, 10880332376549392197353472, 0, 14507109835401938375540736, 9671406556934625583693824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[15]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness015
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 15).take 1

theorem originalWitnessesChecked015To016 :
    (originalWitnessWindow015To016).all originalWitnessChecker = true :=
  OriginalBitwiseWitness015.archivedCoordinatePassed

#print axioms originalWitnessesChecked015To016

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness016
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[14, 16, 21, 25, 26, 27], [2, 3, 4, 5, 6, 7, 9, 10, 19, 22, 23, 24, 25, 26, 27, 30, 51, 54, 55, 56, 57, 59, 61, 62, 67, 69, 70, 72, 73, 75, 76, 78, 85, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104], #[0, 0, 4, 8, 16, 32, 20440865928680199099134406295616, 128, 0, 2305843009213694464, 4722366482869645214720, 0, 0, 0, 0, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 8388608, 5070602400912917605986829598720, 10141204801825835211973659197440, 20282409603651670423947318394880, 377789318629572825055232, 0, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 18014398509481984, 1392682548843767624707866624, 216172782113783808, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 1237940043897066293326512128, 0, 0, 0, 0, 6640827866535438582920, 0, 5312662293228350866440, 5902958103587056518272, 0, 4722366482869645214720, 425012983458269285580800, 0, 340010386766615537516544, 377789318629572825055232, 0, 302231454903658367418368, 0, 0, 0, 0, 0, 0, 1740853185469241579326668800, 0, 1392682548843767624707866624, 1547425054294872114354716672, 0, 1237940043897066293326512128, 5429605012305677885707576147984, 0, 11497987084882611993263103541280, 22995974169765223986526207082560, 5110216482170049774783601573904, 10220432964340099549567203147808, 20440865928680199099134406295616, 5387515050969974956361005924352, 0, 11408855402054064613470366597120, 22817710804108129226940733194240, 5070602400912917605986829598720, 10141204801825835211973659197440, 20282409603651670423947318394880, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[16]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness016
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 16).take 1

theorem originalWitnessesChecked016To017 :
    (originalWitnessWindow016To017).all originalWitnessChecker = true :=
  OriginalBitwiseWitness016.archivedCoordinatePassed

#print axioms originalWitnessesChecked016To017

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness017
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[6, 10, 28, 30], [1, 2, 4, 5, 11, 12, 13, 19, 21, 22, 31, 33, 35, 37, 38, 40, 41, 47, 48, 67, 68, 73, 74, 91, 92, 93, 95, 96, 98, 99, 105, 107, 109, 110, 112, 113, 115, 116], #[0, 2, 4, 0, 2150066639631241315251155716014132, 1460422623145748817906468730699812, 0, 0, 0, 0, 0, 2048, 281474976714752, 8589942784, 0, 0, 0, 0, 0, 524288, 0, 83077383561876245637120168202076160, 8594128896, 0, 0, 0, 0, 0, 0, 0, 0, 10737418240, 0, 8589934592, 0, 34359738368, 0, 281612415664128, 1460333491462920270526675993755648, 0, 2149935417987077064942016408846336, 1460333491462920270526675993755648, 0, 0, 0, 0, 0, 422212465065984, 281474976710656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140192973346059529775411159714234370, 93461982230706353183607439809839106, 0, 0, 0, 0, 124616075342814368455680252302589952, 83077383561876245637120168202076160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2475880078570760549798248448, 93461982230687168569770781874061312, 1460422623145748817903994829537280, 0, 2150066639631241315247547943485440, 1460422623145748817903994829537280, 0, 124616075342786034256783034428686336, 83077383561857356171188689619124224, 0, 0, 0, 0, 0, 2149935417987077064938408636317696, 0, 1460333491462920270524202092593152, 0, 2149935417987077064938408636317696, 1460333491462920270524202092593152, 0, 140192973346030752854656172811091968, 93461982230687168569770781874061312, 0, 124616075342786034256783034428686336, 83077383561857356171188689619124224, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[17]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness017
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 17).take 1

theorem originalWitnessesChecked017To018 :
    (originalWitnessWindow017To018).all originalWitnessChecker = true :=
  OriginalBitwiseWitness017.archivedCoordinatePassed

#print axioms originalWitnessesChecked017To018

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness018
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[12, 15, 18, 28], [2, 3, 4, 5, 6, 11, 13, 14, 35, 38, 39, 40, 41, 47, 50, 51, 54, 55, 56, 58, 63, 65, 91, 93, 95, 96, 105, 107, 109, 110], #[0, 0, 4, 8, 16, 1298153442796221171472416649510944, 288230376151711808, 0, 0, 0, 0, 2048, 0, 36893488147419111424, 1125899906859008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 1460333491462920270526675993755648, 1126449662656512, 1947111321950560360702234658340864, 1298074214633706907134823105560576, 0, 0, 0, 0, 0, 1266637395197952, 0, 0, 1125899906842624, 2251799813685248, 0, 0, 36911502545928585216, 324259173170675712, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2150066639631241315251155716014132, 0, 1460422623145748817906468730699812, 0, 1947230164194331757208624974266416, 1298153442796221171472416649510944, 0, 0, 0, 0, 0, 0, 0, 0, 2149935417987077064942016408846336, 0, 1460333491462920270526675993755648, 0, 1947111321950560360702234658340864, 1298074214633706907134823105560576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[18]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness018
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 18).take 1

theorem originalWitnessesChecked018To019 :
    (originalWitnessWindow018To019).all originalWitnessChecker = true :=
  OriginalBitwiseWitness018.archivedCoordinatePassed

#print axioms originalWitnessesChecked018To019

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness019
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[9, 10, 18, 24], [1, 2, 7, 8, 9, 11, 12, 13, 35, 37, 38, 43, 45, 47, 48, 51, 53, 54, 59, 60, 63, 65, 67, 68, 70, 71, 85, 86, 88, 89], #[0, 2, 4, 0, 0, 0, 0, 128, 618972381978853076879016192, 35184372089344, 0, 2048, 281474976714752, 36893488147419111424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 281612415664128, 35459249995776, 0, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 422212465065984, 281474976710656, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 36911502545928585216, 0, 0, 0, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 1044515894384400784187982210, 696343929591101722667778306, 0, 928458572968279615318524288, 618972381978853076879016192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511909887680862924832768, 696341273259955108492345344, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[19]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness019
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 19).take 1

theorem originalWitnessesChecked019To020 :
    (originalWitnessWindow019To020).all originalWitnessChecker = true :=
  OriginalBitwiseWitness019.archivedCoordinatePassed

#print axioms originalWitnessesChecked019To020

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness020
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[7, 15, 18, 26], [2, 3, 4, 5, 6, 11, 13, 14, 19, 22, 23, 24, 25, 31, 34, 51, 54, 55, 56, 58, 63, 65, 91, 93, 95, 96, 98, 100, 102, 103], #[0, 0, 4, 8, 16, 10220432964340099549567203147808, 288230376151711808, 0, 0, 0, 0, 2048, 0, 36893488147419111424, 17179885568, 0, 0, 0, 0, 524288, 0, 0, 11408855402054064613470366597120, 17188257792, 15211807202738752817960488796160, 10141204801825835211973659197440, 0, 0, 0, 0, 0, 19327352832, 0, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 36911502545928585216, 324259173170675712, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16927592097188289878970679689268, 0, 11497987084882611993263103541284, 0, 15330649446510149324350804721712, 10220432964340099549567203147808, 0, 16796370453024039569831372521472, 0, 11408855402054064613470366597120, 0, 15211807202738752817960488796160, 10141204801825835211973659197440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[20]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness020
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 20).take 1

theorem originalWitnessesChecked020To021 :
    (originalWitnessWindow020To021).all originalWitnessChecker = true :=
  OriginalBitwiseWitness020.archivedCoordinatePassed

#print axioms originalWitnessesChecked020To021

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness021
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[11, 15, 18, 19, 28, 29], [2, 3, 4, 5, 6, 11, 13, 14, 35, 38, 39, 40, 41, 42, 47, 49, 51, 54, 55, 56, 58, 63, 65, 66, 91, 93, 94, 95, 96, 97, 105, 107, 108, 109, 110, 111], #[0, 0, 4, 8, 16, 1298153442796221171472416649510944, 64, 0, 0, 0, 0, 2048, 0, 8192, 73786976294838222848, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 274877906944, 2920666982925840541053351987511296, 649037107316853453567411552780288, 1298074214633706907134823105560576, 2596148429267413814269646211121152, 0, 0, 0, 0, 703687441776640, 0, 562949953421312, 0, 2251799813685248, 0, 0, 36911502545928585216, 36028797018963968, 360287970189639680, 0, 288230376151711744, 0, 0, 0, 0, 9223372036854775808, 0, 36893488147419103232, 73786976294838206464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689644016485492497344686985314320, 0, 1460422623145748817906468730699808, 2920845246291497635812937461399616, 649076721398110585736208324755472, 1298153442796221171472416649510944, 2596306885592442342944833299021888, 0, 0, 0, 0, 0, 0, 0, 689601926524156794415340415090688, 0, 1460333491462920270526675993755648, 2920666982925840541053351987511296, 649037107316853453567411552780288, 1298074214633706907134823105560576, 2596148429267413814269646211121152, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[21]? = some (.coordinate entry) := rfl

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

end OriginalBitwiseWitness021
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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
    List (BaseCocycleCoordinateWitness 13 121 34) :=
  (certificate.witnesses.toList.drop 21).take 1

theorem originalWitnessesChecked021To022 :
    (originalWitnessWindow021To022).all originalWitnessChecker = true :=
  OriginalBitwiseWitness021.archivedCoordinatePassed

#print axioms originalWitnessesChecked021To022

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness022
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[4, 5, 18, 24], [1, 2, 7, 8, 9, 11, 12, 13, 19, 21, 22, 27, 29, 31, 32, 51, 53, 54, 59, 60, 63, 65, 67, 68, 70, 71, 85, 86, 88, 89], #[0, 2, 4, 0, 0, 0, 0, 128, 618972381978853076879016192, 536871424, 0, 2048, 4294971392, 36893488147419111424, 0, 0, 0, 0, 0, 524288, 0, 4297064448, 541065216, 0, 0, 0, 0, 671088640, 0, 536870912, 0, 6442450944, 4294967296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251799813685248, 0, 696341273259955108492345344, 36911502545928585216, 0, 0, 0, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 46116860184273879040, 0, 36893488147419103232, 0, 1044515894384400784187982210, 696343929591101722667778306, 0, 928458572968279615318524288, 618972381978853076879016192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1044511909887680862924832768, 696341273259955108492345344, 0, 928455031193417463084613632, 618970020795611642056409088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness023
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 121 34 := ⟨[14, 16, 23, 25, 28, 29], [2, 3, 4, 5, 6, 7, 9, 10, 35, 38, 39, 40, 41, 42, 43, 46, 51, 54, 55, 56, 57, 59, 61, 62, 67, 69, 70, 72, 79, 81, 82, 84, 85, 87, 88, 90, 91, 93, 94, 95, 96, 97, 105, 107, 108, 109, 110, 111], #[0, 0, 4, 8, 16, 32, 2596306885592442342944833299021888, 128, 0, 2305843009213694464, 4722366482869645214720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 1460333491462920270526675993755648, 549755813888, 649037107316853453567411552780288, 1298074214633706907134823105560576, 2596148429267413814269646211121152, 24178516392371748331323392, 0, 0, 19342813113904435539476480, 0, 0, 0, 0, 2251799813685248, 0, 0, 18014398509481984, 1392682548843767624707866624, 216172782113783808, 144115188075855872, 0, 576460752303423488, 0, 2305843009213693952, 1237940043897066293326512128, 0, 0, 0, 0, 6640827866535438582920, 0, 5312662293228350866440, 5902958103587056518272, 0, 4722366482869645214720, 0, 0, 0, 0, 0, 0, 27200830941408871023902720, 0, 21760664753134243644702720, 24178516392371748331323392, 0, 19342813113904435539476480, 1740853185469241579326668800, 0, 1392682548843767624707866624, 1547425054294872114354716672, 0, 1237940043897066293326512128, 689644016485492497344686985314320, 0, 1460422623145748817906468730699808, 2920845246291497635812937461399616, 649076721398110585736208324755472, 1298153442796221171472416649510944, 2596306885592442342944833299021888, 0, 0, 0, 0, 0, 0, 0, 689601926524156794415340415090688, 0, 1460333491462920270526675993755648, 2920666982925840541053351987511296, 649037107316853453567411552780288, 1298074214633706907134823105560576, 2596148429267413814269646211121152, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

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
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171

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

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial171
