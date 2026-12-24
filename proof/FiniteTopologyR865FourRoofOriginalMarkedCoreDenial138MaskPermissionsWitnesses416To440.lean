module

public import R865MarkedCore138Part005
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial138MaskPermissionsTreeWindow011

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 10, 11, 28, 31, 32], [1, 3, 4, 6, 7, 9, 22, 24, 26, 29, 30, 35, 37, 39, 40, 42, 43, 45, 61, 63, 65, 71, 73, 75, 89, 90, 91, 92, 96, 97, 98, 100, 103, 108, 109, 110, 113, 114, 115], #[0, 2, 0, 8, 1099511627792, 0, 64, 128, 0, 583827902084583835662047948631444332, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 0, 20769345890492673241694390611607552, 0, 0, 536870912, 1073741824, 0, 0, 0, 0, 34359738368, 0, 137438953472, 0, 1649267441664, 1099511627776, 0, 13194139533312, 8796093022208, 0, 581556262924424408666104214281256960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10709192117867706358125211819180036, 0, 21418384235749593650757088116211744, 0, 42836768471555911039540835116908800, 0, 0, 0, 0, 0, 10384672945239253071122890707959808, 0, 20769345890492673241694390611607552, 0, 41538691781042014881183218979045376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324519172628453287002321111220228, 21418384235749593650757088049102880, 42836768471555911039540834580037888, 583827902084583835662007782097291556, 0, 0, 0, 10384672945239253071122890703765504, 20769345890492673241694390544498688, 41538691781042014881183218442174464, 0, 581556262924424408666064047747104768, 0, 0, 581556262924424408666064047747104768, 0, 0, 0, 0, 10709192117867706358125211814985732, 21418384235749593650757088049102880, 42836768471555911039540834580037888, 0, 0, 10384672945239253071122890703765504, 20769345890492673241694390544498688, 41538691781042014881183218442174464, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035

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
    ((certificate.witnesses.toList.drop 35).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 35).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness035

def originalWitnessWindow035To036 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[3, 22, 28, 30], [2, 3, 5, 6, 9, 11, 12, 15, 16, 19, 21, 35, 38, 39, 41, 45, 61, 62, 63, 64, 65, 67, 69, 77, 78, 79, 80, 89, 91, 92, 93, 94, 100, 103, 108, 110, 111, 112], #[0, 0, 4, 9520436097599833462800748, 0, 6346957398403256229560612, 9411070861506193208382914438434880, 0, 0, 512, 0, 2099200, 4096, 0, 0, 2129920, 7788474998363922161685290454945792, 0, 0, 2621440, 0, 2097152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 6346860552996869254414336, 9520290829490253000081408, 0, 6346860552996869254414336, 0, 0, 0, 10141204801825835247157997731840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39199331156632797248, 6346957398400782328398080, 9520436097596775446085952, 6346957398400782328398080, 9411060339015859282650577795874880, 0, 7788465094843607878643091261947904, 0, 7788465094843607878643091261947904, 0, 0, 0, 0, 0, 0, 0, 9520290829487194983366656, 6346860552994395353251840, 9520290829487194983366656, 6346860552994395353251840, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 9411070861505416139288809423503360, 10146156561982976733073222139904, 7788474998363184291922342072811520, 7788474998363184291922342072811520, 0, 0, 0, 0, 0, 11408855402054064613470328848384, 0, 0, 10141204801825835211973625643008, 0, 0, 0, 0, 9411060339015082213556472780947456, 0, 9411060339015082213556472780947456, 7788465094842870008880142879817728, 7788465094842870008880142879817728, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036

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
    ((certificate.witnesses.toList.drop 36).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 36).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness036

def originalWitnessWindow036To037 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 10, 31, 34], [1, 3, 4, 6, 7, 22, 24, 26, 29, 30, 35, 37, 39, 40, 42, 61, 63, 65, 71, 73, 77, 81, 89, 90, 91, 96, 97, 100, 102, 108, 109, 110, 113, 114, 116, 118], #[0, 2, 0, 8, 1099511627792, 0, 64, 1073741952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 0, 20769345890492673241694390611607552, 0, 0, 1610612736, 1073741824, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 0, 1649267441664, 1099511627776, 0, 332312069555883436061267517163700224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324519172628453287002321111220228, 0, 21418384235749593650757088049102880, 0, 333610146246397332219620735255052544, 0, 0, 0, 0, 0, 31154018835731926312817281248264192, 0, 20769345890492673241694390544498688, 0, 0, 0, 415390086943494253529508317906337792, 0, 0, 0, 332312069555883436061263119117189120, 0, 0, 0, 0, 0, 0, 0, 324519172628453287002321111220228, 21418384235749593650757088049102880, 333610146246397332219620735255052544, 0, 0, 0, 0, 31154018835731926312817281248264192, 20769345890492673241694390544498688, 0, 0, 415390086943494253529508317906337792, 0, 332312069555883436061263119117189120, 0, 0, 0, 0, 0, 324519172628453287002321111220228, 21418384235749593650757088049102880, 333610146246397332219620735255052544, 0, 0, 31154018835731926312817281248264192, 20769345890492673241694390544498688, 0, 415390086943494253529508317906337792, 0, 332312069555883436061263119117189120, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 10, 23, 31], [1, 2, 3, 4, 6, 7, 8, 22, 24, 26, 29, 30, 35, 37, 38, 39, 40, 42, 44, 61, 62, 63, 65, 66, 71, 73, 77, 78, 81, 82, 89, 90, 96, 97, 108, 109, 113, 114], #[0, 2, 417012682806636602974872687561670980, 8, 1099511627792, 0, 64, 1073741952, 333610146246397332219625133301563712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 0, 20769345890492673241694390611607552, 0, 0, 1610612736, 1073741824, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 415390086943494253529512750312587264, 1649267441664, 1099511627776, 0, 332312069555883436061267517163700224, 0, 332312069555883436061267517163700224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324519172628453287002321111220228, 417012682806636602974868255155421444, 21418384235749593650757088049102880, 0, 333610146246397332219620735255052544, 333610146246397332219620735255052544, 0, 0, 0, 0, 31154018835731926312817281248264192, 0, 20769345890492673241694390544498688, 0, 0, 0, 415390086943494253529508317906337792, 415390086943494253529508317906337792, 0, 0, 332312069555883436061263119117189120, 332312069555883436061263119117189120, 0, 0, 0, 0, 0, 0, 32127576353617300008882299935391788, 21418384235749593650757088116211752, 0, 0, 0, 0, 0, 31154018835731926312817281319567360, 20769345890492673241694390611607552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32127576353617300008882299864088612, 21418384235749593650757088049102880, 0, 0, 0, 31154018835731926312817281248264192, 20769345890492673241694390544498688, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 10, 12, 27, 31, 33], [1, 3, 4, 6, 7, 9, 10, 22, 24, 26, 29, 30, 32, 35, 37, 39, 40, 45, 46, 61, 63, 71, 73, 77, 79, 89, 90, 92, 96, 97, 99, 100, 101, 108, 109, 113, 114, 116, 117], #[0, 2, 0, 8, 1099511627792, 0, 14717814490, 9814672530, 0, 512, 70368744178688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 9814671360, 0, 20769345890473783775762911762317312, 0, 0, 14717812736, 9814671360, 0, 633825300114114700752646569984, 0, 0, 34359738368, 0, 137438953472, 0, 549755813888, 1099511627776, 0, 0, 0, 0, 105553116266496, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 973557517885350637634926478884872, 0, 649038345256901962318623795052552, 0, 0, 0, 0, 0, 0, 0, 31154018835708314480402932787314688, 0, 20769345890473783775762911762317312, 0, 0, 0, 249234052162227989494928006902185984, 0, 166156034774919403481586740284620800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 649038345256892738946586940276736, 0, 638777060271256221847948099584, 0, 0, 0, 79228162514264337593543950336, 20769345890464339042797172404781056, 0, 633825300114114700748351602688, 249234052161472410857668313912180736, 166156034774314940571778875941453824, 0, 0, 0, 0, 0, 0, 973557517885339108419880410415104, 649038345256892738946586940276736, 0, 0, 0, 31154018835696508564195758607171584, 20769345890464339042797172404781056, 0, 249234052161472410857668313912180736, 166156034774314940571778875941453824, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 11, 12, 27, 28, 32], [1, 6, 7, 9, 10, 22, 24, 29, 30, 32, 35, 37, 42, 43, 45, 46, 61, 65, 71, 75, 89, 91, 92, 96, 98, 99, 100, 103, 108, 110, 113, 115], #[0, 2, 0, 0, 0, 0, 64, 128, 0, 512, 70368744178688, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 0, 0, 0, 0, 536870912, 1073741824, 0, 633825300114114700752646569984, 0, 0, 34359738368, 0, 137438953472, 0, 0, 0, 0, 13194139533312, 8796093022208, 0, 35184372088832, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53545960589343258768794947520823360, 0, 0, 0, 42836768471480279388838623807799360, 0, 0, 0, 0, 0, 51923364726200987722097323537334272, 0, 0, 0, 41538691780966457017457302508142592, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 42836768471442463563487518690115584, 4951760157141521099596496896, 0, 0, 0, 79228162514264337593543950336, 0, 41538691780928678085594344809562112, 633825300114114700748351602688, 11408855402054064613470328848384, 0, 0, 10141204801825835211973625643008, 0, 0, 0, 0, 53545960589303079454359398362644480, 0, 42836768471442463563487518690115584, 0, 0, 51923364726160847606992931011952640, 0, 41538691780928678085594344809562112, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[2, 11, 28, 30], [1, 6, 7, 9, 10, 12, 14, 16, 19, 20, 35, 37, 42, 43, 45, 61, 65, 67, 69, 89, 91, 92, 93, 94, 100, 103, 108, 110, 111, 112], #[0, 2, 0, 0, 0, 0, 64, 8796093022336, 0, 512, 1049600, 0, 4096, 0, 1064960, 0, 5192316665576046490425253420924928, 0, 0, 1572864, 1048576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 8933531975680, 0, 0, 0, 0, 13194139533312, 8796093022208, 0, 10141204801825835247157997731840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9411070861506193208382914438434880, 0, 0, 0, 6490393356089868861806574720581696, 0, 7788474998363922161685290454945792, 0, 5192316665576046490425253420924928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 6490393356089241672508068595761152, 10146156561982976733073222139904, 7788474998363184291922342072811520, 5192316665575456194614894715207680, 0, 0, 0, 0, 0, 11408855402054064613470328848384, 0, 0, 10141204801825835211973625643008, 0, 0, 0, 0, 9411070861505416139288809423503360, 0, 6490393356089241672508068595761152, 7788474998363184291922342072811520, 5192316665575456194614894715207680, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 8, 17, 25], [1, 2, 6, 7, 8, 9, 10, 11, 22, 24, 25, 29, 30, 32, 34, 48, 50, 51, 55, 57, 58, 59, 61, 62, 65, 66, 83, 84, 87, 88], #[0, 2, 4, 0, 0, 0, 64, 1073741952, 309485083752436551638843648, 512, 576460752303424512, 17179871232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 1090519040, 17213423616, 0, 0, 0, 1610612736, 1073741824, 0, 21474836480, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 577586652210266112, 328827823081546123409620992, 0, 0, 0, 464227514912161588181991424, 0, 309485009965460256800636928, 864691128455135232, 576460752303423488, 0, 493241852183439433063727428, 328827901480208436675215620, 0, 0, 464227625592626030439301440, 309485083752436551638843648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 493241734585445963165335552, 328827823081546123409620992, 0, 0, 464227514912161588181991424, 309485009965460256800636928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[6, 8, 16, 17, 18, 19], [1, 2, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 22, 24, 25, 29, 30, 32, 34, 48, 50, 51, 55, 56, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70], #[0, 2, 4, 0, 0, 0, 64, 128, 314397525486259294406181120, 512, 576460752303424512, 2048, 501071388238107017344291140, 0, 0, 334047592183323160645763332, 471596288193355746006860096, 0, 314397525486259294406181120, 0, 0, 0, 4194304, 0, 1090519040, 17213423616, 0, 0, 0, 1610612736, 1073741824, 0, 21474836480, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 1125899906842624, 1155173304420532224, 0, 0, 0, 108086391056891904, 72057594037927936, 0, 288230376151711744, 576460752303423488, 1152921504606846976, 501071388238107017344291140, 334047592183323160645763332, 0, 0, 471596288193355746006860096, 314397525486259294406181120, 501071388238107017344291140, 334047592183323160645763332, 471596288193355746006860096, 314397525486259294406181120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[2, 6, 8, 19], [1, 2, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 24, 25, 29, 30, 32, 34, 61, 62, 65, 66, 67, 68, 69, 70], #[0, 2, 4, 0, 0, 0, 64, 1073741952, 1254378597012249772288, 512, 1049600, 17179871232, 4096, 0, 1064960, 1475739525896764424192, 1770887431076117282816, 0, 1180591620717411565568, 1572864, 1048576, 0, 4194304, 0, 1090519040, 17213423616, 0, 0, 0, 1610612736, 1073741824, 0, 21474836480, 0, 17179869184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2331207282315044950340, 1554138188210030018820, 0, 0, 1881567895518374592832, 1254378597012249772288, 2213609288845146558464, 1475739525896764424192, 1770887431076117282816, 1180591620717411565568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[16, 18, 19, 26, 29, 30], [1, 2, 6, 7, 8, 9, 11, 12, 15, 16, 18, 19, 48, 50, 51, 55, 56, 58, 60, 61, 62, 65, 66, 67, 68, 69, 70, 89, 91, 92, 93, 94, 95, 104, 107, 108, 110, 111, 112], #[0, 4654711596932129000074866832512647662, 4, 0, 0, 0, 39199331156632797248, 4654650747846407986109347405576012224, 1554138188210029986048, 512, 0, 1152921504606849024, 4096, 0, 0, 1475739525896764424192, 737869762948382130176, 0, 1475739525896764391424, 39614081257132168796772499456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 4652439962723729730220444197758959616, 1155173304420532224, 0, 0, 0, 4652379115494918775182995183171010560, 4652379115494918775182995183171010560, 0, 288230376151711744, 0, 1152921504606846976, 777069094105014931520, 1554138188210030018816, 0, 0, 777069094105014927424, 1554138188210029986048, 737869762948382134272, 1475739525896764424192, 737869762948382130176, 1475739525896764391424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 9411060339015082213556472780947456, 4951760157141521099596496896, 9903520314283042199192993792, 7788465094842870008880142879817728, 39614081257132168796771975168, 0, 0, 0, 0, 0, 0, 0, 0, 182541686432865033815525261574144, 0, 0, 162259276829213363391578010288128, 9411070242535396496598671973941248, 0, 9411060339015082213556472780947456, 7788474998363184291922342072811520, 7788465094842870008880142879817728, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[2, 6, 27, 30], [1, 6, 7, 9, 10, 12, 14, 16, 19, 20, 22, 24, 29, 30, 32, 61, 65, 67, 69, 89, 91, 92, 93, 94, 96, 99, 108, 110, 111, 112], #[0, 2, 0, 0, 0, 0, 64, 1073741952, 0, 512, 1049600, 0, 4096, 0, 1064960, 0, 5192316665576046490425253420924928, 0, 0, 1572864, 1048576, 0, 4194304, 0, 1090519040, 0, 0, 0, 0, 1610612736, 1073741824, 0, 633825300114114700752646569984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9411070861506193208382914438434880, 0, 0, 0, 6490393356089868861806574720581696, 0, 7788474998363922161685290454945792, 0, 5192316665576046490425253420924928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 6490393356089241672508068595761152, 638777060271256221847948099584, 7788474998363184291922342072811520, 5192316665575456194614894715207680, 0, 713053462628379038341895553024, 0, 0, 633825300114114700748351602688, 0, 0, 0, 0, 0, 0, 0, 0, 9411070861505416139288809423503360, 0, 6490393356089241672508068595761152, 7788474998363184291922342072811520, 5192316665575456194614894715207680, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness047
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[3, 21, 27, 30], [2, 6, 8, 9, 11, 12, 15, 16, 19, 21, 22, 25, 29, 31, 32, 61, 62, 65, 66, 67, 69, 71, 72, 75, 76, 89, 91, 92, 93, 94, 96, 99, 108, 110, 111, 112], #[0, 0, 4, 0, 0, 0, 39199331156632797248, 0, 99266541546651672117504, 512, 0, 2099200, 4096, 0, 0, 2129920, 7788465094843607878643091261947904, 0, 0, 2621440, 0, 2097152, 4194304, 0, 0, 99169696140264998961152, 0, 0, 0, 148754544210396508585984, 0, 99169696140264696971264, 633825300114114700752646569984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39199331156632797248, 99266541546651672117504, 0, 0, 39199331156632797248, 99266541546651672117504, 7788465094843607878643091261947904, 0, 7788465094843607878643091261947904, 0, 148754544210396508585984, 99169696140264696971264, 0, 0, 148754544210396508585984, 99169696140264696971264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 9411060339015082213556472780947456, 638777060271256221847948099584, 7788474998363184291922342072811520, 7788465094842870008880142879817728, 0, 713053462628379038341895553024, 0, 0, 633825300114114700748351602688, 0, 0, 0, 0, 0, 0, 0, 0, 9411060339015082213556472780947456, 0, 9411060339015082213556472780947456, 7788465094842870008880142879817728, 7788465094842870008880142879817728, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[47]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness047
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 47).take 1

theorem originalWitnessesChecked047To048 :
    (originalWitnessWindow047To048).all originalWitnessChecker = true :=
  OriginalBitwiseWitness047.archivedCoordinatePassed

#print axioms originalWitnessesChecked047To048

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness048
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[8, 23, 28, 32], [2, 6, 8, 9, 11, 22, 25, 29, 32, 34, 35, 38, 42, 44, 45, 61, 62, 65, 66, 71, 75, 77, 78, 81, 82, 89, 91, 92, 96, 98, 100, 103, 108, 110, 113, 115], #[0, 0, 4, 0, 0, 0, 48422703193487573064, 0, 6346957398402981351653664, 512, 0, 17179871232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 17213423616, 0, 0, 0, 72692631388512257233522641751506944, 0, 0, 21474836480, 0, 17179869184, 34359738368, 0, 0, 6346860552996869254414336, 0, 0, 0, 9520290829489943762436096, 0, 6346860552996594376507392, 10141204801825835247157997731840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48422703193487573064, 6346957398402981351653664, 0, 0, 48422703193487573064, 6346957398402981351653664, 0, 0, 0, 0, 72692631388512257233522641751506944, 0, 0, 0, 72692631388512257233522641751506944, 0, 9520290829489943762436096, 6346860552996594376507392, 0, 0, 9520290829489943762436096, 6346860552996594376507392, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 74964264977891777329075426714189824, 10146156561982976733073222139904, 0, 0, 0, 72692710616625186649790103416733696, 0, 72692631388462672385452509872783360, 0, 11408855402054064613470328848384, 0, 0, 10141204801825835211973625643008, 0, 0, 0, 0, 74964264977891777329075426714189824, 0, 74964264977891777329075426714189824, 0, 0, 72692631388462672385452509872783360, 0, 72692631388462672385452509872783360, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[48]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness048
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 48).take 1

theorem originalWitnessesChecked048To049 :
    (originalWitnessWindow048To049).all originalWitnessChecker = true :=
  OriginalBitwiseWitness048.archivedCoordinatePassed

#print axioms originalWitnessesChecked048To049

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness049
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[13, 21, 27, 33], [2, 3, 6, 8, 9, 11, 22, 25, 29, 31, 32, 35, 38, 39, 45, 47, 61, 62, 63, 65, 66, 71, 72, 75, 76, 77, 79, 89, 90, 92, 96, 99, 100, 101, 108, 109, 116, 117], #[0, 0, 4, 583817755921674895286735697319297096, 0, 0, 148899812319977344598380, 0, 99266541546651974107428, 512, 0, 140737488357376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4194304, 0, 0, 99169696140264998961152, 0, 0, 0, 148754544210396881879040, 0, 99169696140264998961152, 633825300114114700752646569984, 0, 0, 34359738368, 0, 0, 141012366262272, 581546121713275722277719449540755456, 0, 0, 0, 0, 0, 175921860444160, 0, 140737488355328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48422703193487573064, 99266541546651940552992, 583816487652104647414644028806791240, 0, 148899812319977306849640, 99266541546651940552992, 0, 0, 0, 0, 148754544210396844130304, 99169696140264965406720, 0, 0, 148754544210396844130304, 99169696140264965406720, 581544854062675494048317918477811712, 0, 581544854062675494048317918477811712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 583817755918501416587539120086056960, 0, 638777060271256221847948099584, 0, 0, 0, 713053462628379038341895553024, 0, 0, 633825300114114700748351602688, 581546121710102292001226065795088384, 581546121710102292001226065795088384, 0, 0, 0, 0, 0, 0, 583816487648931168715447485933289472, 583816487648931168715447485933289472, 0, 0, 0, 0, 0, 0, 581544854059502063771824569091883008, 581544854059502063771824569091883008, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[49]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness049
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 49).take 1

theorem originalWitnessesChecked049To050 :
    (originalWitnessWindow049To050).all originalWitnessChecker = true :=
  OriginalBitwiseWitness049.archivedCoordinatePassed

#print axioms originalWitnessesChecked049To050

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness050
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[15, 18, 22, 28, 29, 33], [1, 2, 3, 4, 5, 9, 11, 35, 38, 39, 41, 45, 48, 50, 51, 52, 53, 58, 60, 61, 62, 63, 64, 77, 78, 79, 80, 89, 90, 92, 100, 101, 103, 104, 107, 108, 109, 116, 117], #[0, 4654711596932129000083874031767388670, 4, 48422703193487573064, 4654691313903555328767100772369302008, 6346957398402981351653664, 0, 0, 0, 512, 0, 1152921504606849024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 6346860552996869254414336, 3173430276493349385928704, 0, 6346860552996594376507392, 0, 0, 0, 10141204801825835247157997731840, 0, 0, 281474976710656, 0, 4652439962723729730229451397013700608, 1155173304420532224, 4652419680314126078555368275065176064, 4652419680314126078555368275065176064, 0, 0, 0, 0, 288230376151711744, 0, 1152921504606846976, 3173478699196577233240136, 6346957398403256229560608, 3173478699196542873501768, 6346957398402981351653664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3173430276493383745667072, 6346860552996869254414336, 3173430276493349385928704, 6346860552996594376507392, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 583816487648931168715447485933289472, 0, 4951760157141521099596496896, 0, 0, 0, 0, 0, 0, 0, 1267650600228229401496703205376, 581544854059502063771824569091883008, 0, 10141204801825835211973625643008, 182541686432865033815525261574144, 0, 0, 162259276829213363391578010288128, 583817755299531396944848982636494848, 583816487648931168715447485933289472, 0, 0, 0, 0, 0, 0, 581546121710102292001226065795088384, 581544854059502063771824569091883008, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[50]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness050
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 50).take 1

theorem originalWitnessesChecked050To051 :
    (originalWitnessWindow050To051).all originalWitnessChecker = true :=
  OriginalBitwiseWitness050.archivedCoordinatePassed

#print axioms originalWitnessesChecked050To051

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[3, 6, 15, 20, 29, 30], [1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 16, 19, 21, 22, 24, 25, 26, 28, 29, 30, 48, 50, 52, 53, 58, 61, 62, 63, 64, 65, 67, 69, 71, 72, 73, 74, 89, 91, 92, 93, 94, 104, 107, 108, 110, 111, 112], #[0, 2, 4, 8, 9007199254741008, 18907912675552558841888, 64, 1073741952, 0, 512, 0, 2099200, 4096, 0, 0, 2129920, 5192316665576046490425253420924928, 0, 0, 2621440, 0, 2097152, 4194304, 0, 1090519040, 23611832414348528058368, 28334198897218206826496, 0, 18889465931478849290240, 1610612736, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 10133099161583616, 0, 13510798882111488, 9007199254740992, 0, 0, 0, 0, 162259276829213651621954161999872, 0, 0, 2305843009213693952, 23634890844440363008000, 28361869013328435609600, 18907912675552290406400, 6490371073169161724961626536280064, 0, 7788445287802979312558692875894784, 0, 5192296858535417924340855034871808, 0, 35417748621522339102720, 23611832414348226068480, 28334198897217871282176, 18889465931478580854784, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 618970019642690137449562112, 0, 6490393356089241672508068595761152, 162264228589370504912677606785024, 7788474998363184291922342072811520, 5192316665575456194614894715207680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 182541686432865033815525261574144, 0, 0, 162259276829213363391578010288128, 9411038056094375076711524596711424, 0, 6490371073168534535663120411525120, 7788445287802241442795744493830144, 5192296858534827628530496329220096, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[51]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness051
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness051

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
    ((certificate.witnesses.toList.drop 51).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 51).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness051

def originalWitnessWindow051To052 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 51).take 1

theorem originalWitnessesChecked051To052 :
    (originalWitnessWindow051To052).all originalWitnessChecker = true :=
  OriginalBitwiseWitness051.archivedCoordinatePassed

#print axioms originalWitnessesChecked051To052

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[13, 25, 29, 34], [2, 6, 8, 9, 11, 35, 38, 42, 45, 47, 48, 51, 55, 57, 58, 61, 62, 65, 66, 77, 81, 83, 84, 87, 88, 89, 91, 92, 100, 102, 104, 107, 108, 110, 116, 118], #[0, 0, 4, 0, 0, 0, 48422703193487573064, 0, 406199172398051376261759264, 512, 0, 140737488357376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 141012366262272, 0, 0, 0, 581544854062675494048317918477811712, 0, 0, 175921860444160, 0, 140737488355328, 281474976710656, 0, 0, 406199075554896789100298240, 0, 0, 0, 609298613288435087283585024, 0, 406199075552644989286612992, 162259276829213651621954161999872, 0, 0, 48422703193487573064, 406199172398051376261759264, 0, 0, 48422703193487573064, 406199172398051376261759264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 581544854062675494048317918477811712, 0, 0, 0, 581544854062675494048317918477811712, 0, 609298613288435087283585024, 406199075552644989286612992, 0, 0, 609298613288435087283585024, 406199075552644989286612992, 618970019642690137449562112, 0, 583816487648931168715447485933289472, 162264228589370504912677606785024, 0, 0, 0, 0, 0, 0, 0, 581546121710102292001226065795088384, 0, 581544854059502063771824569091883008, 0, 182541686432865033815525261574144, 0, 0, 162259276829213363391578010288128, 583816487648931168715447485933289472, 0, 583816487648931168715447485933289472, 0, 0, 0, 0, 0, 581544854059502063771824569091883008, 0, 581544854059502063771824569091883008, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[52]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness052
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness052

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
    ((certificate.witnesses.toList.drop 52).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 52).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness052

def originalWitnessWindow052To053 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 52).take 1

theorem originalWitnessesChecked052To053 :
    (originalWitnessWindow052To053).all originalWitnessChecker = true :=
  OriginalBitwiseWitness052.archivedCoordinatePassed

#print axioms originalWitnessesChecked052To053

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[11, 13, 17, 25], [1, 2, 6, 7, 8, 9, 10, 11, 35, 37, 38, 42, 43, 45, 47, 48, 50, 51, 55, 57, 58, 59, 61, 62, 65, 66, 83, 84, 87, 88], #[0, 2, 4, 0, 0, 0, 64, 8796093022336, 309485083752436551638843648, 512, 576460752303424512, 140737488357376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 8933531975680, 141012366262272, 0, 0, 0, 13194139533312, 8796093022208, 0, 175921860444160, 0, 140737488355328, 281474976710656, 0, 577586652210266112, 328827823081546123409620992, 0, 0, 0, 464227514912161588181991424, 0, 309485009965460256800636928, 864691128455135232, 576460752303423488, 0, 493241852183439433063727428, 328827901480208436675215620, 0, 0, 464227625592626030439301440, 309485083752436551638843648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 493241734585445963165335552, 328827823081546123409620992, 0, 0, 464227514912161588181991424, 309485009965460256800636928, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[53]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness053
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness053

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
    ((certificate.witnesses.toList.drop 53).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 53).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness053

def originalWitnessWindow053To054 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 53).take 1

theorem originalWitnessesChecked053To054 :
    (originalWitnessWindow053To054).all originalWitnessChecker = true :=
  OriginalBitwiseWitness053.archivedCoordinatePassed

#print axioms originalWitnessesChecked053To054

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[10, 16, 23, 35], [1, 2, 3, 4, 6, 7, 8, 35, 37, 38, 39, 40, 42, 44, 48, 50, 52, 55, 56, 61, 62, 63, 65, 66, 77, 78, 81, 82, 83, 85, 89, 90, 104, 105, 108, 109, 119, 120], #[0, 2, 417012682806636602974872687561670980, 8, 1099511627792, 0, 64, 72057594037928064, 333610146246397332219625133301563712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 1236950581248, 415390086943494253529512750312587264, 1649267441664, 1099511627776, 0, 332312069555883436061267517163700224, 0, 332312069555883436061267517163700224, 0, 0, 0, 281474976710656, 0, 73183493944770560, 0, 1329268560720180054950177353691561984, 0, 0, 108086391056891904, 72057594037927936, 0, 0, 0, 0, 324519172628453287002321111220228, 417012682806636602974868255155421444, 1329917599065436975354736451568795680, 0, 333610146246397332219620735255052544, 333610146246397332219620735255052544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 415390086943494253529508317906337792, 415390086943494253529508317906337792, 0, 0, 332312069555883436061263119117189120, 332312069555883436061263119117189120, 1993902841051255862741004131462283264, 0, 1329268560720180054945673754064191488, 0, 0, 0, 1994876398569141236441854224682188844, 1329917599065436975359240051196166184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1993902841051255862745789206066364416, 1329268560720180054950177353691561984, 0, 0, 1994876398569141236437069150078107684, 1329917599065436975354736451568795680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1993902841051255862741004131462283264, 1329268560720180054945673754064191488, 0]⟩

theorem originalAddress : certificate.witnesses[54]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness054
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness054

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
    ((certificate.witnesses.toList.drop 54).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 54).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness054

def originalWitnessWindow054To055 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 54).take 1

theorem originalWitnessesChecked054To055 :
    (originalWitnessWindow054To055).all originalWitnessChecker = true :=
  OriginalBitwiseWitness054.archivedCoordinatePassed

#print axioms originalWitnessesChecked054To055

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness055
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 122 37 := ⟨[18, 19, 26, 35], [2, 3, 6, 8, 9, 11, 12, 15, 16, 18, 19, 48, 51, 52, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 83, 85, 89, 90, 92, 93, 95, 104, 105, 108, 109, 119, 120], #[0, 0, 4, 4654711596525929827601380162492432456, 0, 0, 2331207282315044950340, 0, 1554138188210030018820, 512, 0, 1152921504606849024, 4096, 0, 0, 1475739525896764424192, 2213609288845146558464, 0, 1475739525896764424192, 39614081257132168796772499456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976710656, 0, 0, 1155173304420532224, 4652439962317530654592363914713890816, 0, 0, 0, 0, 0, 1441151880758558720, 0, 1152921504606846976, 39199331156632797248, 1554138188210029986048, 4654650747440208813657252833785806912, 0, 2331207282315044913472, 1554138188210029986048, 2213609288845146521600, 1475739525896764391424, 2213609288845146521600, 1475739525896764391424, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4652379115088719699576306998355951616, 0, 4652379115088719699576306998355951616, 0, 0, 0, 618970019642690137449562112, 4654711596322830241442605396031176704, 0, 44565841414273689896368472064, 49517601571415210995964968960, 0, 39614081257132168796771975168, 0, 0, 0, 0, 0, 0, 0, 0, 4652439962114431116856292341740208128, 4652439962114431116856292341740208128, 0, 0, 4654650747237109227503263141928632320, 4654650747237109227503263141928632320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4652379114885620161845020499986350080, 4652379114885620161845020499986350080, 0]⟩

theorem originalAddress : certificate.witnesses[55]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 122) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 122).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness055
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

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
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 55).take 1

theorem originalWitnessesChecked055To056 :
    (originalWitnessWindow055To056).all originalWitnessChecker = true :=
  OriginalBitwiseWitness055.archivedCoordinatePassed

#print axioms originalWitnessesChecked055To056

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow056To080 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 56).take 24

theorem originalWitnessesChecked056To080 :
    (originalWitnessWindow056To080).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked056To080

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow080To104 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 80).take 24

theorem originalWitnessesChecked080To104 :
    (originalWitnessWindow080To104).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked080To104

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow104To128 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 104).take 24

theorem originalWitnessesChecked104To128 :
    (originalWitnessWindow104To128).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked104To128

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow128To152 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 128).take 24

theorem originalWitnessesChecked128To152 :
    (originalWitnessWindow128To152).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked128To152

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow152To176 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 152).take 24

theorem originalWitnessesChecked152To176 :
    (originalWitnessWindow152To176).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked152To176

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow176To200 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 176).take 24

theorem originalWitnessesChecked176To200 :
    (originalWitnessWindow176To200).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked176To200

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow200To224 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 200).take 24

theorem originalWitnessesChecked200To224 :
    (originalWitnessWindow200To224).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked200To224

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow224To248 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 224).take 24

theorem originalWitnessesChecked224To248 :
    (originalWitnessWindow224To248).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked224To248

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow248To272 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 248).take 24

theorem originalWitnessesChecked248To272 :
    (originalWitnessWindow248To272).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked248To272

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow272To296 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 272).take 24

theorem originalWitnessesChecked272To296 :
    (originalWitnessWindow272To296).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked272To296

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow296To320 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 296).take 24

theorem originalWitnessesChecked296To320 :
    (originalWitnessWindow296To320).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked296To320

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow320To344 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 320).take 24

theorem originalWitnessesChecked320To344 :
    (originalWitnessWindow320To344).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked320To344

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow344To368 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 344).take 24

theorem originalWitnessesChecked344To368 :
    (originalWitnessWindow344To368).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked344To368

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow368To392 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 368).take 24

theorem originalWitnessesChecked368To392 :
    (originalWitnessWindow368To392).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked368To392

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow392To416 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 392).take 24

theorem originalWitnessesChecked392To416 :
    (originalWitnessWindow392To416).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked392To416

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow416To440 :
    List (BaseCocycleCoordinateWitness 12 122 37) :=
  (certificate.witnesses.toList.drop 416).take 24

theorem originalWitnessesChecked416To440 :
    (originalWitnessWindow416To440).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked416To440

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial138
