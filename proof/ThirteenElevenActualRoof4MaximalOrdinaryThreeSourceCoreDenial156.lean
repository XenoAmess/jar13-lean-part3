module

public import R865MarkedCore156Part004
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial156MaskPermissionsTreeWindow011
public import FiniteTopologyR865OriginalBaseCocycleDenialOfVerifiedWindows
public import R865MarkedCore156Part005

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[11, 18, 24, 35], [1, 3, 7, 8, 10, 11, 13, 19, 20, 23, 27, 35, 37, 39, 43, 46, 59, 60, 62, 63, 64, 67, 68, 71, 72, 75, 78, 83, 84, 86, 91, 94, 95, 96, 103, 106, 111, 114], #[0, 2, 0, 8, 0, 0, 0, 128, 1213666632841576825487616, 0, 70368744178688, 1934281196091262704822658, 0, 1289520797394175142142210, 0, 0, 0, 0, 0, 1820499949262365238231424, 1213666632841576825487616, 0, 0, 24916963961073331201456948646021128, 0, 0, 0, 22148412409842961067961732137254920, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 79228162514264337730982903808, 0, 70918499991552, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 1289520797394175142141952, 0, 22148412332471708612625464956059648, 1820499949262365238231040, 1213666632841576825487360, 0, 0, 1934281196091262704822272, 1289520797394175142141952, 0, 0, 1820499949262365238231040, 1213666632841576825487360, 0, 0, 24916963874030672189203648067176448, 0, 0, 22148412332471708612625464956059648, 0, 0, 0, 0, 9671406556917033397649408, 79247505327378171660339249152, 0, 22148412409539544409751338870636544, 0, 0, 0, 0, 24916963960731987460970256229466112, 0, 0, 22148412409539544409751338870636544, 118842243771396506390315925504, 79228162514264337593543950336, 0, 0, 0, 0, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280]⟩

theorem originalAddress : certificate.witnesses[34]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness034
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness034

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
    ((certificate.witnesses.toList.drop 34).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 34).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness034

def originalWitnessWindow034To035 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 34).take 1

theorem originalWitnessesChecked034To035 :
    (originalWitnessWindow034To035).all originalWitnessChecker = true :=
  OriginalBitwiseWitness034.archivedCoordinatePassed

#print axioms originalWitnessesChecked034To035

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness035
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[1, 8, 25, 32], [2, 3, 4, 5, 6, 11, 14, 15, 16, 17, 35, 38, 39, 40, 42, 59, 62, 67, 70, 83, 85, 86, 87, 90, 95, 97, 103, 106, 107, 110], #[0, 0, 4, 8, 16, 131104, 4398046511168, 0, 0, 0, 0, 2048, 0, 0, 147456, 1298075452574926784133616392765440, 196608, 131072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 158456325028528675461965807616, 4947802324992, 5497558138880, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1551605814405889349458152382302216, 0, 0, 1379205168360790532851691006492680, 0, 0, 0, 0, 1460334884146792632150318441859072, 0, 0, 1298075452574926784133616392765440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 158495010654756343320678498304, 1379205168359605329544955167768576, 1460334884145464466577011354107904, 0, 0, 1298075452573746192512898981429248, 0, 0, 0, 0, 198070406285660843983859875840, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 1551605814404555995738074563739648, 0, 0, 1379205168359605329544955167768576, 1460334884145464466577011354107904, 0, 0, 1298075452573746192512898981429248, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[35]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness035
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 35).take 1

theorem originalWitnessesChecked035To036 :
    (originalWitnessWindow035To036).all originalWitnessChecker = true :=
  OriginalBitwiseWitness035.archivedCoordinatePassed

#print axioms originalWitnessesChecked035To036

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness036
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[10, 23, 26, 31], [2, 3, 7, 9, 10, 11, 14, 23, 27, 31, 34, 35, 38, 39, 43, 45, 59, 61, 62, 63, 66, 67, 69, 75, 78, 79, 82, 83, 85, 86, 87, 89, 95, 98, 103, 105, 107, 109], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 35184372089344, 4854666531366307301950464, 13842757756151850667476082577393668, 0, 0, 11074206204921480533980866068627460, 0, 0, 0, 0, 0, 0, 0, 0, 5802843588273788131249288, 0, 0, 0, 5158083189576700568568840, 0, 0, 0, 5461499847787095714694272, 0, 0, 4854666531366307301950464, 34359738368, 0, 0, 35459249995776, 316912650057057350923931615232, 0, 0, 0, 43980465111040, 0, 35184372088832, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 0, 11074206166235854306312732478029824, 5158083189576700568567808, 5461499847787095714693120, 0, 0, 4854666531366307301949440, 13842757707794817882890915589146624, 0, 11074206166235854306312732478029824, 0, 0, 0, 0, 0, 5802843588273788131248128, 0, 0, 5158083189576700568567808, 5461499847787095714693120, 0, 0, 4854666531366307301949440, 9671406556917033397649408, 0, 11074206204769772204875669435318272, 316990021309512686641356996608, 13842757755962215256094586794147840, 0, 11074206204769772204875669435318272, 0, 0, 0, 0, 0, 356526731314189519170947776512, 0, 0, 316912650057057350374175801344, 0, 0, 0, 0, 13842757707605182471509419805900800, 0, 11074206166084145977207535844720640, 0, 13842757707605182471509419805900800, 0, 11074206166084145977207535844720640, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[36]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness036
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 36).take 1

theorem originalWitnessesChecked036To037 :
    (originalWitnessWindow036To037).all originalWitnessChecker = true :=
  OriginalBitwiseWitness036.archivedCoordinatePassed

#print axioms originalWitnessesChecked036To037

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness037
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[17, 19, 28, 35], [2, 3, 7, 9, 10, 11, 14, 19, 21, 23, 27, 47, 50, 51, 55, 58, 59, 61, 62, 63, 65, 67, 69, 71, 73, 75, 78, 83, 85, 86, 91, 94, 99, 101, 103, 106, 111, 114], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 2427333265683153650975232, 288230376151712768, 3223801993485437846964868, 0, 0, 2579041594788350284284420, 0, 0, 0, 0, 3034166582103942063719040, 0, 2427333265683153650975232, 0, 24916963961073331201456948646021128, 0, 0, 0, 22148412409842961067961732137254920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 2535301200456459928893313253376, 290482175965396992, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 37927082276299149936640, 0, 2579041594788350284283904, 22148412332471708612625464956059648, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 3223801993485437846964224, 0, 2579041594788350284283904, 0, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 24916963874030672189203648067176448, 0, 0, 22148412332471708612625464956059648, 0, 0, 0, 0, 9671406556917033397649408, 0, 2535339886082686471126997008384, 22148412409539544409751338870636544, 0, 0, 0, 0, 24916963960731987460970256229466112, 0, 0, 22148412409539544409751338870636544, 0, 0, 0, 0, 3169126500570573503741758013440, 0, 2535301200456458802993406410752, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280]⟩

theorem originalAddress : certificate.witnesses[37]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness037
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 37).take 1

theorem originalWitnessesChecked037To038 :
    (originalWitnessWindow037To038).all originalWitnessChecker = true :=
  OriginalBitwiseWitness037.archivedCoordinatePassed

#print axioms originalWitnessesChecked037To038

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness038
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[17, 19, 28, 32], [2, 3, 7, 9, 10, 11, 14, 15, 19, 21, 47, 50, 51, 55, 58, 59, 61, 62, 63, 65, 67, 69, 70, 71, 73, 83, 85, 86, 87, 90, 99, 101, 103, 106, 107, 110], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 2427333265683153650975232, 288230376151712768, 37927082276299149936640, 0, 0, 2579041594788350284283904, 22148412332471708612625464956059648, 0, 0, 0, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 2535301200456459928893313253376, 290482175965396992, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 37927082276299149936640, 0, 2579041594788350284283904, 22148412332471708612625464956059648, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 37927082276299149936640, 0, 2579041594788350284283904, 22148412332471708612625464956059648, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 2535339886082686471126997008384, 22148412409539544409751338870636544, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0, 0, 0, 0, 0, 3169126500570573503741758013440, 0, 2535301200456458802993406410752, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[38]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness038
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 38).take 1

theorem originalWitnessesChecked038To039 :
    (originalWitnessWindow038To039).all originalWitnessChecker = true :=
  OriginalBitwiseWitness038.archivedCoordinatePassed

#print axioms originalWitnessesChecked038To039

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness039
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[2, 7, 26, 31], [2, 3, 4, 5, 6, 11, 14, 15, 16, 18, 35, 38, 39, 40, 41, 59, 61, 67, 69, 83, 85, 86, 87, 89, 95, 98, 103, 105, 107, 109], #[0, 0, 4, 8, 16, 2199023255584, 262208, 0, 0, 0, 0, 2048, 0, 0, 649037726287463392066808196382720, 294912, 327680, 0, 262144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 2473901162496, 316912650057057350923931615232, 3298534883328, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 862003230225494083032306879055876, 0, 689602584180395266425845503246340, 0, 0, 0, 0, 0, 811297157859329240083510245476352, 0, 649037726287463392066808196382720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 689602584179802664772477583884288, 316990021309512686641356996608, 811297157858591370320561863393280, 0, 649037726286873096256449490714624, 0, 0, 0, 0, 0, 356526731314189519170947776512, 0, 0, 316912650057057350374175801344, 0, 0, 0, 0, 862003230224753330965596979855360, 0, 689602584179802664772477583884288, 0, 811297157858591370320561863393280, 0, 649037726286873096256449490714624, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[39]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness039
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 39).take 1

theorem originalWitnessesChecked039To040 :
    (originalWitnessWindow039To040).all originalWitnessChecker = true :=
  OriginalBitwiseWitness039.archivedCoordinatePassed

#print axioms originalWitnessesChecked039To040

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness040
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[1, 14, 28, 32], [2, 3, 4, 5, 6, 11, 14, 15, 16, 17, 47, 50, 51, 52, 54, 59, 62, 67, 70, 83, 85, 86, 87, 90, 99, 101, 103, 106, 107, 110], #[0, 0, 4, 8, 16, 131104, 18014398509482048, 0, 0, 0, 0, 2048, 0, 0, 147456, 1298075452574926784133616392765440, 196608, 131072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 0, 2535301200456459928893313253376, 20266198323167232, 22517998136852480, 0, 18014398509481984, 0, 0, 0, 0, 1551605814405889349458152382302216, 0, 0, 1379205168360790532851691006492680, 0, 0, 0, 0, 1460334884146792632150318441859072, 0, 0, 1298075452574926784133616392765440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 2535339886082686471126997008384, 1379205168359605329544955167768576, 1460334884145464466577011354107904, 0, 0, 1298075452573746192512898981429248, 0, 0, 0, 0, 0, 0, 0, 0, 3169126500570573503741758013440, 0, 2535301200456458802993406410752, 0, 1551605814404555995738074563739648, 0, 0, 1379205168359605329544955167768576, 1460334884145464466577011354107904, 0, 0, 1298075452573746192512898981429248, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[40]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness040
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 40).take 1

theorem originalWitnessesChecked040To041 :
    (originalWitnessWindow040To041).all originalWitnessChecker = true :=
  OriginalBitwiseWitness040.archivedCoordinatePassed

#print axioms originalWitnessesChecked040To041

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness041
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[11, 22, 25, 32], [2, 3, 7, 9, 10, 11, 15, 23, 26, 31, 33, 35, 38, 39, 43, 46, 59, 61, 62, 63, 65, 67, 70, 75, 77, 79, 81, 83, 85, 86, 87, 90, 95, 97, 103, 106, 107, 110], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 2427333265683153650975232, 70368744178688, 24916963961073331201456948646021128, 0, 0, 0, 22148412409842961067961732137254920, 0, 0, 0, 0, 0, 0, 0, 3223801993485437846964868, 0, 0, 2579041594788350284284420, 0, 0, 0, 0, 3034166582103942063719040, 0, 2427333265683153650975232, 0, 34359738368, 0, 0, 158456325028528675461965807616, 70918499991552, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 0, 2579041594788350284283904, 22148412332471708612625464956059648, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 24916963874030672189203648067176448, 0, 0, 22148412332471708612625464956059648, 0, 0, 0, 0, 3223801993485437846964224, 0, 2579041594788350284283904, 0, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 9671406556917033397649408, 0, 158495010654756343320678498304, 22148412409539544409751338870636544, 24916963960731987460970256229466112, 0, 0, 22148412409539544409751338870636544, 0, 0, 0, 0, 198070406285660843983859875840, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[41]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness041
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 41).take 1

theorem originalWitnessesChecked041To042 :
    (originalWitnessWindow041To042).all originalWitnessChecker = true :=
  OriginalBitwiseWitness041.archivedCoordinatePassed

#print axioms originalWitnessesChecked041To042

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness042
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[11, 19, 25, 35], [2, 3, 7, 9, 10, 11, 14, 19, 21, 23, 27, 35, 38, 39, 43, 46, 59, 61, 62, 63, 65, 67, 69, 71, 73, 75, 78, 83, 85, 86, 91, 94, 95, 97, 103, 106, 111, 114], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 2427333265683153650975232, 70368744178688, 3223801993485437846964868, 0, 0, 2579041594788350284284420, 0, 0, 0, 0, 3034166582103942063719040, 0, 2427333265683153650975232, 0, 24916963961073331201456948646021128, 0, 0, 0, 22148412409842961067961732137254920, 0, 0, 0, 0, 0, 0, 0, 34359738368, 0, 0, 158456325028528675461965807616, 70918499991552, 0, 0, 0, 79164837199872, 0, 0, 70368744177664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 0, 2579041594788350284283904, 22148412332471708612625464956059648, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 3223801993485437846964224, 0, 2579041594788350284283904, 0, 3034166582103942063718400, 0, 2427333265683153650974720, 0, 24916963874030672189203648067176448, 0, 0, 22148412332471708612625464956059648, 0, 0, 0, 0, 9671406556917033397649408, 0, 158495010654756343320678498304, 22148412409539544409751338870636544, 0, 0, 0, 0, 24916963960731987460970256229466112, 0, 0, 22148412409539544409751338870636544, 198070406285660843983859875840, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280]⟩

theorem originalAddress : certificate.witnesses[42]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness042
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 42).take 1

theorem originalWitnessesChecked042To043 :
    (originalWitnessWindow042To043).all originalWitnessChecker = true :=
  OriginalBitwiseWitness042.archivedCoordinatePassed

#print axioms originalWitnessesChecked042To043

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness043
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[9, 23, 26, 33], [1, 3, 7, 8, 10, 23, 25, 27, 31, 34, 35, 37, 39, 43, 44, 59, 60, 62, 63, 66, 75, 76, 78, 79, 82, 83, 84, 86, 91, 92, 95, 98, 103, 104, 111, 112], #[0, 2, 0, 8, 0, 0, 0, 128, 17592186044672, 0, 4854666531366307301950464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 0, 5537103083117927153156366239014912, 0, 5158083189576700568567808, 0, 0, 0, 5461499847787095714693120, 0, 0, 4854666531366307301949440, 34359738368, 0, 17729624997888, 0, 316912650057057350923931615232, 0, 0, 0, 26388279066624, 17592186044416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 5537103083117927153156366239014912, 0, 5158083189576700568567808, 5461499847787095714693120, 0, 0, 4854666531366307301949440, 0, 0, 0, 0, 0, 0, 0, 0, 37927082276299149936640, 5537103083117927153156366239014912, 0, 5158083189576700568567808, 5461499847787095714693120, 0, 0, 4854666531366307301949440, 9671406556917033397649408, 5537103102384886102437834717659136, 0, 316990021309512686641356996608, 0, 0, 0, 0, 8305654624563109482905651883540480, 5537103083042072988603767922360320, 0, 0, 356526731314189519170947776512, 0, 0, 316912650057057350374175801344, 0, 0, 0, 0, 8305654624563109482905651883540480, 5537103083042072988603767922360320, 0, 0, 0, 0, 0, 0, 8305654624563109482905651883540480, 5537103083042072988603767922360320, 0, 0]⟩

theorem originalAddress : certificate.witnesses[43]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness043
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 43).take 1

theorem originalWitnessesChecked043To044 :
    (originalWitnessWindow043To044).all originalWitnessChecker = true :=
  OriginalBitwiseWitness043.archivedCoordinatePassed

#print axioms originalWitnessesChecked043To044

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness044
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[4, 8, 25, 35], [2, 3, 4, 5, 6, 23, 26, 27, 28, 29, 35, 38, 39, 40, 42, 59, 62, 75, 78, 83, 85, 86, 91, 94, 95, 97, 103, 106, 111, 114], #[0, 0, 4, 8, 16, 536870944, 4398046511168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 603979776, 20769207241482170535110041130762240, 805306368, 536870912, 0, 0, 0, 0, 0, 34359738368, 0, 0, 158456325028528675461965807616, 4947802324992, 5497558138880, 0, 4398046511104, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23456629076926538569306630204162056, 0, 0, 20850336957268034283828115744489480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23365358146667441851998796263718912, 0, 0, 20769207241482170535110041130762240, 0, 0, 0, 0, 9671406556917033397649408, 0, 158495010654756343320678498304, 20850336956965798217238439889207296, 0, 0, 0, 0, 23365358146327431465232181665726464, 0, 0, 20769207241179939080206383702867968, 198070406285660843983859875840, 0, 158456325028528675187087900672, 0, 0, 0, 0, 0, 23456629076586522994393244875358208, 0, 0, 20850336956965798217238439889207296, 0, 0, 0, 0, 23365358146327431465232181665726464, 0, 0, 20769207241179939080206383702867968]⟩

theorem originalAddress : certificate.witnesses[44]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness044
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 44).take 1

theorem originalWitnessesChecked044To045 :
    (originalWitnessWindow044To045).all originalWitnessChecker = true :=
  OriginalBitwiseWitness044.archivedCoordinatePassed

#print axioms originalWitnessesChecked044To045

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness045
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[5, 7, 26, 34], [2, 3, 4, 5, 6, 23, 26, 27, 28, 30, 35, 38, 39, 40, 41, 59, 61, 75, 77, 83, 85, 86, 91, 93, 95, 98, 103, 105, 111, 113], #[0, 0, 4, 8, 16, 2199023255584, 1073741888, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8388608, 0, 0, 10384603620741085267555020565381120, 1207959552, 1342177280, 0, 1073741824, 0, 0, 0, 0, 34359738368, 0, 0, 2473901162496, 316912650057057350923931615232, 3298534883328, 2199023255552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13031460598292521427392572331917316, 0, 10425168478634017141914057872244740, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12980754525926356584443775698337792, 0, 10384603620741085267555020565381120, 0, 0, 0, 0, 0, 9671406556917033397649408, 0, 10425168478482899108619219944603648, 316990021309512686641356996608, 0, 0, 0, 0, 12980754525737461925128989814292480, 0, 10384603620589969540103191851433984, 0, 356526731314189519170947776512, 0, 0, 316912650057057350374175801344, 0, 0, 0, 0, 13031460598103623885774024930754560, 0, 10425168478482899108619219944603648, 0, 0, 0, 0, 0, 12980754525737461925128989814292480, 0, 10384603620589969540103191851433984, 0]⟩

theorem originalAddress : certificate.witnesses[45]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness045
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 45).take 1

theorem originalWitnessesChecked045To046 :
    (originalWitnessWindow045To046).all originalWitnessChecker = true :=
  OriginalBitwiseWitness045.archivedCoordinatePassed

#print axioms originalWitnessesChecked045To046

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness046
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 115 36 := ⟨[17, 18, 27, 32], [1, 3, 7, 8, 10, 11, 13, 15, 19, 20, 47, 49, 51, 55, 58, 59, 60, 62, 63, 64, 67, 68, 70, 71, 72, 83, 84, 86, 87, 90, 99, 100, 103, 106, 107, 110], #[0, 2, 0, 8, 0, 0, 0, 128, 1213666632841576825487616, 0, 288230376151712768, 37927082276299149936640, 0, 1289520797394175142141952, 0, 22148412332471708612625464956059648, 0, 0, 0, 1820499949262365238231040, 1213666632841576825487360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140737488355328, 0, 1267650600228229964446656626688, 0, 290482175965396992, 0, 0, 0, 324259173170675712, 0, 0, 288230376151711744, 37927082276299149936640, 1289520797394175142141952, 0, 22148412332471708612625464956059648, 1820499949262365238231040, 1213666632841576825487360, 0, 0, 37927082276299149936640, 1289520797394175142141952, 0, 22148412332471708612625464956059648, 1820499949262365238231040, 1213666632841576825487360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9671406556917033397649408, 1267669943041343235563498504192, 0, 22148412409539544409751338870636544, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0, 0, 0, 0, 0, 1901475900342344102245054808064, 1267650600228229401496703205376, 0, 0, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 24916963873689328448716955650621440, 0, 0, 22148412332168291954415071689441280, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[46]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 115) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 115).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness046
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 46).take 1

theorem originalWitnessesChecked046To047 :
    (originalWitnessWindow046To047).all originalWitnessChecker = true :=
  OriginalBitwiseWitness046.archivedCoordinatePassed

#print axioms originalWitnessesChecked046To047

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow047To071 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 47).take 24

theorem originalWitnessesChecked047To071 :
    (originalWitnessWindow047To071).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked047To071

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow071To095 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 71).take 24

theorem originalWitnessesChecked071To095 :
    (originalWitnessWindow071To095).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked071To095

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow095To119 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 95).take 24

theorem originalWitnessesChecked095To119 :
    (originalWitnessWindow095To119).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked095To119

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow119To143 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 119).take 24

theorem originalWitnessesChecked119To143 :
    (originalWitnessWindow119To143).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked119To143

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow143To167 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 143).take 24

theorem originalWitnessesChecked143To167 :
    (originalWitnessWindow143To167).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked143To167

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow167To191 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 167).take 24

theorem originalWitnessesChecked167To191 :
    (originalWitnessWindow167To191).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked167To191

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow191To215 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 191).take 24

theorem originalWitnessesChecked191To215 :
    (originalWitnessWindow191To215).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked191To215

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow215To239 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 215).take 24

theorem originalWitnessesChecked215To239 :
    (originalWitnessWindow215To239).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked215To239

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow239To263 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 239).take 24

theorem originalWitnessesChecked239To263 :
    (originalWitnessWindow239To263).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked239To263

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow263To287 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 263).take 24

theorem originalWitnessesChecked263To287 :
    (originalWitnessWindow263To287).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked263To287

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow287To311 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 287).take 24

theorem originalWitnessesChecked287To311 :
    (originalWitnessWindow287To311).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked287To311

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow311To335 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 311).take 24

theorem originalWitnessesChecked311To335 :
    (originalWitnessWindow311To335).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked311To335

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow335To359 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 335).take 24

theorem originalWitnessesChecked335To359 :
    (originalWitnessWindow335To359).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked335To359

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow359To383 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 359).take 24

theorem originalWitnessesChecked359To383 :
    (originalWitnessWindow359To383).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked359To383

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow383To407 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 383).take 24

theorem originalWitnessesChecked383To407 :
    (originalWitnessWindow383To407).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked383To407

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow407To420 :
    List (BaseCocycleCoordinateWitness 12 115 36) :=
  (certificate.witnesses.toList.drop 407).take 13

theorem originalWitnessesChecked407To420 :
    (originalWitnessWindow407To420).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked407To420

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156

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
      originalWitnessWindow047To071 ++
      originalWitnessWindow071To095 ++
      originalWitnessWindow095To119 ++
      originalWitnessWindow119To143 ++
      originalWitnessWindow143To167 ++
      originalWitnessWindow167To191 ++
      originalWitnessWindow191To215 ++
      originalWitnessWindow215To239 ++
      originalWitnessWindow239To263 ++
      originalWitnessWindow263To287 ++
      originalWitnessWindow287To311 ++
      originalWitnessWindow311To335 ++
      originalWitnessWindow335To359 ++
      originalWitnessWindow359To383 ++
      originalWitnessWindow383To407 ++
      originalWitnessWindow407To420 := by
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
      originalWitnessesChecked047To071,
      originalWitnessesChecked071To095,
      originalWitnessesChecked095To119,
      originalWitnessesChecked119To143,
      originalWitnessesChecked143To167,
      originalWitnessesChecked167To191,
      originalWitnessesChecked191To215,
      originalWitnessesChecked215To239,
      originalWitnessesChecked239To263,
      originalWitnessesChecked263To287,
      originalWitnessesChecked287To311,
      originalWitnessesChecked311To335,
      originalWitnessesChecked335To359,
      originalWitnessesChecked359To383,
      originalWitnessesChecked383To407,
      originalWitnessesChecked407To420, Bool.and_self]

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  apply no_first_cover_of_checked_base_witnesses_and_colour_tree ord faceList incidence facetsOK anchor anchored certificate
  · exact original_witness_bank_checked
  · have forced : @ColourForcesClause 36
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors) [] [] :=
      originalTreeClauseBinding.symm ▸ (MaskForcesClause.empty_colour_forces originalTreeForces000000)
    exact forced

#print axioms denies

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial156
