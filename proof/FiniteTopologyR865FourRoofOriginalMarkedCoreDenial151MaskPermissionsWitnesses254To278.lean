module

public import R865MarkedCore151Part006
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial151MaskPermissionsTreeWindow014

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[13, 24, 29, 32], [2, 3, 4, 5, 6, 11, 13, 14, 27, 30, 31, 32, 33, 39, 42, 43, 46, 47, 48, 50, 55, 57, 75, 77, 78, 80, 87, 89, 90, 92, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 122, 123, 125], #[0, 0, 4, 264452523040700131966986, 689601926524156794414206543724560, 188383020398716714897622078534451232, 38756303674897413446703526326687103975488, 0, 0, 0, 0, 2048, 0, 144115188075864064, 8667695895181993022907764736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 9748777809372375165073096704, 275191733502345864312116318333566976, 186922686907253794627097876441858048, 0, 0, 0, 0, 0, 8665580274997667971607822336, 0, 0, 8665580274997667421852008448, 8796093022208, 0, 0, 144185556820033536, 38160806531058474437395379490804530675712, 38172104968953321580115080660975678914560, 0, 38160806530989149795195398019488319275008, 0, 0, 0, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9751157882079742016150853642, 0, 9751157882079741466260819978, 8667695895181993572663580672, 0, 8667695895181993022907764736, 0, 0, 0, 0, 0, 0, 9748777809372375714963128320, 0, 9748777809372375165073096704, 8665580274997667971607822336, 0, 8665580274997667421852008448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622078534451232, 38756303674897413446703526326687103975488, 689601926524156794414206543724560, 188383020398716714897622078534451232, 38756303674897413446703526326687103975488, 275191733502345864312116318333566976, 0, 186922686907253794627097876441858048, 0, 275191733502345864312116318333566976, 186922686907253794627097876441858048, 0, 38172104968953321580115080660975678914560, 0, 0, 38160806530989149795195398019488319275008, 38172104968953321580115080660975678914560, 0, 38160806530989149795195398019488319275008, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[88]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness088
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness088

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
    ((certificate.witnesses.toList.drop 88).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 88).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness088

def originalWitnessWindow088To089 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 88).take 1

theorem originalWitnessesChecked088To089 :
    (originalWitnessWindow088To089).all originalWitnessChecker = true :=
  OriginalBitwiseWitness088.archivedCoordinatePassed

#print axioms originalWitnessesChecked088To089

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 17, 20, 23], [1, 2, 7, 8, 9, 11, 12, 13, 27, 29, 30, 35, 37, 39, 40, 59, 61, 62, 67, 68, 71, 73, 75, 76, 78, 79, 87, 88, 90, 91], #[0, 2, 4, 0, 0, 0, 0, 128, 295147905179352826112, 137438953984, 0, 2048, 2476484541480568963897233408, 9444732965739290435584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 2785365088392106718571528192, 138512695296, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 9449344651757717815296, 0, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 11805916207174113034240, 0, 9444732965739290427392, 0, 4179067663748459921089239042, 2786045109165639947482304514, 0, 3714726812220853445845850112, 2476484541480568963897233408, 0, 0, 0, 0, 0, 0, 0, 4178047632588160077723074560, 2785365088392106718571528192, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[89]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness089
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness089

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
    ((certificate.witnesses.toList.drop 89).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 89).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness089

def originalWitnessWindow089To090 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 89).take 1

theorem originalWitnessesChecked089To090 :
    (originalWitnessWindow089To090).all originalWitnessChecker = true :=
  OriginalBitwiseWitness089.archivedCoordinatePassed

#print axioms originalWitnessesChecked089To090

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness090
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 17, 19, 27, 33, 34], [1, 2, 3, 7, 8, 9, 10, 11, 12, 27, 29, 30, 31, 35, 37, 59, 61, 63, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 87, 88, 89, 99, 100, 102, 103, 105, 106, 108, 112, 113, 115, 126, 127, 128, 129, 130, 131], #[0, 2, 519288391566, 8, 0, 0, 0, 128, 295147905179352826112, 515396077440, 1180591620717411304448, 17113284130198689248114844375042, 11408856086799510472578098532354, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1361139852280256288597147597438302814208, 519288389632, 2722300473747946716504809319062019506176, 0, 0, 0, 515396075520, 0, 515396075520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 2305843009213693952, 0, 1189814992754266079232, 0, 0, 0, 147573952589676412928, 295147905179352825856, 0, 1180591620717411303424, 17113283110167528948271478210560, 11408855406778736939349187756032, 0, 0, 340010386766614455388160, 680020773533228910776320, 3062541302294018261388702748978828034048, 17113284130195806944353327257600, 11408856086797204629568884838400, 0, 0, 0, 0, 0, 0, 0, 680564733843269609470945268222553751552, 1361129467686539218941890536445107503104, 2722258935373078437883781075089238261760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 17113283110164646644509961093120, 11408855406776431096339974062080, 0, 765640558435182307478145065085917202432, 1531281116870364614956290130172102840320, 0, 3062583165187440198436457776107629854720, 0, 0, 0, 680569926140128144298573798719017189376, 1361139852280256288597147597438302814208, 0, 2722300473747946716504809319062019506176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 765635325573504565347175686694951192576, 1531270651147009130694351373389902385152, 3062541302294018261388702748978828034048, 680564733843269609470945268222553751552, 1361129467686539218941890536445107503104, 2722258935373078437883781075089238261760, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[90]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness090
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness090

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
    ((certificate.witnesses.toList.drop 90).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 90).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness090

def originalWitnessWindow090To091 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 90).take 1

theorem originalWitnessesChecked090To091 :
    (originalWitnessWindow090To091).all originalWitnessChecker = true :=
  OriginalBitwiseWitness090.archivedCoordinatePassed

#print axioms originalWitnessesChecked090To091

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness091
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 16, 18, 19, 29, 34], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 35, 37, 59, 62, 63, 64, 66, 67, 69, 70, 75, 77, 87, 89, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 126, 128, 129, 131], #[0, 0, 4, 8, 16, 167451573687748191020108515207282720, 73786976294838206528, 128, 0, 512, 1180591620717411304448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2722632780746892945473035271119147368448, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576460752303423488, 0, 0, 594907496377133039616, 9223372036854775808, 92233720368547758080, 0, 73786976294838206464, 147573952589676412928, 0, 590295810358705651712, 1180591620717411303424, 0, 0, 0, 0, 3828642352556841876392153112790802910424, 0, 3062918068334815694818497993412922328136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3403285783636757647013665557818086785024, 0, 2722632780746892945473035271119147368448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 88958648521616226479432648569651216, 0, 188383020398716714897622079608193056, 3062918068334814334776950926955100766272, 251177360531622286530162772810924080, 167451573687748191020108515207282720, 0, 88269046595092069685018442025926656, 0, 186922686907253794627097877515599872, 2722632780746892945473035271119147368448, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 3828642352556840176340219279718525960272, 0, 3062918068334814334776950926955100766272, 3403285783636757647013665557818086785024, 0, 2722632780746892945473035271119147368448, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[91]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness091
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness091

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
    ((certificate.witnesses.toList.drop 91).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 91).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness091

def originalWitnessWindow091To092 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 91).take 1

theorem originalWitnessesChecked091To092 :
    (originalWitnessWindow091To092).all originalWitnessChecker = true :=
  OriginalBitwiseWitness091.archivedCoordinatePassed

#print axioms originalWitnessesChecked091To092

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness092
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 8, 11, 24, 25, 36], [1, 2, 3, 7, 9, 10, 11, 12, 13, 14, 27, 30, 31, 35, 38, 39, 41, 42, 43, 45, 46, 47, 51, 53, 55, 56, 75, 76, 77, 78, 79, 80, 87, 89, 90, 92, 93, 94, 95, 96, 97, 105, 108, 119, 122, 126, 128, 132, 134], #[0, 623924159873079711892328445966, 4, 8, 0, 0, 0, 128, 0, 9007199254741504, 274877907968, 2048, 554599253220575120711147878400, 2199023263744, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 2147483648, 0, 0, 0, 309237645312, 0, 0, 274877906944, 549755813888, 0, 2199023255552, 4951760157141525497643008000, 8796093022208, 0, 623921779800372345591140712448, 9077567998918656, 21825923691144845364395008960386262106112, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 554597137600390795110092111872, 554597137600390795110092111872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1700051933833072276949000, 623924159873079597543119157256, 1360041547066457821560840, 1511157274518286468401152, 554599253220575120711147878400, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996257382400, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 445658414143061298874343751680, 623921779800372231241931423744, 21825923691144845364395008960386262106112, 554597137600390795110092111872, 554597137600390795110092111872, 0, 0, 0, 0, 0, 0, 0, 27707096568853248476935758544940291869912, 0, 0, 22166208978732768113740471682680037065800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27281739999933164247557270989967575744512, 0, 0, 21825923691144845364395008960386262106112, 0, 0, 0, 27695797441287150167859279228650481798216, 0, 22166208978732768113740471682680037065800, 0, 0, 0, 27270441561968992462637586087884309397504, 0, 21825923691144845364395008960386262106112]⟩

theorem originalAddress : certificate.witnesses[92]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness092
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness092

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
    ((certificate.witnesses.toList.drop 92).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 92).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness092

def originalWitnessWindow092To093 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 92).take 1

theorem originalWitnessesChecked092To093 :
    (originalWitnessWindow092To093).all originalWitnessChecker = true :=
  OriginalBitwiseWitness092.archivedCoordinatePassed

#print axioms originalWitnessesChecked092To093

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness093
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 12, 31, 34], [2, 3, 4, 5, 7, 9, 10, 27, 30, 31, 35, 37, 43, 46, 47, 48, 49, 51, 54, 75, 77, 87, 89, 105, 107, 108, 109, 110, 112, 115, 119, 121, 123, 124, 126, 128, 129, 131], #[0, 0, 4, 8, 35226691823718257709016749095832780852, 23927564257619948632539684605836394532, 0, 128, 0, 137438953984, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2722632780741941185315893745346626453504, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 23926103924128485712269160403743801344, 18155135997837312, 35224541888300270631951810687196463104, 23926103924128485712269160403743801344, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3828642352550650665038451687872798916696, 0, 3062918068329862725735536853011226689608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3403285783630567946817238651186551193600, 0, 2722632780741941185315893745346626453504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539614237092216864, 3062918068329243604600166711042982805568, 35226691823718257709016669930995580976, 23927564257619948632539614237092216864, 0, 3403285783629794234292685288512457539584, 0, 0, 2722632780741322215296251055207029407744, 0, 0, 0, 35224541888300270631951731522359263232, 0, 23926103924128485712269090034999623680, 0, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 3828642352549876763619239010412896714832, 0, 3062918068329243604600166711042982805568, 3403285783629794234292685288512457539584, 0, 2722632780741322215296251055207029407744, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[93]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness093
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness093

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
    ((certificate.witnesses.toList.drop 93).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 93).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness093

def originalWitnessWindow093To094 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 93).take 1

theorem originalWitnessesChecked093To094 :
    (originalWitnessWindow093To094).all originalWitnessChecker = true :=
  OriginalBitwiseWitness093.archivedCoordinatePassed

#print axioms originalWitnessesChecked093To094

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness094
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 12, 30, 31], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 34, 35, 37, 43, 46, 47, 48, 49, 51, 54, 105, 107, 108, 109, 110, 111, 112, 115, 116, 118, 119, 121, 123, 124], #[0, 0, 4, 8, 689601926524156794414206543724560, 23927564257619948632539614237092216864, 3062918068329243604600166711042982805568, 128, 0, 137438953984, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2722632780741941185315893745346626453504, 3403285783629794234292685288512457539584, 0, 2722632780741322215296251055207029407744, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 23926103924128485712269160403743801344, 18155135997837312, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 23927564257619948632539614237092216864, 3062918068329243604600166711042982805568, 689601926524156794414206543724560, 23927564257619948632539614237092216864, 3062918068329243604600166711042982805568, 3403285783629794234292685288512457539584, 0, 0, 2722632780741322215296251055207029407744, 3403285783629794234292685288512457539584, 0, 2722632780741322215296251055207029407744, 35224541888300270631951731522359263232, 0, 23926103924128485712269090034999623680, 0, 35224541888300270631951731522359263232, 23926103924128485712269090034999623680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[94]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness094
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 94).take 1

theorem originalWitnessesChecked094To095 :
    (originalWitnessWindow094To095).all originalWitnessChecker = true :=
  OriginalBitwiseWitness094.archivedCoordinatePassed

#print axioms originalWitnessesChecked094To095

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness095
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 7, 10, 23, 31], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 29, 31, 35, 38, 39, 40, 43, 45, 46, 48, 49, 51, 52, 75, 76, 78, 79, 87, 88, 90, 91, 105, 107, 109, 110, 119, 121, 123, 124], #[0, 2, 4, 8, 16, 21268946006773287673368608538521239584, 4194368, 128, 4503599627370752, 0, 274877907968, 2048, 2476484541480568963897233408, 33562624, 0, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 2785365088392106718571528192, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 8796093022208, 0, 4538783999459328, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4179067663748459921089239042, 2786045109165639947482304514, 0, 3714726812220853445845850112, 2476484541480568963897233408, 0, 0, 0, 0, 0, 0, 0, 4178047632588160077723074560, 2785365088392106718571528192, 0, 3713820117856142473964814336, 2475880078570761649309876224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35226691823718257709016749095832780852, 0, 23927564257619948632539684605836394532, 0, 31903419010159931510052912807781859376, 21268946006773287673368608538521239584, 0, 0, 0, 0, 0, 0, 0, 0, 35224541888300270631951810687196463104, 0, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[95]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness095
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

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
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 95).take 1

theorem originalWitnessesChecked095To096 :
    (originalWitnessWindow095To096).all originalWitnessChecker = true :=
  OriginalBitwiseWitness095.archivedCoordinatePassed

#print axioms originalWitnessesChecked095To096

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness096
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 11, 12, 29, 30, 36], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 34, 35, 37, 43, 46, 47, 51, 53, 54, 75, 77, 93, 95, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 122, 126, 128, 132, 134], #[0, 0, 4, 8, 88958648521616226479432648569651216, 188383020398716714897622079608193056, 3062918068329862574619809401182579851328, 128, 0, 512, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2722632780741941185315893745346626453504, 88269046595092069685018442025926656, 186922686907253794627097877515599872, 2722632780741941185315893745346626453504, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 140737488355328, 0, 0, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27707096568457106153206817813314609872984, 0, 22166208978415854254757288472902025347144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27281739999537023434985604776628362149888, 0, 21825923690827932714337645365237425111040, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622078534451232, 340285287587921389303915655835953397824, 88958648521616226479432648435433488, 188383020398716714897622078534451232, 3062918068329243604600166711042982805568, 88269046595092069685018441891708928, 0, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 88269046595092069685018441891708928, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 27281739999487505833414189416098815803392, 0, 0, 21825923690788318633080513055703164780544, 0, 0, 0, 27707096568407588362740743137999254978640, 0, 22166208978376240022384428711539118178368, 0, 0, 0, 27281739999487505833414189416098815803392, 0, 21825923690788318633080513055703164780544]⟩

theorem originalAddress : certificate.witnesses[96]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness096
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness096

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
    ((certificate.witnesses.toList.drop 96).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 96).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness096

def originalWitnessWindow096To097 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 96).take 1

theorem originalWitnessesChecked096To097 :
    (originalWitnessWindow096To097).all originalWitnessChecker = true :=
  OriginalBitwiseWitness096.archivedCoordinatePassed

#print axioms originalWitnessesChecked096To097

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness097
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 11, 12, 29, 30, 35], [1, 2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 34, 35, 37, 43, 45, 46, 47, 51, 53, 54, 75, 76, 93, 94, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 126, 127, 132, 133], #[0, 38791530366790456611065047587799280124030, 4, 8, 88958648521616226479432648569651216, 188383020398716714897622079608193056, 3062918068329862574619809401182579851328, 128, 0, 512, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2722632780741941185315893745346626453504, 88269046595092069685018442025926656, 186922686907253794627097877515599872, 2722632780741941185315893745346626453504, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 38196031072946774708027331301491727138816, 9077567998918656, 18155135997837312, 0, 0, 0, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38791530366790456611065047587799280124030, 38791530366790456611065047587799280124030, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38196031072946774708027331301491727138816, 38196031072946774708027331301491727138816, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 38791530366721131704412542996618099556464, 188383020398716714897622078534451232, 3062918068329243604600166711042982805568, 88958648521616226479432648435433488, 188383020398716714897622078534451232, 3062918068329243604600166711042982805568, 88269046595092069685018441891708928, 0, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 88269046595092069685018441891708928, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 38196031072877450065827349751010678538240, 38196031072877450065827349751010678538240, 0, 0, 0, 0, 0, 38791530366721131704412542996618099556464, 38791530366721131704412542996618099556464, 0, 0, 0, 0, 38196031072877450065827349751010678538240, 38196031072877450065827349751010678538240, 0]⟩

theorem originalAddress : certificate.witnesses[97]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness097
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness097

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
    ((certificate.witnesses.toList.drop 97).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 97).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness097

def originalWitnessWindow097To098 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 97).take 1

theorem originalWitnessesChecked097To098 :
    (originalWitnessWindow097To098).all originalWitnessChecker = true :=
  OriginalBitwiseWitness097.archivedCoordinatePassed

#print axioms originalWitnessesChecked097To098

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness098
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 11, 12, 29, 30, 32], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 34, 35, 37, 43, 46, 47, 48, 50, 51, 53, 54, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 122, 123, 125], #[0, 0, 4, 8, 689601926524156794414206543724560, 188383020398716714897622078534451232, 340285287587921389303915655835953397824, 128, 0, 512, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 1073741824, 2722632780741941185315893745346626453504, 88269046595092069685018441891708928, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 140737488355328, 27281739999487505833414189416098815803392, 0, 21825923690788318633080513055703164780544, 2251799813685248, 0, 9007199254740992, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622078534451232, 340285287587921389303915655835953397824, 689601926524156794414206543724560, 188383020398716714897622078534451232, 340285287587921389303915655835953397824, 88269046595092069685018441891708928, 0, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 88269046595092069685018441891708928, 186922686907253794627097876441858048, 2722632780741322215296251055207029407744, 27281739999487505833414189416098815803392, 0, 0, 21825923690788318633080513055703164780544, 27281739999487505833414189416098815803392, 0, 21825923690788318633080513055703164780544, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[98]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness098
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness098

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
    ((certificate.witnesses.toList.drop 98).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 98).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness098

def originalWitnessWindow098To099 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 98).take 1

theorem originalWitnessesChecked098To099 :
    (originalWitnessWindow098To099).all originalWitnessChecker = true :=
  OriginalBitwiseWitness098.archivedCoordinatePassed

#print axioms originalWitnessesChecked098To099

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness099
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 11, 17, 28, 31, 35], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 43, 45, 46, 48, 49, 51, 53, 59, 61, 63, 67, 68, 71, 74, 75, 76, 77, 78, 80, 93, 94, 99, 101, 102, 104, 105, 106, 107, 109, 110, 119, 120, 121, 123, 124, 126, 127, 132, 133], #[0, 2, 4, 8, 16, 21268946006773287673368608538521239584, 4194368, 128, 295147905179352826112, 9007199254741504, 0, 2048, 0, 33562624, 20282410831466955970055006863360, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 70368744177664, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 576460752303423488, 0, 297453748188566519808, 0, 22817710823006818530456093327360, 0, 0, 0, 442721857769029238784, 295147905179352825856, 0, 0, 25353012025815237202847467569152, 0, 0, 20282409622541136355425832140800, 340010386766614455388160, 11059176925108764108237615091940889464832, 22817712183039142224877060112384, 25353013536972511721133935970304, 0, 20282410831466955970055006863360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0, 0, 0, 0, 28522138526385810706589225582592, 0, 22817710822997595158419238551552, 25353012025815237202847467569152, 0, 20282409622541136355425832140800, 664654562711665239792760220735766528, 11060506234234186758696427096745636265984, 23927564257619948632539684605836394496, 0, 31903419010159931510052912807781859328, 21268946006773287673368608538521239552, 0, 0, 0, 0, 0, 0, 0, 0, 664613997892457936451912326233194496, 10890364969644079112358058097240747016192, 23926103924128485712269160403743801344, 0, 31901471898837980949692213871658401792, 21267647932558653966461475914438934528, 0, 16588765387663145142325262338067968032768, 11059176925108763428216841558711978688512, 0, 0, 0, 0, 16333553612472441294727731382494141874176, 10889035741648294196485154254996094582784, 0]⟩

theorem originalAddress : certificate.witnesses[99]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness099
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness099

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
    ((certificate.witnesses.toList.drop 99).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 99).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness099

def originalWitnessWindow099To100 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 99).take 1

theorem originalWitnessesChecked099To100 :
    (originalWitnessWindow099To100).all originalWitnessChecker = true :=
  OriginalBitwiseWitness099.archivedCoordinatePassed

#print axioms originalWitnessesChecked099To100

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness100
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 11, 29, 32], [2, 3, 4, 5, 6, 7, 9, 10, 27, 30, 31, 32, 33, 35, 38, 43, 46, 47, 48, 50, 51, 53, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 122, 123, 125], #[0, 0, 4, 8, 689601926524156794414206543724560, 188383020398716714897622078534451232, 22166208978376240022384428711539118178368, 128, 0, 9007199254741504, 274877907968, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 186922686907253794627097877515599872, 277025390592, 275191733502345864312116318333566976, 186922686907253794627097876441858048, 0, 309237645312, 0, 0, 274877906944, 0, 0, 0, 0, 8796093022208, 0, 0, 9077567998918656, 21825923690827932714337645365237425111040, 27281739999487505833414189416098815803392, 0, 21825923690788318633080513055703164780544, 11258999068426240, 0, 9007199254740992, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 689601926524156794414206543724560, 0, 188383020398716714897622078534451232, 22166208978376240022384428711539118178368, 689601926524156794414206543724560, 188383020398716714897622078534451232, 22166208978376240022384428711539118178368, 275191733502345864312116318333566976, 0, 186922686907253794627097876441858048, 0, 275191733502345864312116318333566976, 186922686907253794627097876441858048, 0, 27281739999487505833414189416098815803392, 0, 0, 21825923690788318633080513055703164780544, 27281739999487505833414189416098815803392, 0, 21825923690788318633080513055703164780544, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[100]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness100
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness100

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
    ((certificate.witnesses.toList.drop 100).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 100).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness100

def originalWitnessWindow100To101 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 100).take 1

theorem originalWitnessesChecked100To101 :
    (originalWitnessWindow100To101).all originalWitnessChecker = true :=
  OriginalBitwiseWitness100.archivedCoordinatePassed

#print axioms originalWitnessesChecked100To101

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness101
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 10, 31, 33], [1, 2, 4, 5, 7, 8, 9, 27, 29, 30, 35, 37, 43, 45, 46, 48, 49, 51, 52, 75, 76, 87, 88, 105, 106, 107, 109, 110, 112, 113, 119, 121, 123, 124, 126, 127, 129, 130], #[0, 2, 4, 0, 35226691823718257709016749095832780852, 23927564257619948632539684605836394532, 0, 128, 4503599627370752, 137438953984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1361139852277780408518576835788992937984, 138512695296, 0, 0, 0, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 23926103924128485712269160403743801344, 0, 35224541888300270631951810687196463104, 23926103924128485712269160403743801344, 0, 6755399441055744, 4503599627370496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2296921675301832195622214341812174192642, 1531281116867888130414809561208205606914, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2041709778416670612777865253683355189248, 1361139852277780408518576835788992937984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40564819207303340847894502572032, 1531281116867578569847124490224620535808, 23927564257619948632539051287138795520, 0, 35226691823718257709015825506065448960, 23927564257619948632539051287138795520, 0, 2041709778416206385263133236079596929024, 1361139852277470923508755490719731286016, 0, 0, 0, 0, 0, 35224541888300270631950887097429131264, 0, 23926103924128485712268527085046202368, 0, 35224541888300270631950887097429131264, 23926103924128485712268527085046202368, 0, 2296921675301367854770686735336930803712, 1531281116867578569847124490224620535808, 0, 2041709778416206385263133236079596929024, 1361139852277470923508755490719731286016, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[101]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness101
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness101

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
    ((certificate.witnesses.toList.drop 101).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 101).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness101

def originalWitnessWindow101To102 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 101).take 1

theorem originalWitnessesChecked101To102 :
    (originalWitnessWindow101To102).all originalWitnessChecker = true :=
  OriginalBitwiseWitness101.archivedCoordinatePassed

#print axioms originalWitnessesChecked101To102

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness102
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 12, 30, 35], [1, 3, 4, 6, 7, 8, 10, 27, 29, 31, 32, 34, 35, 36, 43, 45, 47, 51, 54, 75, 76, 93, 94, 105, 106, 108, 109, 111, 112, 115, 116, 118, 119, 120, 126, 127, 132, 133], #[0, 2, 0, 8, 3828642352556841876392153112481565263960, 0, 3062918068334815694818497993138044420168, 128, 68719476992, 0, 18014398509483008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2722632780746892945473035270844269461504, 3403285783636757647013665557508849139712, 0, 2722632780746892945473035270844269461504, 103079215104, 68719476736, 0, 0, 0, 0, 0, 0, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16590759351351281158075800936165727541250, 11060506234234187438717200629974547042306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537087137065027502080, 10890364969644079112358058097240747016192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 0, 3062918068334815694818497993118717067264, 3828642352556841876392153112457808726016, 0, 3062918068334815694818497993118717067264, 3403285783636757647013665557485092601856, 0, 0, 2722632780746892945473035270824942108672, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 0, 0, 0, 0, 16590759351351281158075800892185262430208, 11060506234234187438717200594790174953472, 0, 0, 0, 0, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0]⟩

theorem originalAddress : certificate.witnesses[102]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness102
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness102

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
    ((certificate.witnesses.toList.drop 102).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 102).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness102

def originalWitnessWindow102To103 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 102).take 1

theorem originalWitnessesChecked102To103 :
    (originalWitnessWindow102To103).all originalWitnessChecker = true :=
  OriginalBitwiseWitness102.archivedCoordinatePassed

#print axioms originalWitnessesChecked102To103

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness103
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 12, 24, 35], [1, 3, 7, 8, 10, 11, 14, 27, 29, 31, 35, 36, 39, 42, 43, 45, 47, 51, 54, 75, 76, 77, 78, 80, 87, 89, 90, 92, 93, 94, 105, 106, 119, 120, 126, 127, 132, 133], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 18014398509483008, 3828642352556841876392153112481565263960, 0, 0, 3062918068334815694818497993138044420168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2722632780746892945473035270844269461504, 0, 0, 0, 103079215104, 68719476736, 0, 0, 3403285783636757647013665557508849139712, 0, 0, 2722632780746892945473035270844269461504, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 3062918068334815694818497993118717067264, 3828642352556841876392153112457808726016, 0, 3062918068334815694818497993118717067264, 0, 0, 0, 0, 0, 0, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16590759351351281158075800936165727541250, 11060506234234187438717200629974547042306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16335547454466118668537087137065027502080, 10890364969644079112358058097240747016192, 0, 0, 0, 0, 0, 16590759351351281158075800892185262430208, 11060506234234187438717200594790174953472, 0, 0, 0, 0, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0]⟩

theorem originalAddress : certificate.witnesses[103]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness103
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness103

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
    ((certificate.witnesses.toList.drop 103).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 103).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness103

def originalWitnessWindow103To104 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 103).take 1

theorem originalWitnessesChecked103To104 :
    (originalWitnessWindow103To104).all originalWitnessChecker = true :=
  OriginalBitwiseWitness103.archivedCoordinatePassed

#print axioms originalWitnessesChecked103To104

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness104
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 10, 23, 26], [1, 3, 7, 8, 10, 11, 12, 14, 27, 29, 31, 35, 38, 39, 40, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 79, 80, 87, 88, 90, 91, 93, 95, 96, 98], #[0, 2, 0, 8, 0, 0, 0, 128, 4503599627370752, 0, 274877907968, 85070632295054163179571266366900013056, 1531281116870364614956290130171565969408, 0, 22166208978732768113740452401644132384768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 1361139852280256288597147597438302814208, 0, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2041709778420384432895721396156648914944, 1361139852280256288597147597437765943296, 0, 0, 8796093022208, 0, 4538783999459328, 0, 21825923691144845364394990945987752624128, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 27281739999933164247557249166860787646464, 0, 0, 21825923691144845364394989679350357426176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 1531281116870364614956290130171565969408, 22166208978732768113740452401644132384768, 85070632295054163179571266366900013056, 1531281116870364614956290130171565969408, 22166208978732768113740452401644132384768, 0, 0, 0, 0, 0, 0, 2041709778420384432895721396156648914944, 1361139852280256288597147597437765943296, 0, 2041709778420384432895721396156648914944, 1361139852280256288597147597437765943296, 0, 27281739999933164247557249166860787646464, 0, 21825923691144845364394989679350357426176, 27281739999933164247557249166860787646464, 0, 21825923691144845364394989679350357426176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[104]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness104
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness104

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
    ((certificate.witnesses.toList.drop 104).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 104).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness104

def originalWitnessWindow104To105 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 104).take 1

theorem originalWitnessesChecked104To105 :
    (originalWitnessWindow104To105).all originalWitnessChecker = true :=
  OriginalBitwiseWitness104.archivedCoordinatePassed

#print axioms originalWitnessesChecked104To105

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness105
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[7, 8, 11, 26], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 38, 39, 41, 43, 46, 47, 51, 53, 55, 58, 75, 77, 78, 80, 93, 95, 96, 98], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 9007199254741504, 274877907968, 2048, 0, 2199023263744, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 2200096997376, 277025390592, 0, 0, 0, 309237645312, 0, 0, 274877906944, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 0, 9077567998918656, 356526731314477890284587843584, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445660114194995140742713722888, 0, 356528091356024956742409404424, 396142323728920465427358828544, 0, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 445658414143061307670436773888, 0, 356526731314477890284587843584, 396140812571645947140890427392, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[105]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness105
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness105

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
    ((certificate.witnesses.toList.drop 105).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 105).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness105

def originalWitnessWindow105To106 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 105).take 1

theorem originalWitnessesChecked105To106 :
    (originalWitnessWindow105To106).all originalWitnessChecker = true :=
  OriginalBitwiseWitness105.archivedCoordinatePassed

#print axioms originalWitnessesChecked105To106

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness106
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 8, 11, 25], [1, 2, 7, 8, 9, 11, 12, 13, 27, 29, 30, 35, 36, 39, 41, 43, 45, 46, 51, 53, 55, 56, 75, 76, 78, 79, 93, 94, 96, 97], #[0, 2, 4, 0, 0, 0, 0, 128, 68719476992, 9007199254741504, 0, 2048, 158456929491510540095713185792, 2199023263744, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 2200096997376, 0, 0, 0, 0, 103079215104, 68719476736, 0, 0, 2748779069440, 0, 2199023255552, 0, 8796093022208, 0, 178263365657166852363883905024, 9077567998918656, 0, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267396068516910569593098999810, 178264045677940385592794681346, 0, 237685394237265810143569778688, 158456929491510540095713185792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 267395048485750269749732835328, 178263365657166852363883905024, 0, 237684487542901099171688742912, 158456325028600732781125828608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[106]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness106
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness106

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
    ((certificate.witnesses.toList.drop 106).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 106).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness106

def originalWitnessWindow106To107 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 106).take 1

theorem originalWitnessesChecked106To107 :
    (originalWitnessWindow106To107).all originalWitnessChecker = true :=
  OriginalBitwiseWitness106.archivedCoordinatePassed

#print axioms originalWitnessesChecked106To107

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness107
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[5, 12, 24, 25], [1, 3, 7, 8, 10, 11, 12, 14, 27, 29, 31, 35, 36, 39, 42, 43, 45, 47, 51, 54, 55, 56, 75, 76, 77, 78, 79, 80, 87, 89, 90, 92, 93, 94, 96, 97], #[0, 2, 0, 8, 0, 0, 0, 128, 68719476992, 0, 18014398509483008, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 0, 3062918068334815694818497993118717067264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 69256347648, 0, 2722632780746892945473035270844269461504, 0, 0, 0, 103079215104, 68719476736, 0, 0, 3403285783636757647013665557485092601856, 0, 0, 2722632780746892945473035270824942108672, 8796093022208, 0, 10890364969644079112358058097240747016192, 0, 18155135997837312, 0, 0, 0, 20266198323167232, 0, 0, 18014398509481984, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 3062918068334815694818497993118717067264, 85070632295054163179571266366900013056, 11060506234234187438717200594790174953472, 3062918068334815694818497993118717067264, 0, 0, 0, 0, 0, 0, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 3403285783636757647013665557485092601856, 0, 2722632780746892945473035270824942108672, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 16335547454466118668537087093084562391040, 10890364969644079112358058062056374927360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[107]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness107
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness107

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
    ((certificate.witnesses.toList.drop 107).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 107).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness107

def originalWitnessWindow107To108 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 107).take 1

theorem originalWitnessesChecked107To108 :
    (originalWitnessWindow107To108).all originalWitnessChecker = true :=
  OriginalBitwiseWitness107.archivedCoordinatePassed

#print axioms originalWitnessesChecked107To108

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness108
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[2, 3, 6, 10, 26, 29, 33], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 27, 29, 30, 32, 33, 35, 37, 43, 45, 47, 51, 52, 55, 58, 75, 76, 77, 78, 80, 87, 88, 93, 95, 96, 98, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 126, 127, 129, 130], #[0, 2, 4, 8, 16, 167451573687748191020108515207282720, 4194368, 128, 4503599627370752, 137438953984, 0, 2048, 0, 33562624, 316913858983165195379502235648, 32768, 0, 0, 33816576, 4718592, 5242880, 0, 4194304, 41943040, 0, 33554432, 0, 134217728, 0, 1361139852280256288597147597438302814208, 1073741824, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 171798691840, 0, 137438953472, 0, 0, 0, 0, 0, 8796093022208, 0, 4538783999459328, 0, 356526731314477890284587843584, 0, 0, 0, 6755399441055744, 4503599627370496, 0, 0, 396140812571645947140890427392, 0, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 340010386766614455388160, 1531270651147009130694351373389902385152, 356528091356024816004921049088, 396142323728920465427358828544, 0, 316913858983165195379502235648, 0, 0, 0, 0, 0, 0, 2041694201529808828412835804667661254656, 1361129467686539218941890536445107503104, 0, 0, 0, 0, 445658414143061158136855396352, 0, 356526731314477749547099488256, 396140812571645947140890427392, 0, 316912650057345580750327513088, 0, 0, 0, 0, 0, 0, 5232861677742130969378390966009856, 1531281116870363934935516596943192064000, 188383020398716714897622079608193024, 0, 251177360531622286530162772810924032, 167451573687748191020108515207282688, 0, 5192296858534827628530496463437824, 1361139852280256288597147597438302814208, 186922686907253794627097877515599872, 0, 249230249209671726169463836687466496, 166153499473114484112975891124977664, 0, 0, 0, 0, 0, 0, 0, 0, 2296905976720512676010366760241487413248, 1531270651147008450673577840160991608832, 0, 2041694201529808828412835804667661254656, 1361129467686539218941890536445107503104, 0, 0, 0, 0]⟩

theorem originalAddress : certificate.witnesses[108]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness108
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness108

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
    ((certificate.witnesses.toList.drop 108).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 108).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness108

def originalWitnessWindow108To109 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 108).take 1

theorem originalWitnessesChecked108To109 :
    (originalWitnessWindow108To109).all originalWitnessChecker = true :=
  OriginalBitwiseWitness108.archivedCoordinatePassed

#print axioms originalWitnessesChecked108To109

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness109
open CategoricalFence R865PackedRowLabelOrder

open BitMaskTables

def entry : PackedCoordinateWitness 135 37 := ⟨[6, 7, 11, 13, 24, 36], [2, 3, 7, 9, 10, 11, 13, 14, 27, 30, 31, 35, 37, 38, 39, 42, 43, 46, 47, 51, 53, 55, 57, 75, 77, 78, 80, 87, 89, 90, 92, 93, 95, 105, 108, 119, 122, 126, 128, 132, 134], #[0, 0, 4, 8, 0, 0, 0, 128, 0, 512, 274877907968, 2048, 0, 144115188075864064, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 134217728, 0, 0, 138512695296, 2147483648, 0, 0, 0, 34359738368, 0, 137438953472, 274877906944, 6189700196426906322297946112, 0, 0, 4951760157141525497643008000, 8796093022208, 0, 0, 70368744177664, 21825923691144845364395008960386262106112, 0, 0, 0, 11258999068426240, 0, 9007199254740992, 0, 180143985094819840, 0, 144115188075855872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1700051933833072276949000, 0, 1360041547066457821560840, 6191211353701424608766347264, 0, 4952969082961140126817730560, 0, 0, 0, 0, 0, 0, 6963412720980268996257382400, 0, 5570730176784215637240053760, 6189700196426906322297946112, 0, 4951760157141525497643008000, 27270441561968992462637586087884309397504, 0, 21825923691144845364395008960386262106112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27707096568853248476935758544940291869912, 0, 0, 22166208978732768113740471682680037065800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27281739999933164247557270989967575744512, 0, 0, 21825923691144845364395008960386262106112, 0, 0, 0, 27695797441287150167859279228650481798216, 0, 22166208978732768113740471682680037065800, 0, 0, 0, 27270441561968992462637586087884309397504, 0, 21825923691144845364395008960386262106112]⟩

theorem originalAddress : certificate.witnesses[109]? = some (.coordinate entry) := rfl

def pointInBox (x v : Fin 135) : Bool :=
  ((entry.masks[x.val]?).getD 0).testBit v.val

theorem anchorsChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

theorem constantsChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem permissionsChecked :
    entry.support.all (fun x => (List.finRange 135).all (entry.permissionMaskCheck subdivision lower upper x)) =
      true := by
  decide +kernel

#print axioms originalAddress
#print axioms anchorsChecked
#print axioms initialChecked
#print axioms constantsChecked
#print axioms permissionsChecked

end OriginalBitwiseWitness109
end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

namespace OriginalBitwiseWitness109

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
    ((certificate.witnesses.toList.drop 109).take 1).all originalWitnessChecker = true := by
  have original :
      (certificate.witnesses.toList.drop 109).take 1 = [.coordinate entry] := rfl
  rw [original]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨verified, rfl⟩

#print axioms verified
#print axioms archivedCoordinatePassed

end OriginalBitwiseWitness109

def originalWitnessWindow109To110 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 109).take 1

theorem originalWitnessesChecked109To110 :
    (originalWitnessWindow109To110).all originalWitnessChecker = true :=
  OriginalBitwiseWitness109.archivedCoordinatePassed

#print axioms originalWitnessesChecked109To110

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow110To134 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 110).take 24

theorem originalWitnessesChecked110To134 :
    (originalWitnessWindow110To134).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked110To134

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow134To158 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 134).take 24

theorem originalWitnessesChecked134To158 :
    (originalWitnessWindow134To158).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked134To158

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow158To182 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 158).take 24

theorem originalWitnessesChecked158To182 :
    (originalWitnessWindow158To182).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked158To182

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow182To206 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 182).take 24

theorem originalWitnessesChecked182To206 :
    (originalWitnessWindow182To206).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked182To206

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow206To230 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 206).take 24

theorem originalWitnessesChecked206To230 :
    (originalWitnessWindow206To230).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked206To230

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow230To254 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 230).take 24

theorem originalWitnessesChecked230To254 :
    (originalWitnessWindow230To254).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked230To254

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def originalWitnessWindow254To278 :
    List (BaseCocycleCoordinateWitness 13 135 37) :=
  (certificate.witnesses.toList.drop 254).take 24

theorem originalWitnessesChecked254To278 :
    (originalWitnessWindow254To278).all originalWitnessChecker = true := by
  decide +kernel

#print axioms originalWitnessesChecked254To278

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial151
