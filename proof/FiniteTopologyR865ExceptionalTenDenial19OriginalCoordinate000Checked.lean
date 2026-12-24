module

public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Data
public import FiniteTopologyR865CoordinateWitnessNoConstantsMask
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support000
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support001
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support002
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support003
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support004
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support005
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support006
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support007
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support008
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support009
public import FiniteTopologyR865ExceptionalTenDenial19OriginalCoordinate000Support010

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial19.SplitWitness000

open Topology CategoricalFence HomologyRowCertificate R865PackedRowLabelOrder

set_option maxHeartbeats 0
set_option maxRecDepth 90000


private theorem anchorChecked :
    entry.support.all (fun x => entry.anchors.any (fun a => decide (labelLE subdivision x (anchor a)))) = true := by
  decide +kernel

private theorem initialChecked : entry.support.all (fun x => pointInBox x x) = true := by
  decide +kernel

private theorem constantsMaskChecked : commonCoordinateImages entry.masks entry.support = 0 := by
  decide +kernel

theorem checked : entry.check order anchor = true := by
  apply entry.check_of_support_blocks order anchor supported supportExact
  · intro x member
    exact (List.any_eq_true.mp (List.all_eq_true.mp anchorChecked x member)).imp
      (fun a ⟨admissible, check⟩ => ⟨admissible, of_decide_eq_true check⟩)
  · intro x member
    exact List.all_eq_true.mp initialChecked x (List.mem_toFinset.mp member)
  · exact no_constant_of_commonCoordinateImages_zero order entry constantsMaskChecked
  · intro block listed x member v
    simp only [supported, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ver := List.all_eq_true.mp permissionBlock000 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock001 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock002 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock003 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock004 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock005 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock006 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock007 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock008 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock009 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))
    · have ver := List.all_eq_true.mp permissionBlock010 x member
      exact (entry.permissionCheck_iff order x v).mp
        (List.all_eq_true.mp ver v (List.mem_finRange (show Fin 143 from v)))

theorem archivedCoordinatePassed :
    ((certificate.witnesses.toList.drop 0).take 1).all originalWitnessChecker = true := by
  have exactSingle : (certificate.witnesses.toList.drop 0).take 1 = [.coordinate entry] := by
    rfl
  rw [exactSingle]
  change (entry.check order anchor && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨checked, rfl⟩

#print axioms checked
#print axioms archivedCoordinatePassed

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial19.SplitWitness000
