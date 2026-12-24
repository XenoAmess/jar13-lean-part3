module

public import FiniteTopologyR865TenTypedDispositionBlock30Complete
public import FiniteTopologyR865TenTypedDispositionBlock31Complete
public import FiniteTopologyR865TenTypedDispositionBlock32Complete
public import FiniteTopologyR865TenTypedDispositionBlock33Complete
public import FiniteTopologyR865TenTypedDispositionBlock34Complete
public import FiniteTopologyR865TenTypedDispositionBlock35Complete

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_group_05 {block : Array Rows} (present : block ∈ [originalTallTenRosterBlock30, originalTallTenRosterBlock31, originalTallTenRosterBlock32, originalTallTenRosterBlock33, originalTallTenRosterBlock34, originalTallTenRosterBlock35])
    {row : Rows} (listed : row ∈ block.toList) : VerifiedTenSurvivorDisposition row := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact typed_original_dispositions_block_30 listed
  · exact typed_original_dispositions_block_31 listed
  · exact typed_original_dispositions_block_32 listed
  · exact typed_original_dispositions_block_33 listed
  · exact typed_original_dispositions_block_34 listed
  · exact typed_original_dispositions_block_35 listed

#print axioms typed_original_dispositions_group_05
end FiniteTopology.R865TenTargetReplay
