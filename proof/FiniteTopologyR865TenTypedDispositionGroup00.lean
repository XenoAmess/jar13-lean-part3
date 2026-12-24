module

public import FiniteTopologyR865TenTypedDispositionBlock00Complete
public import FiniteTopologyR865TenTypedDispositionBlock01Complete
public import FiniteTopologyR865TenTypedDispositionBlock02Complete
public import FiniteTopologyR865TenTypedDispositionBlock03Complete
public import FiniteTopologyR865TenTypedDispositionBlock04Complete
public import FiniteTopologyR865TenTypedDispositionBlock05Complete

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_group_00 {block : Array Rows} (present : block ∈ [originalTallTenRosterBlock00, originalTallTenRosterBlock01, originalTallTenRosterBlock02, originalTallTenRosterBlock03, originalTallTenRosterBlock04, originalTallTenRosterBlock05])
    {row : Rows} (listed : row ∈ block.toList) : VerifiedTenSurvivorDisposition row := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact typed_original_dispositions_block_00 listed
  · exact typed_original_dispositions_block_01 listed
  · exact typed_original_dispositions_block_02 listed
  · exact typed_original_dispositions_block_03 listed
  · exact typed_original_dispositions_block_04 listed
  · exact typed_original_dispositions_block_05 listed

#print axioms typed_original_dispositions_group_00
end FiniteTopology.R865TenTargetReplay
