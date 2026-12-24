module

public import FiniteTopologyR865TenTypedDispositionBlock12Complete
public import FiniteTopologyR865TenTypedDispositionBlock13Complete
public import FiniteTopologyR865TenTypedDispositionBlock14Complete
public import FiniteTopologyR865TenTypedDispositionBlock15Complete
public import FiniteTopologyR865TenTypedDispositionBlock16Complete
public import FiniteTopologyR865TenTypedDispositionBlock17Complete

public section
namespace FiniteTopology.R865TenTargetReplay

open Topology MaximalCensusReferee R865TenTargetGeometry R865TenClosedImage
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem typed_original_dispositions_group_02 {block : Array Rows} (present : block ∈ [originalTallTenRosterBlock12, originalTallTenRosterBlock13, originalTallTenRosterBlock14, originalTallTenRosterBlock15, originalTallTenRosterBlock16, originalTallTenRosterBlock17])
    {row : Rows} (listed : row ∈ block.toList) : VerifiedTenSurvivorDisposition row := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact typed_original_dispositions_block_12 listed
  · exact typed_original_dispositions_block_13 listed
  · exact typed_original_dispositions_block_14 listed
  · exact typed_original_dispositions_block_15 listed
  · exact typed_original_dispositions_block_16 listed
  · exact typed_original_dispositions_block_17 listed

#print axioms typed_original_dispositions_group_02
end FiniteTopology.R865TenTargetReplay
