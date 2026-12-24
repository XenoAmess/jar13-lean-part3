module

public import FiniteTopologyR865Original317IndexedTargets00To02
public import FiniteTopologyR865Original317IndexedTargets02To04
public import FiniteTopologyR865Original317IndexedTargets04To06
public import FiniteTopologyR865Original317IndexedTargets06To08
public import FiniteTopologyR865Original317IndexedTargets08To10
public import FiniteTopologyR865Original317IndexedTargets10To12
public import FiniteTopologyR865Original317IndexedTargets12To14
public import FiniteTopologyR865Original317IndexedTargets14To16

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open WeakDeletionAddSixTwoBeat WeakDeletionAddSixTwoBeatRawFloor7

set_option maxRecDepth 42000
set_option maxHeartbeats 0

theorem indexed317TargetContains_complete (r : Rows) (present : r ∈ encodedTargetRows) :
    indexed317TargetContains r = true := by
  have checked : encodedTargetRows.all indexed317TargetContains = true := by
    simp only [encodedTargetRows, List.all_map, Function.comp_def, entries, List.all_append, indexed317TargetShard00_complete, indexed317TargetShard01_complete, indexed317TargetShard02_complete, indexed317TargetShard03_complete, indexed317TargetShard04_complete, indexed317TargetShard05_complete, indexed317TargetShard06_complete, indexed317TargetShard07_complete, indexed317TargetShard08_complete, indexed317TargetShard09_complete, indexed317TargetShard10_complete, indexed317TargetShard11_complete, indexed317TargetShard12_complete, indexed317TargetShard13_complete, indexed317TargetShard14_complete, indexed317TargetShard15_complete, Bool.and_self]
  exact List.all_eq_true.mp checked r present

theorem indexed317TargetContains_eq (r : Rows) :
    indexed317TargetContains r = originalTwoBeatTarget7Index.contains r := by
  rw [originalTwoBeatTarget7Index_eq]
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun found => List.contains_iff_mem.mpr (indexed317TargetContains_sound r found),
    fun present => indexed317TargetContains_complete r (List.contains_iff_mem.mp present)⟩

#print axioms indexed317TargetContains_complete
#print axioms indexed317TargetContains_eq

end FiniteTopology.WeakTwoThirteenSevenTwoModern
