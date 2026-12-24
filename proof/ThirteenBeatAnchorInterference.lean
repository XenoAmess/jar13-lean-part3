module

public import ThirteenOneBeatAnchoredScanner

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology

section Interference

variable {P : Type*} [PartialOrder P] {mark added : P}

private theorem wrong_dominator_impossible
    (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irred : NoSameColorBeat ((· = mark) : P → Prop))
    {y d : P} (away : d ≠ mark) : ¬ BeatDominatedBy y d := by
  intro h
  by_cases only : y = mark
  · subst y
    rcases h with ⟨lt,least⟩ | ⟨lt,greatest⟩
    · exact notBeat (Or.inl ⟨d,lt,least⟩)
    · exact notBeat (Or.inr ⟨d,lt,greatest⟩)
  · exact (noSameColorBeat_mark_iff mark).mp irred y d only away h

/-- If an old upper beat witness has the wrong anchor, the added point
must be a strict successor lying outside that witness's principal upper set. -/
theorem prevents_old_upper_beat
    (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irred : NoSameColorBeat ((· = mark) : P → Prop))
    (y d : {z : P // z ≠ added}) (away : d.val ≠ mark)
    (relative : y < d) (optimal : ∀ z : {z : P // z ≠ added}, y < z → d ≤ z) :
    y.val < added ∧ ¬ d.val ≤ added := by
  classical
  have bad := wrong_dominator_impossible notBeat irred (y := y.val) away
  have aNewRequired (edge : y.val < added → d.val ≤ added) : False := by
    apply bad
    refine Or.inl ⟨relative,fun z other => ?_⟩
    by_cases same : z = added
    · exact same.symm ▸ edge (same ▸ other)
    · exact optimal ⟨z,same⟩ other
  exact ⟨by_contra fun h => aNewRequired (fun edge => (h edge).elim),
    fun h => aNewRequired (fun _ => h)⟩

/-- If an old lower beat witness has the wrong anchor, the added point
must be a strict predecessor outside that witness's principal lower set. -/
theorem prevents_old_lower_beat
    (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irred : NoSameColorBeat ((· = mark) : P → Prop))
    (y d : {z : P // z ≠ added}) (away : d.val ≠ mark)
    (relative : d < y) (optimal : ∀ z : {z : P // z ≠ added}, z < y → z ≤ d) :
    added < y.val ∧ ¬ added ≤ d.val := by
  classical
  have bad := wrong_dominator_impossible notBeat irred (y := y.val) away
  have aNewRequired (edge : added < y.val → added ≤ d.val) : False := by
    apply bad
    refine Or.inr ⟨relative,fun z other => ?_⟩
    by_cases same : z = added
    · exact same.symm ▸ edge (same ▸ other)
    · exact optimal ⟨z,same⟩ other
  exact ⟨by_contra fun h => aNewRequired (fun edge => (h edge).elim),
    fun h => aNewRequired (fun _ => h)⟩

theorem downward_extension_rules_out_old_lower_anchors
    (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irred : NoSameColorBeat ((· = mark) : P → Prop))
    (below : added < mark) (markLeast : ∀ z, added < z → mark ≤ z)
    (y d : {z : P // z ≠ added}) (away : d.val ≠ mark)
    (relative : d < y) (optimal : ∀ z : {z : P // z ≠ added}, z < y → z ≤ d) :
    mark ≤ y.val ∧ ¬ mark ≤ d.val := by
  obtain ⟨newBeneath, outside⟩ := prevents_old_lower_beat notBeat irred y d away relative optimal
  exact ⟨markLeast y.val newBeneath, fun le => outside (below.le.trans le)⟩

theorem upward_extension_rules_out_old_upper_anchors
    (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irred : NoSameColorBeat ((· = mark) : P → Prop))
    (above : mark < added) (markGreatest : ∀ z, z < added → z ≤ mark)
    (y d : {z : P // z ≠ added}) (away : d.val ≠ mark)
    (relative : y < d) (optimal : ∀ z : {z : P // z ≠ added}, y < z → d ≤ z) :
    y.val ≤ mark ∧ ¬ d.val ≤ mark := by
  obtain ⟨newAbove, outside⟩ := prevents_old_upper_beat notBeat irred y d away relative optimal
  exact ⟨markGreatest y.val newAbove,fun le => outside (le.trans above.le)⟩

end Interference

#print axioms prevents_old_upper_beat
#print axioms prevents_old_lower_beat
#print axioms downward_extension_rules_out_old_lower_anchors
#print axioms upward_extension_rules_out_old_upper_anchors

end ThirteenNoBeatLayout.OneBeatCore
