module

public import FiniteTopologyLSWeakDeletionDependentBeatEnumeration

@[expose] public section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-! Connect the reflected early skip with the dependent mask normalization. -/

namespace FiniteTopology.DependentBeatScanner

private theorem keep_below {n : Nat} {r : Rows} (order : StrictOrder n r)
    (older : Fin n) (excluded : ¬ DownBeat (show CategoryOrder order from older)) :
    olderOppositeBeat false n r older = false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  obtain ⟨y, member, lower, greatest⟩ := lowerBeatWithin_iff.mp passed
  apply excluded
  refine ⟨⟨y, List.mem_range.mp member⟩, lower, ?_⟩
  intro z ltz
  rcases greatest (show Fin n from z).val (List.mem_range.mpr (show Fin n from z).isLt) ltz with
    equal | less
  · exact Or.inl (Fin.ext equal)
  · exact Or.inr less

private theorem keep_above {n : Nat} {r : Rows} (order : StrictOrder n r)
    (older : Fin n) (excluded : ¬ UpBeat (show CategoryOrder order from older)) :
    olderOppositeBeat true n r older = false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  obtain ⟨y, member, upper, least⟩ := upperBeatWithin_iff.mp passed
  apply excluded
  refine ⟨⟨y, List.mem_range.mp member⟩, upper, ?_⟩
  intro z ltz
  rcases least (show Fin n from z).val (List.mem_range.mpr (show Fin n from z).isLt) ltz with
    equal | less
  · exact Or.inl (Fin.ext equal)
  · exact Or.inr less

/-- Both actual append descriptors and the named old anchor occur in the
exact dependent enumeration. The original marked label is retained. -/
theorem exists_dependentParameters_of_encoded_beats
    {n : Nat} {r : Rows} {d e : DownUpDescriptor}
    (middle : StrictOrder (n+1) (appendDownUp n r d))
    (full : StrictOrder (n+2) (appendDownUp (n+1) (appendDownUp n r d) e))
    (anchor mark : Fin n)
    (dValid : d.Admissible n r) (eValid : e.Admissible (n+1) (appendDownUp n r d))
    (dBeat : d.IsBeatInsertionWith r anchor)
    (eBeat : e.IsBeatInsertionWith (appendDownUp n r d) mark.castSucc)
    (different : anchor ≠ mark)
    (rigid : ∀ {u v : CategoryOrder full}, (show CategoryOrder full from mark.castSucc.castSucc) ≠ u →
      BeatDominatedBy u v → v = mark.castSucc.castSucc) :
    ∃ above : Bool, ⟨above, anchor, d, e⟩ ∈ dependentParameters r mark := by
  rcases fits_dependent_masks_of_encoded_beats middle full anchor mark dValid eValid dBeat eBeat different rigid
    with ⟨fit, below⟩ | ⟨fit, above⟩
  · exact ⟨false, mem_dependentParameters_of_fits fit dValid eValid
      (fun _ ↦ keep_below middle (Fin.last n) below)⟩
  · exact ⟨true, mem_dependentParameters_of_fits fit dValid eValid
      (fun _ ↦ keep_above middle (Fin.last n) above)⟩

theorem mem_dependentRows_of_encoded_beats
    {n : Nat} {r : Rows} {d e : DownUpDescriptor}
    (middle : StrictOrder (n+1) (appendDownUp n r d))
    (full : StrictOrder (n+2) (appendDownUp (n+1) (appendDownUp n r d) e))
    (anchor mark : Fin n)
    (dValid : d.Admissible n r) (eValid : e.Admissible (n+1) (appendDownUp n r d))
    (dBeat : d.IsBeatInsertionWith r anchor)
    (eBeat : e.IsBeatInsertionWith (appendDownUp n r d) mark.castSucc)
    (different : anchor ≠ mark)
    (rigid : ∀ {u v : CategoryOrder full}, (show CategoryOrder full from mark.castSucc.castSucc) ≠ u →
      BeatDominatedBy u v → v = mark.castSucc.castSucc) :
    appendDownUp (n+1) (appendDownUp n r d) e ∈ dependentRows r mark := by
  obtain ⟨above, member⟩ :=
    exists_dependentParameters_of_encoded_beats middle full anchor mark dValid eValid dBeat eBeat different rigid
  exact List.mem_map.mpr ⟨⟨above, anchor, d, e⟩, member, rfl⟩

#print axioms exists_dependentParameters_of_encoded_beats
#print axioms mem_dependentRows_of_encoded_beats

end FiniteTopology.DependentBeatScanner