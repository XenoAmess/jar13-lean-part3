module

public import FiniteTopologyDeepEightUpperCoreEndpointCoverage

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen DeepEightPositive

/-- Check an explicit negative witness before evaluating the general filters. -/
def knownUpperEndpointNegative (data : List UpperCoreMarkWitness) (r : Rows) (mark : Fin 13) : Bool :=
  match data.find? (fun w => w.origin == r && w.mark == mark) with
  | none => false
  | some hit =>
    match checkedCases[hit.index]? with
    | none => false
    | some entry => !entry.realized && decide (hit.relabel.correct r entry.rows mark 12)

theorem knownUpperEndpointNegative_checks {data : List UpperCoreMarkWitness} {r : Rows} {mark : Fin 13}
    (found : knownUpperEndpointNegative data r mark = true) : checkUpperCoreMark data r mark = true := by
  change (!markedScreen r mark || !survivorPeakGate r mark || knownUpperEndpointNegative data r mark) = true
  simp only [found, Bool.or_true]

def UpperMarkedEndpoint.check13Priority (entry : UpperMarkedEndpoint) : Bool :=
  knownUpperEndpointNegative entry.screen.final entry.rows 12 || entry.check13

theorem UpperMarkedEndpoint.check13_of_priority {entry : UpperMarkedEndpoint}
    (checked : entry.check13Priority = true) : entry.check13 = true := by
  rcases Bool.or_eq_true_iff.mp checked with explicitWitness | verified
  · have found := knownUpperEndpointNegative_checks explicitWitness
    unfold UpperMarkedEndpoint.check13 UpperCoreScreen.checkBeatFree
    simp only [found, Bool.or_true]
  · exact verified

def UpperMarkedEndpoint.checkDescriptorPriority (entry : UpperMarkedEndpoint) (d : DownUpDescriptor) : Bool :=
  knownUpperEndpointNegative entry.screen.final (appendDownUp 12 entry.rows d) 11 ||
    entry.screen.checkOneBeatAtAnchor entry.rows d

theorem UpperMarkedEndpoint.checkDescriptor_of_priority {entry : UpperMarkedEndpoint} {d : DownUpDescriptor}
    (checked : entry.checkDescriptorPriority d = true) : entry.screen.checkOneBeatAtAnchor entry.rows d = true := by
  rcases Bool.or_eq_true_iff.mp checked with explicitWitness | verified
  · have found := knownUpperEndpointNegative_checks explicitWitness
    unfold UpperCoreScreen.checkOneBeatAtAnchor
    simp only [found, Bool.or_true]
  · exact verified

theorem UpperMarkedEndpoint.check12_of_priority {entry : UpperMarkedEndpoint}
    (verified : (beatInsertionDescriptorsAt 12 entry.rows 11).all entry.checkDescriptorPriority = true) :
    entry.check12 = true := by
  apply List.all_eq_true.mpr
  intro d admitted
  exact UpperMarkedEndpoint.checkDescriptor_of_priority (List.all_eq_true.mp verified d admitted)

#print axioms knownUpperEndpointNegative_checks
#print axioms UpperMarkedEndpoint.check13_of_priority
#print axioms UpperMarkedEndpoint.check12_of_priority

end FiniteTopology.DeepEightCatalogue
