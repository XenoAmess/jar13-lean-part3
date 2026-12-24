module

public import FiniteTopologyDeepEightSaturatedSourceGate
public import FiniteTopologyDeepEightSaturatedBranchAudits

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- A larger-core candidate's checked route to an excluded representative. -/
structure UpperCoreMarkWitness where
  origin : Rows
  mark : Fin 13
  index : Nat
  relabel : MarkedRelabel 13

def checkUpperCoreMark (data : List UpperCoreMarkWitness) (r : Rows) (mark : Fin 13) : Bool :=
  !markedScreen r mark || !survivorPeakGate r mark ||
    (match data.find? (fun w => w.origin == r && w.mark == mark) with
     | none => false
     | some hit =>
       match checkedCases[hit.index]? with
       | none => false
       | some entry => !entry.realized && decide (hit.relabel.correct r entry.rows mark 12))

theorem checkUpperCoreMark_excludes {data : List UpperCoreMarkWitness}
    {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (checked : checkUpperCoreMark data r mark = true) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  intro actual
  unfold checkUpperCoreMark at checked
  have weak := markedScreen_necessary order mark actual
  have peak := survivorPeakGate_necessary order mark actual
  simp only [weak, peak, Bool.not_true, Bool.false_or] at checked
  split at checked
  next => simp at checked
  next hit _ =>
    split at checked
    next => simp at checked
    next entry _ =>
      obtain ⟨negative, mapValid⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨target, labels, matched⟩ := MarkedRelabel.correct_sound (of_decide_eq_true mapValid) order
      let _ : Finite (ofRows target 12).Point := inferInstanceAs (Finite (Fin 13))
      have found := HasAtlasProfile.of_orderIso (M := ofRows order mark) (N := ofRows target 12)
        labels matched actual
      simp [(profile_iff_flag entry target).mp found] at negative

def checkBeatFreeLayoutRow (data : List UpperCoreMarkWitness) (r : Rows) : Bool :=
  !saturatedSourceCheck 13 r || (List.finRange 13).all (checkUpperCoreMark data r)

theorem checkBeatFreeLayoutRow_excludes {data : List UpperCoreMarkWitness}
    {r : Rows} (order : StrictOrder 13 r) (core : SaturatedRowsCore order) (mark : Fin 13)
    (checked : checkBeatFreeLayoutRow data r = true) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  have needed := saturatedSourceCheck_necessary order core
  unfold checkBeatFreeLayoutRow at checked
  simp only [needed, Bool.not_true, Bool.false_or] at checked
  exact checkUpperCoreMark_excludes order mark (List.all_eq_true.mp checked mark (List.mem_finRange mark))

def checkOneBeatCoreLayoutRow (data : List UpperCoreMarkWitness) (r : Rows) : Bool :=
  !saturatedSourceCheck 12 r || (List.finRange 12).all fun mark =>
    (beatInsertionDescriptorsAt 12 r mark).all fun descriptor =>
      checkUpperCoreMark data (appendDownUp 12 r descriptor) mark.castSucc

theorem checkOneBeatCoreLayoutRow_excludes {data : List UpperCoreMarkWitness}
    {r : Rows} {d : DownUpDescriptor} (order : StrictOrder 13 (appendDownUp 12 r d))
    (core : SaturatedRowsCore (preInsertionOrder order)) (mark : Fin 12)
    (listed : d ∈ beatInsertionDescriptorsAt 12 r mark)
    (checked : checkOneBeatCoreLayoutRow data r = true) :
    ¬ HasAtlasProfile (ofRows order mark.castSucc) 8 2 8 1 := by
  have needed := saturatedSourceCheck_necessary (preInsertionOrder order) core
  unfold checkOneBeatCoreLayoutRow at checked
  simp only [needed, Bool.not_true, Bool.false_or] at checked
  have allAtMark := List.all_eq_true.mp checked mark (List.mem_finRange mark)
  exact checkUpperCoreMark_excludes order mark.castSucc (List.all_eq_true.mp allAtMark d listed)

#print axioms checkUpperCoreMark_excludes
#print axioms checkBeatFreeLayoutRow_excludes
#print axioms checkOneBeatCoreLayoutRow_excludes

end FiniteTopology.DeepEightCatalogue
