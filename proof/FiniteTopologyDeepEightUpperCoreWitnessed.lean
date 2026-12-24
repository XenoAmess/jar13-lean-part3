module

public import FiniteTopologyDeepEightUpperCoreAudit

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- Short witnesses for the layout tests before a mark or insertion is
chosen. Each alternative targets a necessary property of the source core. -/
inductive SourceCoreObstruction
  | wrongPeakCount
  | beat (point : Nat)
  | pairedPeaks (a b : Nat)

def SourceCoreObstruction.check (n : Nat) (r : Rows) : SourceCoreObstruction → Bool
  | .wrongPeakCount => activePeakCount r (List.range n) != 8
  | .beat point => (List.range n).contains point && beatWithin r (List.range n) point
  | .pairedPeaks a b =>
    let live := List.range n
    let peaks := activePeakLabels r live
    let chart := pairChartLabels r live a b
    peaks.contains a && peaks.contains b && (a != b) && greedyBeatContraction r chart.length chart

theorem SourceCoreObstruction.excludes {n : Nat} {r : Rows} (order : StrictOrder n r)
    (claim : SourceCoreObstruction) (checked : claim.check n r = true) :
    ¬ SaturatedRowsCore order := by
  intro actual
  have necessary := saturatedSourceCheck_necessary order actual
  unfold saturatedSourceCheck at necessary
  have outer := Bool.and_eq_true_iff.mp necessary
  have middle := Bool.and_eq_true_iff.mp outer.1
  have count := (Bool.and_eq_true_iff.mp middle.1).1
  have noBeat := middle.2
  have noPair := outer.2
  cases claim with
  | wrongPeakCount =>
    have opposite : activePeakCount r (List.range n) ≠ 8 := bne_iff_ne.mp checked
    exact opposite (beq_iff_eq.mp count)
  | beat point =>
    have facts := Bool.and_eq_true_iff.mp checked
    have emits : (List.range n).any (beatWithin r (List.range n)) = true :=
      List.any_eq_true.mpr ⟨point, List.contains_iff_mem.mp facts.1, facts.2⟩
    simp [emits] at noBeat
  | pairedPeaks a b =>
    let live := List.range n
    let peaks := activePeakLabels r live
    unfold SourceCoreObstruction.check at checked
    simp only [Bool.and_eq_true_iff] at checked
    have computed : pairedPeaksCheck r live peaks = true :=
      List.any_eq_true.mpr ⟨a, List.contains_iff_mem.mp checked.1.1.1,
        List.any_eq_true.mpr ⟨b, List.contains_iff_mem.mp checked.1.1.2,
          Bool.and_eq_true_iff.mpr ⟨checked.1.2, checked.2⟩⟩⟩
    change (!(pairedPeaksCheck r live peaks)) = true at noPair
    simp [computed] at noPair

structure WitnessedUpperCoreRow where
  rows : Rows
  source : Option SourceCoreObstruction

def WitnessedUpperCoreRow.checkBeatFree (data : List UpperCoreMarkWitness) (entry : WitnessedUpperCoreRow) : Bool :=
  match entry.source with
  | some claim => claim.check 13 entry.rows
  | none => (List.finRange 13).all (checkUpperCoreMark data entry.rows)

def WitnessedUpperCoreRow.checkOneBeat (data : List UpperCoreMarkWitness) (entry : WitnessedUpperCoreRow) : Bool :=
  match entry.source with
  | some claim => claim.check 12 entry.rows
  | none =>
    (List.finRange 12).all fun mark =>
      (beatInsertionDescriptorsAt 12 entry.rows mark).all fun descriptor =>
        checkUpperCoreMark data (appendDownUp 12 entry.rows descriptor) mark.castSucc

theorem WitnessedUpperCoreRow.checkedBeatFree_excludes {data : List UpperCoreMarkWitness}
    {entry : WitnessedUpperCoreRow} (checked : entry.checkBeatFree data = true)
    (order : StrictOrder 13 entry.rows) (core : SaturatedRowsCore order) (mark : Fin 13) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  unfold WitnessedUpperCoreRow.checkBeatFree at checked
  split at checked
  next claim _ => exact (claim.excludes order checked core).elim
  next =>
    exact checkUpperCoreMark_excludes order mark (List.all_eq_true.mp checked mark (List.mem_finRange mark))

theorem WitnessedUpperCoreRow.checkedOneBeat_excludes {data : List UpperCoreMarkWitness}
    {entry : WitnessedUpperCoreRow} (checked : entry.checkOneBeat data = true)
    {d : DownUpDescriptor} (order : StrictOrder 13 (appendDownUp 12 entry.rows d))
    (core : SaturatedRowsCore (preInsertionOrder order)) (mark : Fin 12)
    (listed : d ∈ beatInsertionDescriptorsAt 12 entry.rows mark) :
    ¬ HasAtlasProfile (ofRows order mark.castSucc) 8 2 8 1 := by
  unfold WitnessedUpperCoreRow.checkOneBeat at checked
  split at checked
  next claim _ => exact (claim.excludes (preInsertionOrder order) checked core).elim
  next =>
    have allAtMark := List.all_eq_true.mp checked mark (List.mem_finRange mark)
    exact checkUpperCoreMark_excludes order mark.castSucc (List.all_eq_true.mp allAtMark d listed)

#print axioms SourceCoreObstruction.excludes
#print axioms WitnessedUpperCoreRow.checkedBeatFree_excludes
#print axioms WitnessedUpperCoreRow.checkedOneBeat_excludes

end FiniteTopology.DeepEightCatalogue
