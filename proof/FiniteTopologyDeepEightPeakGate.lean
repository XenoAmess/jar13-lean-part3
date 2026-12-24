module

public import FiniteTopologyDeepEightPeakPair

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open ObstructionStructure Topology MarkedOrder

def activePeakLabels (r : Rows) (active : List Nat) : List Nat :=
  active.filter fun x => !(active.any (strict r x))

def pairedPeaksCheck (r : Rows) (active peaks : List Nat) : Bool :=
  peaks.any fun a => peaks.any fun b =>
    (a != b) && (let chart := pairChartLabels r active a b
                 greedyBeatContraction r chart.length chart)

private theorem activePeakLabel_isMax {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (bounded : ∀ x ∈ active, x < n)
    {label : Nat} (listed : label ∈ activePeakLabels r active) :
    let x : ActiveVertices n active :=
      ⟨⟨label, bounded label (List.mem_filter.mp listed).1⟩, (List.mem_filter.mp listed).1⟩
    @IsMax _ (activeOrder order active).toLE x := by
  intro x y edge
  change x.val = y.val ∨ strict r x.val.val y.val.val = true at edge
  rcases edge with same | less
  · exact Or.inl same.symm
  · have contains : active.any (strict r label) = true :=
      List.any_eq_true.mpr ⟨y.val.val, y.property, less⟩
    have no : (!(active.any (strict r label))) = true := (List.mem_filter.mp listed).2
    simp only [contains, Bool.not_true, Bool.false_eq_true] at no

/-- With eight maximal vertices and ordinary category eight, no two
maximal downsets have a union certified as contractible. -/
theorem saturated_peaks_pair_check_false {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n)
    (eight : activePeakCount r active = 8)
    (ordinary : @HasOrdinaryCategory (WithLowerSet (ActiveVertices n active))
      (@WithLowerSet.instTopologicalSpace (ActiveVertices n active) (activeOrder order active).toPreorder) 8) :
    pairedPeaksCheck r active (activePeakLabels r active) = false := by
  apply Bool.eq_false_iff.mpr
  intro matched
  obtain ⟨a, aPeak, second⟩ := List.any_eq_true.mp matched
  obtain ⟨b, bPeak, compared⟩ := List.any_eq_true.mp second
  obtain ⟨unequal, accepted⟩ := Bool.and_eq_true_iff.mp compared
  let x : ActiveVertices n active :=
    ⟨⟨a, bounded a (List.mem_filter.mp aPeak).1⟩, (List.mem_filter.mp aPeak).1⟩
  let y : ActiveVertices n active :=
    ⟨⟨b, bounded b (List.mem_filter.mp bPeak).1⟩, (List.mem_filter.mp bPeak).1⟩
  have diff : x ≠ y := fun same => (bne_iff_ne.mp unequal)
    (congrArg (fun z : ActiveVertices n active => z.val.val) same)
  have fewer := pairChartContraction_reduces_cover order unique bounded x y diff
    (activePeakLabel_isMax order bounded aPeak) (activePeakLabel_isMax order bounded bPeak) accepted
  have count := (activePeakCount_eq order unique bounded).symm.trans eight
  rw [count] at fewer
  exact ordinary.2 7 (by decide) fewer

def eightPeakGate (r : Rows) (active : List Nat) : Bool :=
  let peaks := activePeakLabels r active
  decide (8 ≤ peaks.length) &&
    (if peaks.length = 8 then !pairedPeaksCheck r active peaks else true)

theorem eightPeakGate_necessary {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n)
    (ordinary : @HasOrdinaryCategory (WithLowerSet (ActiveVertices n active))
      (@WithLowerSet.instTopologicalSpace (ActiveVertices n active) (activeOrder order active).toPreorder) 8) :
    eightPeakGate r active = true := by
  let P := ActiveVertices n active
  let po : PartialOrder P := activeOrder order active
  have count := activePeakCount_eq order unique bounded
  have enough : 8 ≤ activePeakCount r active := by
    rw [count]
    exact Nat.le_of_not_gt (fun few => ordinary.2 _ few (@categoricalCover_by_maximal_downsets P po _))
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true enough, ?_⟩
  by_cases equal : activePeakCount r active = 8
  · have ruled := saturated_peaks_pair_check_false order unique bounded equal ordinary
    simp [show (activePeakLabels r active).length = 8 from equal, ruled]
  · simp [show (activePeakLabels r active).length ≠ 8 from equal]

def survivorPeakGate (r : Rows) (mark : Fin 13) : Bool :=
  eightPeakGate r (greedyCoreLabels r 12 (survivorLabels mark))

theorem survivorPeakGate_necessary {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 8 1) :
    survivorPeakGate r mark = true := by
  classical
  let active := survivorLabels mark
  let terminal := greedyCoreLabels r 12 active
  letI : PartialOrder (ActiveVertices 13 terminal) := activeOrder order terminal
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 :=
    fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  have keeps := greedyCoreLabels_sublist r 12 (xs := active)
  have after : OrderCategoryDepthAt (ActiveVertices 13 terminal) 2 2 8 1 :=
    survivorReducedProfile order mark profile
  exact eightPeakGate_necessary order (unique.sublist keeps)
    (fun x hx => bounded x (keeps.subset hx)) after.1

#print axioms saturated_peaks_pair_check_false
#print axioms eightPeakGate_necessary
#print axioms survivorPeakGate_necessary

end FiniteTopology.DeepEightScreen
