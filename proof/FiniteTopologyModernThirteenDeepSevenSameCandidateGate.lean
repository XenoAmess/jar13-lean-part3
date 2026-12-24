module

public import FiniteTopologyModernThirteenDeepSevenSameIrreducibleNormalForm
public import FiniteTopologyDeepEightPeakGate
public import FiniteTopologyDeepEightMarkedScreen
import all FiniteTopologyDeepEightPeakGate
import all FiniteTopologyDeepEightStrictDropMask
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

set_option linter.style.haveILetI false

open WeakDeletionMaskedBeat DeepEightScreen Topology ObstructionStructure
open private activePeakLabel_isMax from FiniteTopologyDeepEightPeakGate
open private upperSideDominates_sound lowerSideDominates_sound from FiniteTopologyDeepEightStrictDropMask

theorem markedScreen_necessary {r : Rows} (ord : StrictOrder 13 r) (pin : Fin 13)
    (actual : HasAtlasProfile (ofRows ord pin) 7 2 7 1)
    (irreducible : NoSameColorBeat (fun x : CategoryOrder ord => x = pin)) :
    markedScreen r pin = true := by
  classical
  let _ : Fintype ((ofRows ord pin).Point) := inferInstanceAs (Fintype (Fin 13))
  apply Bool.and_eq_true_iff.mpr
  constructor
  · let fail := (List.finRange 13).any fun x => (List.finRange 13).any fun d =>
      (d != pin) && (sideDominates (upperMasks 13 r) x d || sideDominates (lowerMasks 13 r) x d)
    change (!fail) = true
    have none : fail = false := by
      apply Bool.eq_false_iff.mpr
      intro caught
      obtain ⟨x,_,hx⟩ := List.any_eq_true.mp caught
      obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hx
      obtain ⟨opposed, domination⟩ := Bool.and_eq_true_iff.mp hd
      have witnessed : BeatDominatedBy (show CategoryOrder ord from x) (show CategoryOrder ord from d) := by
        rcases Bool.or_eq_true_iff.mp domination with upper | lower
        · exact upperSideDominates_sound ord upper
        · exact lowerSideDominates_sound ord lower
      have equal : d = pin :=
        irreducible_beat_dominator_eq_mark (ofRows ord pin) actual irreducible witnessed
      simp [equal] at opposed
    simp [none]
  · obtain ⟨_, _, _, endpoints⟩ := actual
    obtain ⟨weak, _, _⟩ := endpoints.holds
    exact (maskedWeak_iff ord pin).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ hi => List.mem_range.mp hi) pin).mpr
        ((weakWithin_iff_isWeakPoint ord pin).mpr weak))

theorem pair_rejected_at_exact_peak_count {n k : Nat} {r : Rows}
    (order : StrictOrder n r) {active : List Nat} (unique : active.Nodup)
    (bounded : ∀ x ∈ active, x < n) (exactCount : activePeakCount r active = k)
    (positive : 0 < k)
    (ordinary : @HasOrdinaryCategory (WithLowerSet (ActiveVertices n active))
      (@WithLowerSet.instTopologicalSpace (ActiveVertices n active) (activeOrder order active).toPreorder) k) :
    pairedPeaksCheck r active (activePeakLabels r active) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a, aPeak, outer⟩ := List.any_eq_true.mp yes
  obtain ⟨b, bPeak, inner⟩ := List.any_eq_true.mp outer
  obtain ⟨notEqual, accepted⟩ := Bool.and_eq_true_iff.mp inner
  let x : ActiveVertices n active :=
    ⟨⟨a, bounded a (List.mem_filter.mp aPeak).1⟩, (List.mem_filter.mp aPeak).1⟩
  let y : ActiveVertices n active :=
    ⟨⟨b, bounded b (List.mem_filter.mp bPeak).1⟩, (List.mem_filter.mp bPeak).1⟩
  have diff : x ≠ y := fun eq => (bne_iff_ne.mp notEqual)
    (congrArg (fun v : ActiveVertices n active => v.val.val) eq)
  have fewer := pairChartContraction_reduces_cover order unique bounded x y diff
    (activePeakLabel_isMax order bounded aPeak) (activePeakLabel_isMax order bounded bPeak) accepted
  rw [(activePeakCount_eq order unique bounded).symm.trans exactCount] at fewer
  exact ordinary.2 (k-1) (by omega) fewer

def sevenPeakGate (r : Rows) (active : List Nat) : Bool :=
  let peaks := activePeakLabels r active
  decide (7 ≤ peaks.length) &&
    (if peaks.length = 7 then !pairedPeaksCheck r active peaks else true)

theorem sevenPeakGate_necessary {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n)
    (ordinary : @HasOrdinaryCategory (WithLowerSet (ActiveVertices n active))
      (@WithLowerSet.instTopologicalSpace (ActiveVertices n active) (activeOrder order active).toPreorder) 7) :
    sevenPeakGate r active = true := by
  let P := ActiveVertices n active
  let po : PartialOrder P := activeOrder order active
  have count := activePeakCount_eq order unique bounded
  have enough : 7 ≤ activePeakCount r active := by
    rw [count]
    exact Nat.le_of_not_gt (fun few => ordinary.2 _ few (@categoricalCover_by_maximal_downsets P po _))
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true enough, ?_⟩
  by_cases equal : activePeakCount r active = 7
  · have excluded := pair_rejected_at_exact_peak_count order unique bounded equal (by decide) ordinary
    simp [show (activePeakLabels r active).length = 7 from equal, excluded]
  · simp [show (activePeakLabels r active).length ≠ 7 from equal]

def sameSevenCandidate (rows : Rows) (pin : Fin 13) : Bool :=
  markedScreen rows pin && sevenPeakGate rows (greedyCoreLabels rows 12 (survivorLabels pin))

theorem sameSevenCandidate_necessary {r : Rows} (order : StrictOrder 13 r) (pin : Fin 13)
    (actual : HasAtlasProfile (ofRows order pin) 7 2 7 1)
    (irreducible : NoSameColorBeat (fun x : CategoryOrder order => x = pin)) :
    sameSevenCandidate r pin = true := by
  classical
  let active := survivorLabels pin
  let terminal := greedyCoreLabels r 12 active
  letI : PartialOrder (ActiveVertices 13 active) := activeOrder order active
  letI : PartialOrder (ActiveVertices 13 terminal) := activeOrder order terminal
  let _ : Fintype ((ofRows order pin).Point) := inferInstanceAs (Fintype (Fin 13))
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 := fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  have marked := markedScreen_necessary order pin actual irreducible
  obtain ⟨_, _, _, endpoints⟩ := actual
  obtain ⟨_, _, after⟩ := endpoints.holds
  have carried : OrderCategoryDepthAt (ActiveVertices 13 terminal) 2 2 7 1 :=
    greedyCoreLabels_preserves_profile order 12 unique bounded
      (after.of_orderIso (survivorOrderIso order pin))
  have keeps := greedyCoreLabels_sublist r 12 (xs := active)
  exact Bool.and_eq_true_iff.mpr ⟨marked,
    sevenPeakGate_necessary order (unique.sublist keeps)
      (fun x hx => bounded x (keeps.subset hx)) carried.1⟩

#print axioms markedScreen_necessary
#print axioms pair_rejected_at_exact_peak_count
#print axioms sameSevenCandidate_necessary

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

