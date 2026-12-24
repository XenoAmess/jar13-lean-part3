module

public import FiniteTopologyLSThirteenFirstCoverSourceDenial
public import FiniteTopologyLSCheckedUnmarkedBeatPath

@[expose] public section

namespace FiniteTopology.ThirteenFirstCoverSourceDenial
open Topology CheckedUnmarkedBeatPath
universe u

/-- Check a relabeling of the live endpoint of a numeric beat path. -/
def inducedCoreLabelsCheck {n k : Nat} (raw core : Rows)
    (live : Finset (Fin n)) (labels : Fin k → Fin n) : Bool :=
  (List.finRange k).all (fun i => decide (labels i ∈ live)) &&
    ((List.finRange n).all (fun p => !(decide (p ∈ live)) ||
      (List.finRange k).any (fun i => labels i == p)) &&
      (List.finRange k).all (fun i => (List.finRange k).all (fun j =>
        ((labels i == labels j) == (i == j)) && (strict raw (labels i) (labels j) == strict core i j))))

theorem inducedCoreLabels_sound {n k : Nat} {raw core : Rows}
    (source : StrictOrder n raw) (target : StrictOrder k core)
    (live : Finset (Fin n)) (labels : Fin k → Fin n)
    (checked : inducedCoreLabelsCheck raw core live labels = true) :
    Nonempty (CategoryOrder target ≃o (show Finset (CategoryOrder source) from live)) := by
  letI : DecidableEq (CategoryOrder source) := inferInstanceAs (DecidableEq (Fin n))
  letI : DecidableEq (CategoryOrder target) := inferInstanceAs (DecidableEq (Fin k))
  simp only [inducedCoreLabelsCheck,Bool.and_eq_true] at checked
  obtain ⟨points,covers,relations⟩ := checked
  let f : CategoryOrder target → (show Finset (CategoryOrder source) from live) :=
    fun i => ⟨labels i,show labels i ∈ live from of_decide_eq_true (List.all_eq_true.mp points i (List.mem_finRange i))⟩
  have paired (i j : Fin k) :
      ((labels i == labels j) = (i == j)) ∧ strict raw (labels i) (labels j) = strict core i j := by
    have hit := List.all_eq_true.mp (List.all_eq_true.mp relations i (List.mem_finRange i)) j (List.mem_finRange j)
    exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2⟩
  have injective : Function.Injective f := by
    intro i j h
    have same : labels i = labels j := congrArg Subtype.val h
    have check := (paired i j).1
    rw [beq_iff_eq.mpr same] at check
    show (show Fin k from i) = (show Fin k from j)
    exact beq_iff_eq.mp check.symm
  have surjective : Function.Surjective f := by
    intro point
    let old : Fin n := point.val
    have covered := List.all_eq_true.mp covers old (List.mem_finRange old)
    have inside : old ∈ live := point.property
    rw [decide_eq_true inside,Bool.not_true,Bool.false_or] at covered
    obtain ⟨i,_,exactLabel⟩ := List.any_eq_true.mp covered
    have sameLabel : labels i = old := beq_iff_eq.mp exactLabel
    exact ⟨i,Subtype.ext sameLabel⟩
  refine ⟨⟨Equiv.ofBijective f ⟨injective,surjective⟩,?_⟩⟩
  intro i j
  change (labels i = labels j ∨ strict raw (labels i) (labels j) = true) ↔
    (i = j ∨ strict core (show Fin k from i) (show Fin k from j) = true)
  rw [(paired i j).2]
  exact or_congr ⟨fun h => injective (Subtype.ext h),fun h => congrArg labels h⟩ Iff.rfl

theorem denies_of_checked_beat_core {n k : Nat} {raw core : Rows}
    (source : StrictOrder n raw) (target : StrictOrder k core)
    (steps : List (Fin n × Fin n)) (labels : Fin k → Fin n)
    (pathCheck : checked raw Finset.univ steps = true)
    (nameCheck : inducedCoreLabelsCheck raw core (endpoint Finset.univ steps) labels = true)
    (denied : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder target) 1)) 2) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder source) 1)) 2 := by
  letI : Fintype (CategoryOrder source) := inferInstanceAs (Fintype (Fin n))
  letI : DecidableEq (CategoryOrder source) := inferInstanceAs (DecidableEq (Fin n))
  obtain ⟨iso⟩ := inducedCoreLabels_sound source target (endpoint Finset.univ steps) labels nameCheck
  exact denies_source_of_core (toBeatDeletionPath source Finset.univ steps pathCheck) target iso.symm denied

#print axioms denies_of_checked_beat_core
end FiniteTopology.ThirteenFirstCoverSourceDenial
