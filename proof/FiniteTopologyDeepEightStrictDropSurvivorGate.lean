module

public import FiniteTopologyDeepEightStrictDropMask
public import FiniteTopologyDeepEightPeakGate

@[expose] public section

namespace FiniteTopology.DeepEightStrictDrop

open MarkedOrder DeepEightScreen Topology ObstructionStructure

/-- Ordinary greedy reduction of the deleted point's survivor preserves
both parts of the category-depth label. -/
theorem survivor_reduced_profile {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    {b j : Nat} (profile : HasAtlasProfile (ofRows order mark) 8 2 b j) :
    profileOnLabels order (greedyCoreLabels r 12 (survivorLabels mark)) 2 2 b j := by
  classical
  let active := survivorLabels mark
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 :=
    fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  letI : PartialOrder (ActiveVertices 13 active) := activeOrder order active
  let _ : Fintype (ofRows order mark).Point := inferInstanceAs (Fintype (Fin 13))
  obtain ⟨_, _, _, endpoints⟩ := profile
  obtain ⟨_, _, after⟩ := endpoints.holds
  exact greedyCoreLabels_preserves_profile order 12 unique bounded
    (after.of_orderIso (survivorOrderIso order mark))

/-- The maximal downsets of the terminal survivor give an ordinary cover. -/
theorem survivor_peak_lower_bound {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    {b j : Nat} (profile : HasAtlasProfile (ofRows order mark) 8 2 b j) :
    b ≤ activePeakCount r (greedyCoreLabels r 12 (survivorLabels mark)) := by
  classical
  let active := survivorLabels mark
  let terminalLabels := greedyCoreLabels r 12 active
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 :=
    fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  letI : PartialOrder (ActiveVertices 13 terminalLabels) := activeOrder order terminalLabels
  have terminal : OrderCategoryDepthAt (ActiveVertices 13 terminalLabels) 2 2 b j :=
    survivor_reduced_profile order mark profile
  have keeps := greedyCoreLabels_sublist r 12 (xs := active)
  have count := activePeakCount_eq order (unique.sublist keeps) (fun x h => bounded x (keeps.subset h))
  have tooFew : b ≤ (maxima (ActiveVertices 13 terminalLabels)).card :=
    Nat.le_of_not_gt (fun smaller => terminal.1.2 _ smaller categoricalCover_by_maximal_downsets)
  exact count.symm ▸ tooFew

def strictDropCandidate (rows : Rows) (mark : Fin 13) : Bool :=
  markedScreen rows mark && decide (5 ≤ activePeakCount rows (greedyCoreLabels rows 12 (survivorLabels mark)))

theorem strictDropCandidate_necessary (slot : Fin 3) {j : Nat}
    {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 (slot.val + 5) j) :
    strictDropCandidate r mark = true := by
  have bound := survivor_peak_lower_bound order mark profile
  have threshold : 5 ≤ activePeakCount r (greedyCoreLabels r 12 (survivorLabels mark)) := by omega
  exact Bool.and_eq_true_iff.mpr
    ⟨strict_drop_markedScreen_necessary slot order mark profile, decide_eq_true threshold⟩

#print axioms survivor_reduced_profile
#print axioms survivor_peak_lower_bound
#print axioms strictDropCandidate_necessary

end FiniteTopology.DeepEightStrictDrop

