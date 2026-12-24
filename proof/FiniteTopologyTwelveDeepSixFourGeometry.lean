module

public import FiniteTopologyTwelveDeepSixFourCandidatePairs
public import FiniteTopologyTwelveSevenIrreducibleAllGeometry

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 48000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
open TwelveSevenShallowRealization
local instance {n : Nat} {r : Rows} (o : StrictOrder n r) : Fintype (CategoryOrder o) :=
  inferInstanceAs (Fintype (Fin n))

theorem all_geometries :
    selected.all (fun p => deletionCheck p && good p) = true := by decide +kernel

theorem checked_geometry {p : Candidate} (found : p ∈ selected) :
    ∃ (source : StrictOrder 12 p.1.row) (target : StrictOrder 11 p.2.row),
      orderComponentCount (CategoryOrder source) = 1 ∧
      IsWeakPoint (show CategoryOrder source from Fin.last 11) ∧
      NoSameColorBeat (fun y : CategoryOrder source => y = Fin.last 11) ∧
      Nonempty (CategoryOrder target ≃o {z : CategoryOrder source // z ≠ Fin.last 11}) ∧
      orderEuler 12 p.1.row ≠ 1 ∧ orderEuler 11 p.2.row ≠ 1 := by
  have entry := List.all_eq_true.mp all_geometries p found
  simp only [good, eulerCheck, Bool.and_eq_true, decide_eq_true_eq] at entry
  obtain ⟨deleted, shape, eulers⟩ := entry
  obtain ⟨source, connected, weak, fixed⟩ := source_of_checked shape
  obtain ⟨target, iso⟩ := deletion_of_checked deleted source
  exact ⟨source, target, connected, weak, fixed, iso, eulers⟩

#print axioms all_geometries
#print axioms checked_geometry
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
