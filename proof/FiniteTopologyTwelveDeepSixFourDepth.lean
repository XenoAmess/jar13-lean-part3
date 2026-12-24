module

public import FiniteTopologyTwelveDeepSixFourDepthFacts

@[expose] public section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
open Topology ObstructionStructure
local instance {n : Nat} {r : Rows} (o : StrictOrder n r) : Fintype (CategoryOrder o) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (o : StrictOrder n r) : DecidableEq (CategoryOrder o) :=
  inferInstanceAs (DecidableEq (Fin n))


theorem model_realized (sem : ExactEndpoints) {p : Candidate} (mem : p ∈ selected) :
    ∃ o : StrictOrder 12 p.1.row,
      HasAtlasProfile (ofRows o (Fin.last 11)) 6 2 4 (depth p.2.positive) := by
  obtain ⟨source, target, connected, weak, _, ⟨iso⟩, e1, e2⟩ := checked_geometry mem
  have deletedConn := (rowConnectivityCheck_iff_orderComponentCount_one target).mp
    (List.all_eq_true.mp target_connected _ mem)
  obtain ⟨left, right, one, two⟩ := sem mem source target
  have d1 := actual_depth source (by decide) (by decide) connected e1 (by decide) left one
  have d2 := actual_depth target (by decide) (by decide) deletedConn e2 (by decide) right two
  have flag := List.all_eq_true.mp table_counts.2.2.1 _ mem
  have noFirst : p.1.positive = false := (Bool.not_eq_true' _).mp flag
  rw [noFirst] at d1
  let : Fintype (ofRows source (Fin.last 11)).Point := (inferInstance : Fintype (Fin 12))
  let : DecidableEq (ofRows source (Fin.last 11)).Point := (inferInstance : DecidableEq (Fin 12))
  have changed : (6, 2) ≠ (4, depth p.2.positive) := by simp
  exact ⟨source, ⟨changed, inferInstance, connected,
    ⟨inferInstance, inferInstance, weak, d1, d2.of_orderIso iso.symm⟩⟩⟩

#print axioms model_realized
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
