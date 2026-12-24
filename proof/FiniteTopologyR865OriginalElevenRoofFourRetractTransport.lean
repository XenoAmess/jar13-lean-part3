module

public import FiniteTopologyR865ElevenDenseMixedRetraction
import all FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour

open Topology
open R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
open private dense_mixed_of_order_retract orderMap from FiniteTopologyR865ElevenDenseMixedRetraction

/-- Retain the archived embedding and retraction. The donor's mixed-colouring
obstruction is provided by its already checked theorem. -/
def smallerRetractCheck (route : Route) : Bool :=
  orderCheck route.model.length route.model &&
    mapCheck route.model route.source route.embed &&
    mapCheck route.source route.model route.retract &&
    (List.range route.model.length).all
      (fun i => lookup route.retract (lookup route.embed i) == i)

theorem denies_of_checked_smaller_retract (route : Route)
    (checked : smallerRetractCheck route = true)
    (donor : ∀ order : StrictOrder route.model.length route.model,
      ¬ HasFirstMixedCocycleColouring (CategoryOrder order))
    (source : StrictOrder route.source.length route.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder source) := by
  intro original
  simp only [smallerRetractCheck, Bool.and_eq_true_iff] at checked
  obtain ⟨⟨⟨strict, forward⟩, back⟩, fixed⟩ := checked
  let target := orderCheck_sound strict
  let embed := orderMap target source forward
  let retract := orderMap source target back
  have retracts (i : CategoryOrder target) : retract (embed i) = i := by
    apply Fin.ext
    exact beq_iff_eq.mp (List.all_eq_true.mp fixed i.val (List.mem_range.mpr i.isLt))
  exact donor target (dense_mixed_of_order_retract embed retract retracts original)

#print axioms denies_of_checked_smaller_retract

end FiniteTopology.R865OriginalElevenRoofFour
