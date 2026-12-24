module
public import FiniteTopologyR865DeepEightTightFloorFromPriorAudits
public import FiniteTopologyR865DeepEightTightFloorFromLastChecks
public import FiniteTopologyR865DeepEightCanonicalFloorComplete

@[expose] public section
namespace FiniteTopology.DeepEightCatalogue
open MarkedOrder DeepEightScreen WeakTwoThirteenEightDeep

/-- The original terminal checks and the finite range of their relabel indices. -/
inductive PriorFloorMiddle where
  | principal (group : PrincipalInsertionGroup) (passed : group.check = true)
      (indices : group.source.original.witnesses.all
        (fun hit => decide (hit.index < twoBeatCases.length)) = true)
  | closed (index : Fin 509)

def PriorFloorMiddle.prior : PriorFloorMiddle → ResolvedIntermediateRow
  | .principal group passed _ => .ofPrincipal group passed
  | .closed index => .ofClosed index

theorem PriorFloorMiddle.floor (middle : PriorFloorMiddle)
    (live : middle.prior.rows ∉ closedIntermediateRows)
    {d : DownUpDescriptor} (listed : d ∈ beatInsertionDescriptorsAt 12 middle.prior.rows 11)
    (order : StrictOrder 13 (appendDownUp 12 middle.prior.rows d))
    {b j : Nat} (lower : b < 8) (actual : HasAtlasProfile (ofRows order 11) 8 2 b j) :
    5 ≤ b := by
  cases middle with
  | principal group passed indices =>
    exact PrincipalInsertionGroup.floor_of_checked passed
      (fun hit member => of_decide_eq_true (List.all_eq_true.mp indices hit member))
      listed order lower actual
      (fun entry member target profile => original_two_beat_cases_target_floor entry member target profile)
  | closed index =>
    let pos := Fin.cast closedIntermediateRows_count.symm index
    have member : closedIntermediateRows[pos.val] ∈ closedIntermediateRows := List.getElem_mem pos.isLt
    exact (live member).elim

theorem ResolvedTwoBeatAudit.floor_from_prior_roster {seed : Rows} (audit : ResolvedTwoBeatAudit seed)
    (roster : List PriorFloorMiddle) (same : roster.map PriorFloorMiddle.prior = audit.last)
    {first last : DownUpDescriptor} (firstAllowed : first ∈ beatInsertionDescriptors 11 seed)
    (lastAllowed : last ∈ beatInsertionDescriptors 12 (appendDownUp 11 seed first))
    (order : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 seed first) last)) (mark : Fin 13)
    {b j : Nat} (lower : b < 8) (actual : HasAtlasProfile (ofRows order mark) 8 2 b j) :
    5 ≤ b := by
  apply audit.floor_of_remaining firstAllowed lastAllowed order mark lower actual
  intro row located live d allowed target profile
  rw [← audit.lastRows, ← same, List.map_map] at located
  obtain ⟨middle, _, rfl⟩ := List.mem_map.mp located
  exact middle.floor live allowed target lower profile

#print axioms PriorFloorMiddle.floor
#print axioms ResolvedTwoBeatAudit.floor_from_prior_roster
end FiniteTopology.DeepEightCatalogue
