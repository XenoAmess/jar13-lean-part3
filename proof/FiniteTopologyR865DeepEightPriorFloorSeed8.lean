module

public import FiniteTopologyR865DeepEightPriorFloorRoster
public import FiniteTopologyDeepEightMiddle8PrincipalResolved

@[expose] public section
namespace FiniteTopology.DeepEightCatalogue.PriorFloorSeed8
open MarkedOrder DeepEightSeedForms
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def roster : List PriorFloorMiddle := [
  PriorFloorMiddle.principal Middle8Principal000.group Middle8Principal000.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨475, by decide⟩,
  PriorFloorMiddle.closed ⟨476, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal003.group Middle8Principal003.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal004.group Middle8Principal004.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal005.group Middle8Principal005.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal006.group Middle8Principal006.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal007.group Middle8Principal007.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal008.group Middle8Principal008.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal009.group Middle8Principal009.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨477, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal011.group Middle8Principal011.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨478, by decide⟩,
  PriorFloorMiddle.closed ⟨479, by decide⟩,
  PriorFloorMiddle.closed ⟨480, by decide⟩,
  PriorFloorMiddle.closed ⟨481, by decide⟩,
  PriorFloorMiddle.closed ⟨482, by decide⟩,
  PriorFloorMiddle.closed ⟨483, by decide⟩,
  PriorFloorMiddle.closed ⟨484, by decide⟩,
  PriorFloorMiddle.closed ⟨485, by decide⟩,
  PriorFloorMiddle.closed ⟨486, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal021.group Middle8Principal021.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal022.group Middle8Principal022.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨487, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal024.group Middle8Principal024.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal025.group Middle8Principal025.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal026.group Middle8Principal026.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal027.group Middle8Principal027.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal028.group Middle8Principal028.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal029.group Middle8Principal029.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal030.group Middle8Principal030.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨488, by decide⟩,
  PriorFloorMiddle.closed ⟨489, by decide⟩,
  PriorFloorMiddle.closed ⟨490, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal034.group Middle8Principal034.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨491, by decide⟩,
  PriorFloorMiddle.closed ⟨492, by decide⟩,
  PriorFloorMiddle.closed ⟨493, by decide⟩,
  PriorFloorMiddle.closed ⟨494, by decide⟩,
  PriorFloorMiddle.closed ⟨495, by decide⟩,
  PriorFloorMiddle.closed ⟨496, by decide⟩,
  PriorFloorMiddle.closed ⟨497, by decide⟩,
  PriorFloorMiddle.closed ⟨498, by decide⟩,
  PriorFloorMiddle.closed ⟨499, by decide⟩,
  PriorFloorMiddle.closed ⟨500, by decide⟩,
  PriorFloorMiddle.closed ⟨501, by decide⟩,
  PriorFloorMiddle.closed ⟨502, by decide⟩,
  PriorFloorMiddle.closed ⟨503, by decide⟩,
  PriorFloorMiddle.closed ⟨504, by decide⟩,
  PriorFloorMiddle.closed ⟨505, by decide⟩,
  PriorFloorMiddle.closed ⟨506, by decide⟩,
  PriorFloorMiddle.closed ⟨507, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal052.group Middle8Principal052.checked (by decide +kernel),
  PriorFloorMiddle.principal Middle8Principal053.group Middle8Principal053.checked (by decide +kernel),
  PriorFloorMiddle.closed ⟨508, by decide⟩,
  PriorFloorMiddle.principal Middle8Principal055.group Middle8Principal055.checked (by decide +kernel)
]

private theorem roster_agrees :
    roster.map PriorFloorMiddle.prior = Middle8PrincipalResolved.audit.last := rfl

theorem floor_of_two_insertions
    {first last : DownUpDescriptor}
    (firstAllowed : first ∈ beatInsertionDescriptors 11 (rowsForSeed 8 8))
    (lastAllowed : last ∈ beatInsertionDescriptors 12 (appendDownUp 11 (rowsForSeed 8 8) first))
    (order : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 (rowsForSeed 8 8) first) last))
    (mark : Fin 13) {b j : Nat} (lower : b < 8)
    (actual : HasAtlasProfile (ofRows order mark) 8 2 b j) : 5 ≤ b :=
  Middle8PrincipalResolved.audit.floor_from_prior_roster roster roster_agrees firstAllowed lastAllowed order mark lower actual

#print axioms floor_of_two_insertions
end FiniteTopology.DeepEightCatalogue.PriorFloorSeed8
