module

public import FiniteTopologyDeepEightUpperCoreFastScreen

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- A single marked order from either canonical upper-core roster. -/
structure UpperMarkedEndpoint where
  rows : Rows
  screen : UpperCoreScreen

def UpperMarkedEndpoint.check13 (entry : UpperMarkedEndpoint) : Bool :=
  entry.screen.checkBeatFree entry.rows

def UpperMarkedEndpoint.check12 (entry : UpperMarkedEndpoint) : Bool :=
  (beatInsertionDescriptorsAt 12 entry.rows 11).all (entry.screen.checkOneBeatAtAnchor entry.rows)

theorem UpperMarkedEndpoint.excludes13 {entry : UpperMarkedEndpoint} (checked : entry.check13 = true)
    (order : StrictOrder 13 entry.rows) :
    ¬ HasAtlasProfile (ofRows order 12) 8 2 8 1 :=
  entry.screen.checkedBeatFree_excludes order checked

theorem UpperMarkedEndpoint.excludes12 {entry : UpperMarkedEndpoint} (checked : entry.check12 = true)
    {d : DownUpDescriptor} (listed : d ∈ beatInsertionDescriptorsAt 12 entry.rows 11)
    (order : StrictOrder 13 (appendDownUp 12 entry.rows d)) :
    ¬ HasAtlasProfile (ofRows order 11) 8 2 8 1 :=
  entry.screen.checkedOneBeatAtAnchor_excludes order (List.all_eq_true.mp checked d listed)

theorem UpperMarkedEndpoint.roster_excludes13 {roster : Array Rows}
    (entries : List { e : UpperMarkedEndpoint // e.check13 = true })
    (complete : entries.map (fun e => e.val.rows) = roster.toList)
    {index : Nat} {r : Rows} (found : roster[index]? = some r) (order : StrictOrder 13 r) :
    ¬ HasAtlasProfile (ofRows order 12) 8 2 8 1 := by
  have listed : r ∈ roster.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)
  rw [← complete] at listed
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
  exact UpperMarkedEndpoint.excludes13 entry.property order

theorem UpperMarkedEndpoint.roster_excludes12 {roster : Array Rows}
    (entries : List { e : UpperMarkedEndpoint // e.check12 = true })
    (complete : entries.map (fun e => e.val.rows) = roster.toList)
    {index : Nat} {r : Rows} (found : roster[index]? = some r)
    {d : DownUpDescriptor} (allowed : d ∈ beatInsertionDescriptorsAt 12 r 11)
    (order : StrictOrder 13 (appendDownUp 12 r d)) :
    ¬ HasAtlasProfile (ofRows order 11) 8 2 8 1 := by
  have listed : r ∈ roster.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)
  rw [← complete] at listed
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
  exact UpperMarkedEndpoint.excludes12 entry.property allowed order

#print axioms UpperMarkedEndpoint.roster_excludes13
#print axioms UpperMarkedEndpoint.roster_excludes12

end FiniteTopology.DeepEightCatalogue
