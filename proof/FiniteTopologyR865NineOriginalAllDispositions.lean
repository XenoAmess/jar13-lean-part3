module

public import FiniteTopologyR865NineOriginalDispositionWindow000
public import FiniteTopologyR865NineOriginalDispositionWindow001
public import FiniteTopologyR865NineOriginalDispositionWindow002
public import FiniteTopologyR865NineOriginalDispositionWindow003
public import FiniteTopologyR865NineOriginalDispositionWindow004
public import FiniteTopologyR865NineOriginalDispositionWindow005
public import FiniteTopologyR865NineOriginalDispositionWindow006
public import FiniteTopologyR865NineOriginalDispositionWindow007
public import FiniteTopologyR865NineOriginalDispositionWindow008
public import FiniteTopologyR865NineOriginalDispositionWindow009
public import FiniteTopologyR865NineOriginalDispositionWindow010
public import FiniteTopologyR865NineOriginalDispositionWindow011
public import FiniteTopologyR865NineOriginalDispositionWindow012
public import FiniteTopologyR865NineOriginalDispositionWindow013
public import FiniteTopologyR865NineOriginalDispositionWindow014
public import FiniteTopologyR865NineOriginalDispositionWindow015
public import FiniteTopologyR865NineOriginalDispositionWindow016
public import FiniteTopologyR865NineOriginalDispositionWindow017
public import FiniteTopologyR865NineOriginalDispositionWindow018
public import FiniteTopologyR865NineOriginalDispositionWindow019
public import FiniteTopologyR865NineOriginalDispositionWindow020
public import FiniteTopologyR865NineOriginalDispositionWindow021
public import FiniteTopologyR865NineOriginalDispositionWindow022
public import FiniteTopologyR865NineOriginalDispositionWindow023
public import FiniteTopologyR865NineOriginalDispositionWindow024
public import FiniteTopologyR865NineOriginalDispositionWindow025
public import FiniteTopologyR865NineOriginalDispositionWindow026
public import FiniteTopologyR865NineOriginalDispositionWindow027
public import FiniteTopologyR865NineOriginalDispositionWindow028
public import FiniteTopologyR865NineOriginalDispositionWindow029
public import FiniteTopologyR865NineOriginalDispositionWindow030
public import FiniteTopologyR865NineOriginalDispositionWindow031
public import FiniteTopologyR865NineOriginalDispositionWindow032
public import FiniteTopologyR865OriginalNineRosterOrderCheckAt

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

attribute [local irreducible] originalNineRows

theorem original_nine_all_dispositions :
    ∀ i < originalNineRows.size, OriginalNineDispositionAt i := by
  intro i bound
  have hi : i < 792 := originalNineRows_size ▸ bound
  have bin (bucket : Nat) (lim : bucket < 33) :
      ∀ j ∈ List.range' (bucket * 24) 24, OriginalNineDispositionAt j := by
    have valid : bucket = 0 ∨ bucket = 1 ∨ bucket = 2 ∨ bucket = 3 ∨ bucket = 4 ∨ bucket = 5 ∨ bucket = 6 ∨ bucket = 7 ∨ bucket = 8 ∨ bucket = 9 ∨ bucket = 10 ∨ bucket = 11 ∨ bucket = 12 ∨ bucket = 13 ∨ bucket = 14 ∨ bucket = 15 ∨ bucket = 16 ∨ bucket = 17 ∨ bucket = 18 ∨ bucket = 19 ∨ bucket = 20 ∨ bucket = 21 ∨ bucket = 22 ∨ bucket = 23 ∨ bucket = 24 ∨ bucket = 25 ∨ bucket = 26 ∨ bucket = 27 ∨ bucket = 28 ∨ bucket = 29 ∨ bucket = 30 ∨ bucket = 31 ∨ bucket = 32 := by omega
    rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact originalNineDispositions_window000
    · exact originalNineDispositions_window001
    · exact originalNineDispositions_window002
    · exact originalNineDispositions_window003
    · exact originalNineDispositions_window004
    · exact originalNineDispositions_window005
    · exact originalNineDispositions_window006
    · exact originalNineDispositions_window007
    · exact originalNineDispositions_window008
    · exact originalNineDispositions_window009
    · exact originalNineDispositions_window010
    · exact originalNineDispositions_window011
    · exact originalNineDispositions_window012
    · exact originalNineDispositions_window013
    · exact originalNineDispositions_window014
    · exact originalNineDispositions_window015
    · exact originalNineDispositions_window016
    · exact originalNineDispositions_window017
    · exact originalNineDispositions_window018
    · exact originalNineDispositions_window019
    · exact originalNineDispositions_window020
    · exact originalNineDispositions_window021
    · exact originalNineDispositions_window022
    · exact originalNineDispositions_window023
    · exact originalNineDispositions_window024
    · exact originalNineDispositions_window025
    · exact originalNineDispositions_window026
    · exact originalNineDispositions_window027
    · exact originalNineDispositions_window028
    · exact originalNineDispositions_window029
    · exact originalNineDispositions_window030
    · exact originalNineDispositions_window031
    · exact originalNineDispositions_window032
  have binLimit : i / 24 < 33 := by omega
  have belongs : i ∈ List.range' (i / 24 * 24) 24 := by
    apply List.mem_range'_1.mpr
    omega
  exact bin (i / 24) binLimit i belongs

#print axioms original_nine_all_dispositions

end FiniteTopology.R865SortedCorePrefix
