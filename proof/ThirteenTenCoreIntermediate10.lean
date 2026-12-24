module

public import ThirteenTenCoreIntermediate10Part00
public import ThirteenTenCoreIntermediate10Part01
public import ThirteenTenCoreIntermediate10Part02
public import ThirteenTenCoreIntermediate10Part03
public import ThirteenTenCoreIntermediate10Part04
public import ThirteenTenCoreIntermediate10Part05
public import ThirteenTenCoreIntermediate10Part06
public import ThirteenTenCoreIntermediate10Part07
public import ThirteenTenCoreIntermediate10Part08
public import ThirteenTenCoreIntermediate10Part09
public import ThirteenTenCoreIntermediate10Part10
public import ThirteenTenCoreIntermediate10Part11
public import ThirteenTenCoreIntermediate10Part12
public import ThirteenTenCoreFirstRegrowth
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.Intermediate.S10

open FiniteTopology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def origin : Rows := [2044, 2044, 1024, 0, 0, 0, 0, 0, 0, 0, 0]
def buckets : List (List IndexedCoreLink) := [Part00.entries, Part01.entries, Part02.entries, Part03.entries, Part04.entries, Part05.entries, Part06.entries, Part07.entries, Part08.entries, Part09.entries, Part10.entries, Part11.entries, Part12.entries]
def linkBank : Array IndexedCoreLink := buckets.flatten.toArray
def coversInBlock (start count : Nat) : Bool :=
  ((((beatInsertionDescriptors 11 origin).drop start).take count).map (appendDownUp 11 origin)).all (hasCoreLink linkBank)

theorem sound {item : IndexedCoreLink} (listed : item ∈ linkBank) : item.link.checked = true := by
  have atList : item ∈ buckets.flatten := by simpa [linkBank] using listed
  obtain ⟨piece,inside,hit⟩ := List.mem_flatten.mp atList
  simp only [buckets,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp Part00.verified item hit
  · exact List.all_eq_true.mp Part01.verified item hit
  · exact List.all_eq_true.mp Part02.verified item hit
  · exact List.all_eq_true.mp Part03.verified item hit
  · exact List.all_eq_true.mp Part04.verified item hit
  · exact List.all_eq_true.mp Part05.verified item hit
  · exact List.all_eq_true.mp Part06.verified item hit
  · exact List.all_eq_true.mp Part07.verified item hit
  · exact List.all_eq_true.mp Part08.verified item hit
  · exact List.all_eq_true.mp Part09.verified item hit
  · exact List.all_eq_true.mp Part10.verified item hit
  · exact List.all_eq_true.mp Part11.verified item hit
  · exact List.all_eq_true.mp Part12.verified item hit

def coveredByLookup : Prop := ∀ d ∈ beatInsertionDescriptors 11 origin,
  hasCoreLink linkBank (appendDownUp 11 origin d) = true

#print axioms sound

end ThirteenTenCore.Intermediate.S10
