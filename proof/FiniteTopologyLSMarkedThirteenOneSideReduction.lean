module

public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport

@[expose] public section

/-! Preserve the full category and attainment profile along a checked beat trace. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

def reduceRows : Nat → Rows → List Nat → Option (Nat × Rows)
  | n, r, [] => some (n,r)
  | 0, _, _ :: _ => none
  | n+1, r, p :: rest =>
    if valid : p < n+1 then
      if beatWithin r (List.range (n+1)) p then
        reduceRows n (deletionRows r ⟨p,valid⟩) rest
      else none
    else none

theorem reduceRows_sound {n m : Nat} {r clean : Rows}
    (order : StrictOrder n r) {trace : List Nat}
    (computed : reduceRows n r trace = some (m,clean)) :
    ∃ reduced : StrictOrder m clean, ∀ w s d k,
      OrderCategoryDepthAt (CategoryOrder order) w s d k ↔
      OrderCategoryDepthAt (CategoryOrder reduced) w s d k := by
  induction trace generalizing n r with
  | nil =>
    have exactResult : n = m ∧ r = clean := by simpa [reduceRows] using computed
    obtain ⟨rfl,rfl⟩ := exactResult
    exact ⟨order,fun _ _ _ _ => Iff.rfl⟩
  | cons pointer rest ih =>
    cases n with
    | zero => simp [reduceRows] at computed
    | succ n =>
      by_cases legal : pointer < n+1
      · by_cases checked : beatWithin r (List.range (n+1)) pointer = true
        · let mark : Fin (n+1) := ⟨pointer,legal⟩
          let point : CategoryOrder order := mark
          let deleted := deletionOrder order mark
          have actualBeat := (beatWithin_full_iff order point).mp checked
          let after := cutIso (order := order) (p := mark) (x := point)
            (OrderIso.refl (CategoryOrder order)) rfl
          have restChecked : reduceRows n (deletionRows r mark) rest = some (m,clean) := by
            simpa only [reduceRows, dite_eq_left legal, checked, Bool.true_eq, ite_true,mark] using computed
          obtain ⟨reduced,exactRest⟩ := ih deleted restChecked
          refine ⟨reduced,fun w s d k => (?_ : OrderCategoryDepthAt (CategoryOrder order) w s d k ↔
            OrderCategoryDepthAt (CategoryOrder deleted) w s d k).trans (exactRest w s d k)⟩
          exact ⟨fun profile => ((orderCategoryDepthAt_iff_of_beatDeletion actualBeat).mp profile).of_orderIso after,
            fun profile => (orderCategoryDepthAt_iff_of_beatDeletion actualBeat).mpr (profile.of_orderIso after.symm)⟩
        · simp [reduceRows,legal,checked] at computed
      · simp [reduceRows,legal] at computed

#print axioms reduceRows_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
