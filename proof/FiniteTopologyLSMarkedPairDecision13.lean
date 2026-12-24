module

public import FiniteTopologyLSMarkedEndpointDecision13
public import FiniteTopologyLSMarkedCutDecision
public import FiniteTopologyModernMarkedProfile

@[expose] public section


namespace FiniteTopology.MarkedOrder

open Topology

theorem orderCheck_complete_of_order {n : Nat} {row : Rows}
    (order : StrictOrder n row) : orderCheck n row = true := by
  simp only [orderCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · intro i hi
    rw [show strict row i i = false from order.irrefl ⟨i,hi⟩]
    rfl
  · intro i hi j hj k hk
    cases first : strict row i j <;> cases second : strict row j k <;> simp [first,second]
    exact order.trans ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ first second

local instance {n : Nat} {row : Rows} (order : StrictOrder n row) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {row : Rows} (order : StrictOrder n row) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

/-- Decide a prescribed connected weak-two non-diagonal marked deletion. The
actual mark occupies the final index of the source. -/
def markedPairCheck (n : Nat) (row : Rows) (a i b j : Nat) : Bool :=
  if checked : orderCheck (n+1) row = true then
    let order := orderCheck_sound checked
    decide ((a,i) ≠ (b,j)) &&
      (weakWithin row (List.range (n+1)) n &&
        (markedConnectedCheck order (Fin.last n) &&
          (endpointCheck order a i && endpointCheck (lastCutOrder order) b j)))
  else false

theorem markedPairCheck_iff {n cap : Nat} {row : Rows} (criterion : BinaryOrderCriterion cap)
    (order : StrictOrder (n+1) row) (positive : 0 < n) (small : n+1 ≤ cap) (a i b j : Nat) :
    markedPairCheck n row a i b j = true ↔ HasAtlasProfile (ofRows order (Fin.last n)) a i b j := by
  let mark := (show CategoryOrder order from Fin.last n)
  let cut := lastCutOrder order
  let iso := lastCutOrderIso order cut (lastCutFits_lastCutRows n row)
  let M := ofRows order (Fin.last n)
  classical
  letI : Finite M.Point := by
    change Finite (Fin (n+1))
    infer_instance
  letI : Fintype M.Point := Fintype.ofFinite _
  letI : DecidableEq M.Point := Classical.decEq _
  let sourceIso : M.Point ≃o CategoryOrder order := by
    change CategoryOrder order ≃o CategoryOrder order
    exact OrderIso.refl _
  have checked := orderCheck_complete_of_order order
  rw [markedPairCheck, dif_pos checked]
  try dsimp only
  change (decide ((a,i) ≠ (b,j)) &&
      (weakWithin row (List.range (n+1)) n &&
        (markedConnectedCheck order (Fin.last n) &&
          (endpointCheck order a i && endpointCheck cut b j)))) = true ↔
    HasAtlasProfile M a i b j
  have atSource := endpointCheck_iff criterion order (Nat.zero_lt_succ n) small a i
  have atTarget := endpointCheck_iff criterion cut positive (by omega) b j
  have weakCheck : weakWithin row (List.range (n+1)) n = true ↔ IsWeakPoint M.mark :=
    weakWithin_iff_isWeakPoint order (Fin.last n)
  have connectedCheck : markedConnectedCheck order (Fin.last n) = true ↔
      orderComponentCount M.Point = 1 :=
    markedConnectedCheck_iff order (Fin.last n)
  simp only [Bool.and_eq_true, decide_eq_true_eq, atSource, atTarget]
  constructor
  · rintro ⟨changed,weak,connected,before,after⟩
    have target : OrderCategoryDepthAt {z : M.Point // z ≠ M.mark} 2 2 b j :=
      after.of_orderIso iso.symm
    exact ⟨changed, inferInstance, connectedCheck.mp connected, inferInstance,
      inferInstance, weakCheck.mp weak, before.of_orderIso sourceIso, target⟩
  · rintro ⟨changed,finite,connected,profiles⟩
    obtain ⟨weak,before,after⟩ := profiles.holds
    exact ⟨changed, weakCheck.mpr weak, connectedCheck.mpr connected,
      before.of_orderIso sourceIso.symm, after.of_orderIso iso⟩

#print axioms orderCheck_complete_of_order
#print axioms markedPairCheck_iff

end FiniteTopology.MarkedOrder