module

public import FiniteTopologyDeepEightSaturatedNormalForm
public import FiniteTopologyDeepEightPeakGate
public import FiniteTopologyLSRowConnectivityReflection

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open ObstructionStructure Topology

set_option linter.style.haveILetI false

def saturatedSourceCheck (n : Nat) (r : Rows) : Bool :=
  let live := List.range n
  let peaks := activePeakLabels r live
  (peaks.length == 8) && rowConnectivityCheck n r &&
    !(live.any (beatWithin r live)) && !pairedPeaksCheck r live peaks

private def fullActiveOrderIso {n : Nat} {r : Rows} (order : StrictOrder n r) :
    @OrderIso (ActiveVertices n (List.range n)) (CategoryOrder order)
      (activeOrder order (List.range n)).toLE order.toPartialOrder.toLE :=
  ⟨⟨Subtype.val, fun x => ⟨x, List.mem_range.mpr (show Fin n from x).isLt⟩,
    fun _ => Subtype.ext rfl, fun _ => rfl⟩, Iff.rfl⟩

/-- All four native layout gates follow from the actual connected
ordinary core and its saturated ordinary category. -/
theorem saturatedSourceCheck_necessary {n : Nat} {r : Rows} (order : StrictOrder n r)
    (core : SaturatedRowsCore order) : saturatedSourceCheck n r = true := by
  classical
  let live := List.range n
  let P := ActiveVertices n live
  let po : PartialOrder P := activeOrder order live
  letI : PartialOrder P := po
  letI : Fintype (CategoryOrder order) := Fintype.ofFinite _
  have original : SaturatedEightCore (CategoryOrder order) := core
  have active := original.of_orderIso (fullActiveOrderIso order)
  have conn := (rowConnectivityCheck_iff_orderComponentCount_one order).mpr original.connected
  have bounded : ∀ x ∈ live, x < n := fun _ hx => List.mem_range.mp hx
  have counts := (activePeakCount_eq order List.nodup_range bounded).trans active.peakCount
  have noPair := saturated_peaks_pair_check_false order List.nodup_range bounded counts active.ordinary
  have beatFree : live.any (beatWithin r live) = false := by
    apply Bool.eq_false_iff.mpr
    intro has
    obtain ⟨v, hv, check⟩ := List.any_eq_true.mp has
    let x : P := ⟨⟨v, bounded v hv⟩, hv⟩
    have claim : UpBeat x ∨ DownBeat x := (beatWithin_iff_active order bounded x).mp check
    exact claim.elim (active.noBeat x).1 (active.noBeat x).2
  change ((activePeakLabels r live).length == 8) && rowConnectivityCheck n r &&
    !(live.any (beatWithin r live)) && !pairedPeaksCheck r live (activePeakLabels r live) = true
  have ordinaryMax : (activePeakLabels r live).length = 8 := counts
  simp [ordinaryMax, conn, beatFree]
  exact noPair

#print axioms saturatedSourceCheck_necessary

end FiniteTopology.DeepEightScreen
