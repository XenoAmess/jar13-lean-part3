module

public import FiniteTopologyLSWeakDeletionEncodedDoubleDominator

@[expose] public section

/-! After a beat extension, weakness at labels away from its dominator
can be tested before the extension. -/

namespace FiniteTopology
local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

theorem isWeakPoint_append_castSucc_iff_of_ne_attachment
    {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (source : StrictOrder n r) (extension : StrictOrder (n+1) (appendDownUp n r d))
    (w : Fin n) (attached : d.IsBeatInsertionWith r w) (x : Fin n) (different : x ≠ w) :
    IsWeakPoint (show CategoryOrder extension from x.castSucc) ↔
      IsWeakPoint (show CategoryOrder source from x) := by
  let relabel := appendDownUpDeleteLastOrderIso source extension
  let xOld : CategoryOrder source := x
  have beat : BeatDominatedBy (P := CategoryOrder extension) (Fin.last n) w.castSucc :=
    (appendDownUp_beatWitness_iff extension w).mpr attached
  have away : (relabel xOld).val ≠ (show CategoryOrder extension from w.castSucc) := by
    intro hit
    change x.castSucc = w.castSucc at hit
    exact different (Fin.castSucc_injective n hit)
  exact (isWeakPoint_iff_delete_beat_of_ne_attachment beat (relabel xOld) away).trans
    (isWeakPoint_orderIso_iff relabel xOld).symm

#print axioms isWeakPoint_append_castSucc_iff_of_ne_attachment
end FiniteTopology
