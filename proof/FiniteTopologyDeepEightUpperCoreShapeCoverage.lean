module

public import FiniteTopologyDeepEightUpperCoreShapeAudit
public import FiniteTopologyDeepEightUpperLayoutKeys

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- Each checked raw slice identifies exactly the rows generated at its
layout key and either eliminates or relabels each one. -/
structure UpperRawSliceAudit (n : Nat) (slice : UpperLayoutKey → List Rows)
    (roster : Array Rows) (probe : Fin n) where
  key : UpperLayoutKey
  entries : List (CoreShapePlan n)
  exactRows : entries.map CoreShapePlan.rows = slice key
  checked : entries.all (fun plan => plan.check roster probe) = true

/-- Equality of the checked key list and the mathematical key list
makes the raw-layout audit exhaustive. -/
theorem UpperRawSliceAudit.covers {n : Nat} {layout : List Rows}
    {slice : UpperLayoutKey → List Rows} {keys : List UpperLayoutKey} {roster : Array Rows} {probe : Fin n}
    (slices : List (UpperRawSliceAudit n slice roster probe))
    (complete : slices.map UpperRawSliceAudit.key = keys)
    (sourceSlices : ∀ {r}, r ∈ layout → ∃ key ∈ keys, r ∈ slice key)
    {r : Rows} (listed : r ∈ layout) (order : StrictOrder n r)
    (core : SaturatedRowsCore order) :
    ∃ (i : Nat) (s : Rows), roster[i]? = some s ∧ ∃ target : StrictOrder n s,
      Nonempty (CategoryOrder order ≃o CategoryOrder target) := by
  obtain ⟨key, present, located⟩ := sourceSlices listed
  rw [← complete] at present
  obtain ⟨chunk, _, rfl⟩ := List.mem_map.mp present
  rw [← chunk.exactRows] at located
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp located
  exact CoreShapePlan.sound (List.all_eq_true.mp chunk.checked entry member) order core

def MarkedCoreShapeAudit (n : Nat) (roster : Array Rows) (anchor : Fin n) :=
  { p : MarkedCoreShapePlan n // p.check roster anchor = true }

theorem MarkedCoreShapeAudit.covers {n : Nat} {raw marked : Array Rows} {anchor : Fin n}
    (data : List (MarkedCoreShapeAudit n marked anchor))
    (complete : data.map (fun w => w.val.rows) = raw.toList)
    {i : Nat} {r : Rows} (located : raw[i]? = some r)
    (order : StrictOrder n r) (mark : Fin n) :
    ∃ (j : Nat) (s : Rows), marked[j]? = some s ∧ ∃ target : StrictOrder n s,
      ∃ e : CategoryOrder order ≃o CategoryOrder target, e mark = anchor := by
  have listed : r ∈ raw.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? located)
  rw [← complete] at listed
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
  exact MarkedCoreShapePlan.sound entry.property order mark

#print axioms UpperRawSliceAudit.covers
#print axioms MarkedCoreShapeAudit.covers

end FiniteTopology.DeepEightCatalogue
