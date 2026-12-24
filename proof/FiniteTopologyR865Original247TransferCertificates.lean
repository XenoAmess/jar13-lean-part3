module

public import FiniteTopologyR865Original247RelabelingCanary
public import FiniteTopologyR490ArchivedNoBeatStreamingPrefixes

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open Topology R490FloorChecks WeakDeletionLevelLayouts WeakDeletionAddSixTwoBeatRawFloor7
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

def original247DonorBase : List Nat := [0, 0, 3, 3, 3, 15]

structure Original247Transfer where
  sourceTops : List Nat
  donorTops : List Nat
  permutation : List Nat

def Original247Transfer.relabel (base : List Nat) (entry : Original247Transfer) :
    ArchivedRelabeling :=
  ⟨rowsFromLower 13 (base ++ entry.sourceTops),
    rowsFromLower 13 (original247DonorBase ++ entry.donorTops), entry.permutation⟩

def Original247Transfer.check (base : List Nat) (entry : Original247Transfer) : Bool :=
  (entry.relabel base).check &&
    minimaDegreeSorted 13 2 (entry.relabel base).model &&
    ((entry.donorTops.length == 7) &&
      (entry.donorTops.all fun label => (nextMasks original247DonorBase).contains label) &&
      decide (entry.donorTops.Pairwise (· ≤ ·)))

private theorem member_of_sorted_masks {choices tops : List Nat}
    (chosen : ∀ m ∈ tops, m ∈ choices) (ascending : tops.Pairwise (· ≤ ·)) :
    tops ∈ listsNondecreasing choices tops.length := by
  induction tops generalizing choices with
  | nil => simp [listsNondecreasing]
  | cons head rest ih =>
    rcases List.pairwise_cons.mp ascending with ⟨least, sorted⟩
    have listed : head ∈ choices := chosen head (List.mem_cons_self)
    have allowed (m : Nat) (hm : m ∈ rest) : m ∈ choices.filter (fun x => decide (head ≤ x)) := by
      exact List.mem_filter.mpr ⟨chosen m (List.mem_cons_of_mem head hm), decide_eq_true (least m hm)⟩
    apply List.mem_flatMap.mpr
    exact ⟨head, listed, List.mem_map.mpr ⟨rest, ih allowed sorted, rfl⟩⟩

theorem original247_transfer_of_checked_rows {base : List Nat} {entries : List Original247Transfer}
    (checked : entries.all (Original247Transfer.check base) = true)
    (donorPrefix : R490FloorChecks.DirectPrefix.prefixCheckFast 12 2 7 7 [] [] original247DonorBase = true)
    {tops : List Nat} (listed : tops ∈ entries.map Original247Transfer.sourceTops)
    (source : StrictOrder 13 (rowsFromLower 13 (base ++ tops))) :
    ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
      R490FloorChecks.noBeatCheck 12 2 7 7 [] [] rows = true ∧
      minimaDegreeSorted 13 2 rows = true ∧
      Nonempty (CategoryOrder donor ≃o CategoryOrder source) := by
  obtain ⟨entry, inBank, rfl⟩ := List.mem_map.mp listed
  have accepted := List.all_eq_true.mp checked entry inBank
  simp only [Original247Transfer.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
  obtain ⟨⟨relabeled, degree⟩, ⟨⟨size, masks⟩, ascending⟩⟩ := accepted
  have chosen (mask : Nat) (member : mask ∈ entry.donorTops) :
      mask ∈ nextMasks original247DonorBase :=
    List.contains_iff_mem.mp (List.all_eq_true.mp masks mask member)
  have donorListed := member_of_sorted_masks chosen ascending
  rw [size] at donorListed
  rw [R490FloorChecks.DirectPrefix.prefixCheckFast_eq_list] at donorPrefix
  have tested := List.all_eq_true.mp donorPrefix entry.donorTops donorListed
  simp only [R490FloorChecks.noBeatCheckFast_eq, R490FloorChecks.rowsFromLowerFast_eq] at tested
  have rawSize : (entry.relabel base).raw.length = 13 := by simp [Original247Transfer.relabel, rowsFromLower]
  obtain ⟨donor, ⟨iso⟩⟩ := original247_orderIso_of_archived_relabeling rawSize source relabeled
  let toSource := @OrderIso.symm (CategoryOrder source) (CategoryOrder donor)
    source.toPartialOrder.toLE donor.toPartialOrder.toLE iso
  exact ⟨_, donor, tested, degree, ⟨toSource⟩⟩

#print axioms original247_transfer_of_checked_rows

end FiniteTopology.WeakDeletionAddSixNoBeat
