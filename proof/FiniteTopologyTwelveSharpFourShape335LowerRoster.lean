module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterData
public import FiniteTopologyLSWeakDeletionRankGatedCanonicalLowerRoster
public import FiniteTopologySortedLayerWideSupportBanks

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

set_option maxRecDepth 35000
set_option maxHeartbeats 0

def shape335LowerRoster : List Rows := [[0, 0, 0, 7, 7, 31], [0, 0, 0, 3, 7, 31], [0, 0, 0, 3, 15, 15], [0, 0, 0, 3, 5, 31], [0, 0, 0, 3, 7, 15], [0, 0, 0, 3, 3, 31], [0, 0, 0, 3, 5, 15], [0, 0, 0, 7, 7, 7], [0, 0, 0, 3, 3, 27], [0, 0, 0, 3, 3, 15], [0, 0, 0, 3, 7, 7], [0, 0, 0, 3, 5, 7], [0, 0, 0, 3, 5, 6], [0, 0, 0, 3, 3, 7], [0, 0, 0, 3, 3, 5], [0, 0, 0, 3, 3, 3]]

theorem shape335LowerRoster_checked : allNonzeroSuffix 3 (List.replicate 3 0)
    (fun initial => (shape335LowerRoster.any fun row => row == initial) || !canonicalLowerCheck 3 3 initial) = true := by
  decide +kernel

theorem shape335_cover_of_blocks {bank : Rows → RelabelBank}
    (tested : ∀ initial ∈ shape335LowerRoster, wideSupportLowerBlock 3 3 5 (bank initial) initial = true)
    (legal : ∀ initial, (bank initial).representatives.all (orderCheck 11) = true)
    {C : Type} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (mins : (ObstructionStructure.minima C).card = 3) (mids : (ObstructionStructure.middle C).card = 3)
    (maxs : (ObstructionStructure.maxima C).card = 5) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x)) :
    ∃ r, ∃ order : StrictOrder 11 r, Nonempty (CategoryOrder order ≃o C) ∧
      ∃ initial, r ∈ (bank initial).representatives := by
  have replay : canonicalRankGatedLocalScan 3 3 5 (fun _ => false) bank (fun _ => []) = true := by
    apply canonicalRankGatedLocalScan_of_roster shape335LowerRoster_checked
    intro initial found
    have same : (fun upper => rankPrefixRejects [] upper ||
        doubleSupportMixedLeaf 6 11 (fun _ => false) (bank initial) (prepare 3 3 initial) initial upper) =
        doubleSupportLeaf 6 11 (bank initial) (prepare 3 3 initial) initial := by
      funext upper
      simp only [rankPrefixRejects, List.any_nil, Bool.false_or, doubleSupportMixedLeaf,
        Bool.or_false, doubleSupportLeaf]
    change scanMasks (upperChoices initial) 5 0 (fun upper => rankPrefixRejects [] upper ||
      doubleSupportMixedLeaf 6 11 (fun _ => false) (bank initial) (prepare 3 3 initial) initial upper) = true
    rw [same]
    exact tested initial found
  obtain ⟨r, order, iso, direct | atBank⟩ := covers_of_canonicalRankGatedLocalScan legal
    (fun _ _ h => (List.not_mem_nil h).elim) replay core mins mids maxs noIsolated
  · contradiction
  · exact ⟨r, order, iso, atBank⟩

#print axioms shape335LowerRoster_checked
#print axioms shape335_cover_of_blocks

end FiniteTopology.SortedLayerCatalogue
