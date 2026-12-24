module

public import ThirteenBeatCoreSizeFloor
public import ThirteenBeatChainCertificates
public import ThirteenOneBeatCoreAnchoredCoordinates

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

theorem exists_eight_core_bounded_chain (n : Nat) :
    ∀ (P : Type) [order : PartialOrder P] [finite : Fintype P] [eq : DecidableEq P],
      Nat.card P = n → ∀ (base : P), (∀ x, (comparabilitySetoid P).r x base) →
      HasOrdinaryCategory (WithLowerSet P) 8 →
      ∃ k, BeatChainToNoBeat k P ∧ k + 10 ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ _ size base paths ordinary
    by_cases core : NoBeat P
    · have floor := ThirteenTenCore.ordinary_eight_connected_noBeat_minimum_size base paths core ordinary
      exact ⟨0,core,by omega⟩
    · have aBeat : ∃ t : P, UpBeat t ∨ DownBeat t := by
        by_contra! absence
        exact core absence
      obtain ⟨p,beat⟩ := aBeat
      let Q := {z : P // z ≠ p}
      have sizeQ : Nat.card Q + 1 = n := (deletedCard_add_one p).trans size
      have smaller : Nat.card Q < n := by omega
      obtain ⟨ordQ,baseQ,reachesQ⟩ := beatDeletion_ordinary_connected base paths beat ordinary
      obtain ⟨k,chain,bound⟩ := ih (Nat.card Q) smaller Q rfl baseQ reachesQ ordQ
      exact ⟨k+1,⟨p,beat,chain⟩,by omega⟩

theorem source_eight_has_at_most_three_ordinary_beat_deletions (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (actual : MarkedOrder.HasAtlasProfile M 8 1 7 1) :
    ∃ k ≤ 3, BeatChainToNoBeat k M.Point := by
  classical
  obtain ⟨_,finite,connected,profiles⟩ := actual
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have ends := MarkedOrder.WeakDeletionProfiles.holds profiles
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨k,chain,bound⟩ := exists_eight_core_bounded_chain 13 M.Point size M.mark reaches ends.2.1.1
  exact ⟨k,by omega,chain⟩

#print axioms source_eight_has_at_most_three_ordinary_beat_deletions

end ThirteenNoBeatLayout.OneBeatCore