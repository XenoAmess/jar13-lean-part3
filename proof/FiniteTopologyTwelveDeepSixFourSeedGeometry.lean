module

public import FiniteTopologyTwelveDeepSixFourSeedSift
public import FiniteTopologyTwelveDeepSixFourSeedEarly
public import FiniteTopologyTwelveDeepSixFourSeedUpper
public import FiniteTopologyR490FloorCoreSoundness
public import FiniteTopologyDeepEightBeatFreeNormalForm
public import FiniteTopologySharpRiseElementary

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks

theorem checkedBankAddresses : firstBank = earlyRows ∧ smallBank = upperRows := by
  decide +kernel

theorem in_seeds_of_bank {r : Rows} (ord : StrictOrder 10 r)
    (listed : r ∈ bank)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (deep : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (CategoryOrder ord))) 2) :
    r ∈ seeds := by
  simp only [bank, List.mem_append, checkedBankAddresses.1, checkedBankAddresses.2] at listed
  rcases listed with (((retained | early) | small) | large)
  · exact retained
  · exact (deep (early_covers early ord)).elim
  · exact (upper_excludes small ord ordinary).elim
  · exact (large_excludes large ord ordinary).elim

theorem restrict_shape {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 10) (free : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 6 2)
    (check307 : LayoutCovered 3 0 7) (check316 : LayoutCovered 3 1 6)
    (check406 : LayoutCovered 4 0 6) : InSeedRoster P := by
  classical
  have normal := profile.1
  have peaks : 6 ≤ (maxima P).card := Nat.le_of_not_gt
    (fun small => normal.2 _ small categoricalCover_by_maximal_downsets)
  have width : Fintype.card P = 10 := by simpa only [Nat.card_eq_fintype_card] using size
  let _ : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ : Nonempty P := inferInstance
  have conn := (orderComponentCount_eq_one_iff_connected x).mp connected
  have noIso := nontrivial_connected_no_isolated x conn
  have failed := firstCoverDenied_of_stable_depth_two profile
  have enough := deep_noBeat_minima_ge_three free noIso failed
  have count := card_levels_without_isolated noIso
  have sum : (minima P).card + (middle P).card + (maxima P).card = 10 := by omega
  have tested : LayoutCovered (minima P).card (middle P).card (maxima P).card := by
    have shapes : ((minima P).card = 3 ∧ (middle P).card = 0 ∧ (maxima P).card = 7) ∨
        ((minima P).card = 3 ∧ (middle P).card = 1 ∧ (maxima P).card = 6) ∨
        ((minima P).card = 4 ∧ (middle P).card = 0 ∧ (maxima P).card = 6) := by omega
    rcases shapes with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
    · rw [a,b,c]
      exact check307
    · rw [a,b,c]
      exact check316
    · rw [a,b,c]
      exact check406
  obtain ⟨r, hit, sorted, modeled⟩ := covers_of_levels_sorted_minima free noIso rfl rfl rfl
  rw [sum] at sorted modeled
  obtain ⟨ord, ⟨e⟩⟩ := modeled
  have path (i : CategoryOrder ord) :
      (comparabilitySetoid (CategoryOrder ord)).r i (e.symm x) := by
    let rel (a b : P) := a ≤ b ∨ b ≤ a
    have route : Relation.ReflTransGen rel (e i) x := conn (e i)
    have lifted : (comparabilitySetoid (CategoryOrder ord)).r (e.symm (e i)) (e.symm x) :=
      Relation.ReflTransGen.lift e.symm
        (fun _ _ h => h.imp (fun le => e.symm.monotone le) (fun le => e.symm.monotone le))
        (e i) x route
    simpa only [OrderIso.symm_apply_apply] using lifted
  have old := normal.of_homeomorph (lowerSetHomeomorph e)
  have clear := (noBeat_orderIso_iff e).mpr free
  have valid := coreValid ord (by decide : 0 < 6) sorted (count_of_iso ord e rfl) clear _ path old
  have h := tested _ hit valid
  have deep := firstCoverDenied_of_stable_depth_two (profile.of_orderIso e)
  exact ⟨r, in_seeds_of_bank ord h old deep, ord, ⟨e⟩⟩

#print axioms checkedBankAddresses
#print axioms in_seeds_of_bank
#print axioms restrict_shape
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
