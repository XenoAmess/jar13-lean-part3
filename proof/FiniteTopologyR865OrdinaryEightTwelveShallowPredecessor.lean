module

public import FiniteTopologyR865OrdinaryEightElevenHeightOneModels
public import FiniteTopologyModernSharpDropProof
public import FiniteTopologySmallLSConnectedOrdinaryMinimum
public import ThirteenOneBeatCoreShape
public import ThirteenElevenCoreNormalForm
public import ThirteenTenCoreSeed
public import ThirteenBeatChainCertificates
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyPaddedWeakRestoration

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ContinuousMap ThirteenNoBeatLayout.OneBeatCore
open private eraseWholeOrderIso from FiniteTopologyPaddedWeakRestoration

private theorem incidence_target_has_height_one {g : Nat} (sizes : Fin g → Nat) :
    HeightLEOne (WeakTwoIncidenceBlock.Target sizes) := by
  intro x y z xy yz
  have xy' : x.val ≤ y.val ∧ ¬ y.val ≤ x.val := by
    have h : x.val < y.val := xy
    exact ⟨le_of_lt h,not_le_of_gt h⟩
  have yz' : y.val ≤ z.val ∧ ¬ z.val ≤ y.val := by
    have h : y.val < z.val := yz
    exact ⟨le_of_lt h,not_le_of_gt h⟩
  rcases x with ⟨a | a | a,ha⟩ <;> rcases y with ⟨b | b | b,hb⟩ <;> rcases z with ⟨c | c | c,hc⟩
  all_goals change WeakTwoIncidenceBlock.rel _ _ ∧ ¬ WeakTwoIncidenceBlock.rel _ _ at xy' yz'
  all_goals simp only [WeakTwoIncidenceBlock.rel, and_true, and_false, false_and, true_and,
    not_false_eq_true, not_true_eq_false] at xy' yz'
  all_goals first | exact ha (congrArg Sum.inl xy') | exact hb (congrArg Sum.inl yz') |
    exact xy'.2 xy'.1.symm | exact yz'.2 yz'.1.symm | contradiction

theorem excludes_deep_twelve_strict_target (M : MarkedOrder.{0}) [Finite M.Point] {b : Nat}
    (size : Nat.card M.Point = 12) (drop : b < 8) : ¬ HasAtlasProfile M 8 1 b 2 := by
  classical
  intro actual
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  obtain ⟨different,finite,connected,ends⟩ := actual
  obtain ⟨weak,before,after⟩ := ends.holds
  let sizes := sharpTwoBlockSizes 8 b
  obtain ⟨iso,pinned⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical weak M.mark
    ((orderComponentCount_eq_one_iff_connected M.mark).mp connected) (by decide) drop before.1 after.1 (by omega)
  let survivor : WeakTwoIncidenceBlock.Target sizes ≃o {z : M.Point // z ≠ M.mark} := by
    change {z : WeakTwoIncidenceBlock.Source sizes // z ≠ WeakTwoIncidenceBlock.mark sizes} ≃o _
    rw [← pinned]
    exact complementOrderIso iso (WeakTwoIncidenceBlock.mark sizes)
  have height : HeightLEOne {z : M.Point // z ≠ M.mark} := by
    intro x y z xy yz
    exact incidence_target_has_height_one sizes (survivor.symm.strictMono xy)
      (survivor.symm.strictMono yz)
  exact no_deep_target_of_height_one_survivor M height ⟨different,finite,connected,ends⟩

private theorem height_one_small_ordinary_eight_core {P : Type*} [PartialOrder P] [Fintype P]
    (base : P) (reaches : ∀ x, (comparabilitySetoid P).r x base)
    (core : NoBeat P) (small : Nat.card P ≤ 11)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) 8) : HeightLEOne P := by
  classical
  have lower := connected_ordinary_add_two_le_card P base reaches (by decide) ordinary
  have sizes : Nat.card P = 10 ∨ Nat.card P = 11 := by omega
  obtain ten | eleven := sizes
  · obtain ⟨iso⟩ := ThirteenTenCore.ordinary_eight_ten_noBeat_seed base reaches core ten ordinary
    have standard : HeightLEOne (CategoryOrder ThirteenTenCore.seedOrder) := by
      intro a b c
      exact (show ∀ x y z : Fin 10, strict ThirteenTenCore.seedRows x y = true →
        strict ThirteenTenCore.seedRows y z = true → False from by decide +kernel) a b c
    intro x y z xy yz
    exact standard (iso.symm.strictMono xy) (iso.symm.strictMono yz)
  · obtain ⟨r,_,_,⟨iso⟩⟩ := ThirteenElevenCore.ordinary_eight_eleven_noBeat_extremal
      P base reaches core ordinary eleven
    intro x y z xy yz
    exact ThirteenElevenCore.DepthTwoExtremalOrder.height
      (iso.strictMono xy) (iso.strictMono yz)

theorem excludes_deep_twelve_equal_ordinary_target (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) : ¬ HasAtlasProfile M 8 1 8 2 := by
  classical
  intro actual
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  obtain ⟨_,_,connected,ends⟩ := actual
  obtain ⟨weak,before,after⟩ := ends.holds
  let Q := {z : M.Point // z ≠ M.mark}
  let initial := (Finset.univ : Finset M.Point).erase M.mark
  let relabel : initial ≃o Q := eraseWholeOrderIso M.mark
  obtain ⟨t,core,path⟩ := exists_beatCorePath initial
  obtain ⟨⟨retract,fixed⟩,⟨fold⟩⟩ := path.orderRetraction_and_lowerHomotopy
  obtain ⟨point⟩ : Nonempty Q := nonempty_delete_weakPoint M.mark weak
  let base := retract (relabel.symm point)
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  have connectedQ (z : Q) : (comparabilitySetoid Q).r z point :=
    (comparability_delete_weakPoint_iff M.mark weak z point).mpr
      ((comparabilitySetoid M.Point).iseqv.trans (reaches z.val)
        ((comparabilitySetoid M.Point).iseqv.symm (reaches point.val)))
  have connectedT (z : t) : (comparabilitySetoid t).r z base := by
    let above : initial := ⟨z.val,path.subset z.property⟩
    have moved : (comparabilitySetoid t).r (retract (relabel.symm (relabel above))) base :=
      Relation.ReflTransGen.lift (fun x : Q => retract (relabel.symm x))
        (fun _ _ h => h.imp (fun le => retract.monotone (relabel.symm.monotone le))
          (fun le => retract.monotone (relabel.symm.monotone le)))
        (relabel above) point (connectedQ (relabel above))
    have back : retract above = z := Subtype.ext (fixed above z.property)
    simpa only [OrderIso.symm_apply_apply,back] using moved
  have targetSize : Nat.card Q = 11 := by
    have eq := deletedCard_add_one M.mark
    change Nat.card Q + 1 = Nat.card M.Point at eq
    omega
  have coreSize : Nat.card t ≤ 11 := by
    have le : Nat.card t ≤ Nat.card initial := Nat.card_le_card_of_injective
      (fun z : t => (⟨z.val,path.subset z.property⟩ : initial))
      (fun _ _ h => Subtype.ext (congrArg (fun z : initial => z.val) h))
    have same : Nat.card initial = Nat.card Q := Nat.card_congr relabel.toEquiv
    omega
  let equivalence : WithLowerSet Q ≃ₕ WithLowerSet t :=
    (lowerSetHomeomorph relabel.symm).toHomotopyEquiv.trans fold
  have height := height_one_small_ordinary_eight_core base connectedT core coreSize
    (after.1.of_homotopyEquiv equivalence.symm)
  obtain ⟨_,_,stableBefore,firstBefore⟩ := before
  obtain ⟨_,_,stableAfter,firstAfter⟩ := after
  have enough := leastStableSubdivisionDepth_le_of_weakDeletion_heightLEOne_beatPath
    M.mark weak reaches path height stableBefore stableAfter
  rw [firstBefore,firstAfter] at enough
  omega

theorem excludes_deep_twelve_target_le_eight (M : MarkedOrder.{0}) [Finite M.Point] {b : Nat}
    (size : Nat.card M.Point = 12) (bound : b ≤ 8) : ¬ HasAtlasProfile M 8 1 b 2 := by
  rcases Nat.lt_or_eq_of_le bound with small | rfl
  · exact excludes_deep_twelve_strict_target M size small
  · exact excludes_deep_twelve_equal_ordinary_target M size

#print axioms excludes_deep_twelve_strict_target
#print axioms excludes_deep_twelve_equal_ordinary_target
#print axioms excludes_deep_twelve_target_le_eight

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight