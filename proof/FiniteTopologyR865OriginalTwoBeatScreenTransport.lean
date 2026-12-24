module

public import FiniteTopologyR865OriginalAddSixTwoBeatLayouts
public import FiniteTopologyR865OriginalDoubleBeatEncoding
public import FiniteTopologyLSWeakDeletionEncodedDoubleDominator
public import FiniteTopologyLSWeakDeletionUntouchedBeatCore
public import FiniteTopologyR865ThirteenSevenTwoCoreCardAnalytic
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologyR865OriginalCoreExtremeStructures

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace FiniteTopology.WeakTwoTwelveSixTwo
open Topology ObstructionStructure WeakDeletionLevelLayouts
open private not_isolated_of_connected from FiniteTopologyModernSharpDropProof
open private WeakTwoThirteenSevenTwoModern.mapUpBeat WeakTwoThirteenSevenTwoModern.mapDownBeat
  from FiniteTopologyR865OriginalCoreExtremeStructures

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

/-- The finite terminal obligation after locating the surviving mark at a named attachment. -/
def OrdinaryTwoScreen (a : Nat) : Prop :=
  ∀ {m t k : Nat} (shape : OrdinaryAddFourLayout a m t k)
    {r : Rows} (listed : r ∈ layouts m t k)
    (sorted : minimaDegreeSorted (m+t+k) m r = true)
    (seed : StrictOrder (m+t+k) r)
    (base : CategoryOrder seed) (reaches : ∀ y, (comparabilitySetoid (CategoryOrder seed)).r y base)
    (core : NoBeat (CategoryOrder seed)) (maxCount : (maxima (CategoryOrder seed)).card = k)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder seed)) a)
    {d e : DownUpDescriptor}
    (middle : StrictOrder (m+t+k+1) (appendDownUp (m+t+k) r d))
    (full : StrictOrder (m+t+k+2) (appendDownUp (m+t+k+1) (appendDownUp (m+t+k) r d) e))
    (p : Fin (m+t+k)) (q : Fin (m+t+k+1))
    (ad1 : d.Admissible (m+t+k) r) (ad2 : e.Admissible (m+t+k+1) (appendDownUp (m+t+k) r d))
    (first : d.IsBeatInsertionWith r p) (second : e.IsBeatInsertionWith (appendDownUp (m+t+k) r d) q)
    (x : Fin (m+t+k)) (attachment : x = p ∨ x.castSucc = q)
    (point : IsWeakPoint (show CategoryOrder full from x.castSucc.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder full from x.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder full from x.castSucc.castSucc)))
    {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder full // y ≠ x.castSucc.castSucc}) b),
      3 ≤ b

theorem target_cover_floor_of_ordinary_two_screen
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {a b : Nat}
    (screen : OrdinaryTwoScreen a) (large : 4 ≤ a) (size : Nat.card P = a+6)
    {t : Finset P} (core : NoBeat t) (path : BeatDeletionPath (Finset.univ : Finset P) t)
    (cardCore : Nat.card t = a+4) (x : P) (point : IsWeakPoint x)
    (notBeat : ¬ (UpBeat x ∨ DownBeat x)) (connected : orderComponentCount P = 1)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : 3 ≤ b := by
  classical
  by_contra! low
  let whole : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨⟨retr,fixed⟩,⟨hom⟩⟩ := path.retained_orderRetraction_and_lowerHomotopy
  have original := before.of_homotopyEquiv
    ((lowerSetHomeomorph whole.symm).toHomotopyEquiv.trans hom).symm
  have initial := (orderComponentCount_eq_one_iff_connected x).mp connected
  let base := retr (whole.symm x)
  have reaches (y : t) : (comparabilitySetoid t).r y base := by
    have walk : (comparabilitySetoid t).r (retr (whole.symm y.val)) base :=
      (initial y.val).lift (fun z : P => retr (whole.symm z))
        (fun _ _ rel => rel.imp (fun le => retr.monotone (whole.symm.monotone le))
          (fun le => retr.monotone (whole.symm.monotone le)))
    have same : retr (whole.symm y.val) = y := Subtype.ext (fixed (whole.symm y.val) y.property)
    simpa only [same] using walk
  have two : 2 ≤ a := by omega
  have old : x ∈ t := marked_in_beat_core_of_ordinary_drop path x original cover (by omega)
  have coreNoWeak := noWeakPoint_of_noBeat_connected_ordinary_add_four base reaches two original cardCore.le core
  haveI : Nontrivial t := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have shape := noBeat_connected_ordinary_add_four_shapes base reaches core two original cardCore
  obtain ⟨r, listed, sorted, seed, ⟨e⟩⟩ := covers_of_levels_sorted_minima core
    (not_isolated_of_connected base reaches) rfl rfl rfl
  have gap : (Finset.univ : Finset P).card = t.card + 2 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at cardCore
    simp only [Nat.card_eq_fintype_card] at size
    rw [Finset.card_univ]
    omega
  obtain ⟨padding⟩ := path.doubleBeatEncoding gap seed e

  let labels := padding.labels.trans whole
  let xCore : t := ⟨x, old⟩
  let xSeed : CategoryOrder seed := e.symm xCore
  let mark : CategoryOrder padding.full := (show Fin _ from xSeed).castSucc.castSucc
  have aligned : labels mark = x := by
    change (padding.labels mark).val = x
    rw [padding.preserves]
    exact congrArg Subtype.val (e.apply_symm_apply xCore)
  have localPoint : IsWeakPoint mark :=
    (isWeakPoint_orderIso_iff labels mark).mpr (aligned.symm ▸ point)
  have localNonBeat : ¬ (UpBeat mark ∨ DownBeat mark) := by
    intro yes
    have preserved : UpBeat (labels mark) ∨ DownBeat (labels mark) :=
      yes.elim (Or.inl ∘ WeakTwoThirteenSevenTwoModern.mapUpBeat labels)
        (Or.inr ∘ WeakTwoThirteenSevenTwoModern.mapDownBeat labels)
    exact notBeat (aligned ▸ preserved)
  have localCore : NoBeat (CategoryOrder seed) := (noBeat_orderIso_iff e).mpr core
  have localNoWeak : NoWeakPoint (CategoryOrder seed) := fun y weak =>
    coreNoWeak (e y) ((isWeakPoint_orderIso_iff e y).mp weak)
  have attach : (show Fin _ from xSeed) = padding.firstAttachment ∨
      (show Fin _ from xSeed).castSucc = padding.secondAttachment :=
    weak_mark_of_double_append_eq_one_dominator seed padding.middle padding.full
      padding.firstAttachment padding.secondAttachment padding.firstAttached padding.secondAttached
      localNoWeak xSeed localPoint
  have localConnected (y : CategoryOrder seed) :
      (comparabilitySetoid (CategoryOrder seed)).r y (e.symm base) := by
    have transport :
        (comparabilitySetoid (CategoryOrder seed)).r (e.symm (e y)) (e.symm base) :=
      (reaches (e y)).lift e.symm
        (fun _ _ edge => edge.imp (fun h => e.symm.monotone h) (fun h => e.symm.monotone h))
    simpa only [e.symm_apply_apply] using transport
  have localOrdinary := original.of_homeomorph (lowerSetHomeomorph e)
  have localMax : (maxima (CategoryOrder seed)).card = (maxima t).card := by
    have matchMax (y : CategoryOrder seed) :
        y ∈ maxima (CategoryOrder seed) ↔ e y ∈ maxima t := by
      rw [mem_maxima,mem_maxima]
      exact (OrderIso.isMax_apply e).symm
    have equiv := e.toEquiv.subtypeEquiv matchMax
    simpa only [Fintype.card_coe] using Fintype.card_congr equiv
  let deleted : {y : CategoryOrder padding.full // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨labels.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (labels y = x)
      rw [← aligned, labels.injective.eq_iff])), labels.map_rel_iff'⟩
  exact (Nat.not_lt_of_ge (screen shape listed sorted seed (e.symm base) localConnected localCore localMax
    localOrdinary padding.middle padding.full padding.firstAttachment padding.secondAttachment
    padding.firstAdmissible padding.secondAdmissible padding.firstAttached padding.secondAttached xSeed
    attach localPoint localNonBeat (cover.of_homeomorph (lowerSetHomeomorph deleted)))) low

#print axioms target_cover_floor_of_ordinary_two_screen

end FiniteTopology.WeakTwoTwelveSixTwo

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology

/-- The original three remaining finite proof obligations imply the
ordinary-seven to ordinary-two exclusion at thirteen points. -/
theorem no_thirteen_seven_to_two_of_original_floors
    (beatFreeFloor : BeatFreeFloor) (oneBeatFloor : OneBeatFloor)
    (screen : WeakTwoTwelveSixTwo.OrdinaryTwoScreen 7)
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) (x : P) (point : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    (before : HasOrdinaryCategory (WithLowerSet P) 7) :
    ¬ HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2 := by
  intro cover
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    exact before.2 2 (by decide) (cover.of_homotopyEquiv e)
  obtain ⟨t, free, path⟩ := exists_beatCorePath (Finset.univ : Finset P)
  have cardCore := ordinary_two_core_card_at_seven beatFreeFloor oneBeatFloor
    path free size x point connected before cover
  have floor := WeakTwoTwelveSixTwo.target_cover_floor_of_ordinary_two_screen screen (by decide)
    size free path cardCore x point nonBeat connected before cover
  omega

#print axioms no_thirteen_seven_to_two_of_original_floors

end FiniteTopology.WeakTwoThirteenSevenTwoModern
