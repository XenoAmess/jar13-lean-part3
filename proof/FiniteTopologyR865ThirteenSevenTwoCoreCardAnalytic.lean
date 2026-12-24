module

public import FiniteTopologyR865OriginalTenPointCoreOrdinaryFloor

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology

/-- The thirteen-point consequence of the archived beat-free floor. -/
def BeatFreeFloor : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) (free : NoBeat P) (mark : P) (weak : IsWeakPoint mark)
    (connected : ∀ y, (comparabilitySetoid P).r y mark)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2), 4 ≤ (2 : Nat)

/-- The thirteen-point consequence of the archived one-beat floor. -/
def OneBeatFloor : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) (mark : P) (weak : IsWeakPoint mark)
    (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (connected : ∀ y, (comparabilitySetoid P).r y mark)
    (v : P) (beat : UpBeat v ∨ DownBeat v) (free : NoBeat {y : P // y ≠ v})
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2), 4 ≤ (2 : Nat)

/-- At the six-point excess in these two high ordinary categories, a two-chart
survivor requires exactly two beat deletions to a source core. -/
theorem ordinary_two_core_card_at_seven
    (beatFreeFloor : BeatFreeFloor) (oneBeatFloor : OneBeatFloor)
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (free : NoBeat t)
    (size : Nat.card P = 13) (x : P) (point : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) :
    Nat.card t = 11 := by
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    exact before.2 2 (by omega) (cover.of_homotopyEquiv e)
  let whole : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨e⟩ := path.lowerSubdivisionHomotopyEquiv 0
  have ordinary := before.of_homotopyEquiv
    ((lowerSetHomeomorph whole.symm).toHomotopyEquiv.trans e).symm
  have initial := (orderComponentCount_eq_one_iff_connected x).mp connected
  obtain ⟨⟨retr,fixed⟩,_⟩ := path.retained_orderRetraction_and_lowerHomotopy
  let base := retr (whole.symm x)
  have routes (y : t) : (comparabilitySetoid t).r y base := by
    have walk : (comparabilitySetoid t).r (retr (whole.symm y.val)) base :=
      (initial y.val).lift (fun z : P => retr (whole.symm z))
        (fun _ _ rel => rel.imp (fun le => retr.monotone (whole.symm.monotone le))
          (fun le => retr.monotone (whole.symm.monotone le)))
    have same : retr (whole.symm y.val) = y := Subtype.ext (fixed (whole.symm y.val) y.property)
    simpa only [same] using walk
  have lower := connected_ordinary_add_two_le_card t base routes (by omega) ordinary
  have upper : Nat.card t ≤ 13 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← size, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have choices : Nat.card t = 9 ∨ Nat.card t = 10 ∨ Nat.card t = 11 ∨
      Nat.card t = 12 ∨ Nat.card t = 13 := by omega
  rcases choices with eight | nine | ten | eleven | twelve
  · exact (no_two_cover_at_nine_point_source_core path eight size x point initial before cover).elim
  · exact (no_two_cover_at_ten_point_source_core path free nine size x point initial before cover).elim
  · exact ten
  · obtain ⟨y, beat, clean⟩ := one_step_of_card (n := 12) (by omega) free path eleven
    have floor := oneBeatFloor P size x point nonBeat initial y beat clean before cover
    omega
  · have full : t = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, size, twelve]
    subst t
    have floor := beatFreeFloor P size ((noBeat_orderIso_iff whole).mp free) x point initial before cover
    omega

#print axioms ordinary_two_core_card_at_seven

end FiniteTopology.WeakTwoThirteenSevenTwoModern
