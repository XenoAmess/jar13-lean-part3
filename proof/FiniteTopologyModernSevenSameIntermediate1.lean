module

public import FiniteTopologyDeepEightLastInsertion
public import FiniteTopologyDeepEightDenseRetractSound
public import FiniteTopologyModernDeepMarkedSource
public import FiniteTopologyModernTwelveSevenSamePositive
public import FiniteTopologyWeakPointSpace
public import FiniteTopologyMarkedIsomorphism
public import Mathlib.Logic.Equiv.Fin.Basic
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology

def intermediateRows1 : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 184]

/-- The fixed marked intermediate associated to the second representative. -/
theorem intermediate1 : StrictOrder 11 intermediateRows1 :=
  orderCheck_sound (by decide +kernel)

def mark1 : Fin 11 := 2

private def appended (d : DownUpDescriptor) := appendDownUp 11 intermediateRows1 d

private def sameColor : DownUpDescriptor := ⟨4, 1272⟩

private def dense : DownUpDescriptor := ⟨0, 1276⟩

private theorem classified (d : DownUpDescriptor)
    (mem : d ∈ beatInsertionDescriptorsAt 11 intermediateRows1 mark1) :
    weakWithin (appended d) (List.range 12) mark1.castSucc.val = false ∨
      d = sameColor ∨ d = dense ∨
        markedIsoCheck (appended d) (TwelveDeepSevenRows.row (sourceSlot 1))
          mark1.castSucc (Fin.last 11) = true := by
  let test := fun d =>
    !weakWithin (appended d) (List.range 12) mark1.castSucc.val ||
      (decide (d.below = sameColor.below ∧ d.above = sameColor.above) ||
        (decide (d.below = dense.below ∧ d.above = dense.above) || markedIsoCheck (appended d)
          (TwelveDeepSevenRows.row (sourceSlot 1)) mark1.castSucc (Fin.last 11)))
  have checked : (beatInsertionDescriptorsAt 11 intermediateRows1 mark1).all test = true := by
    decide +kernel
  have eq_iff (x y : DownUpDescriptor) : x.below = y.below ∧ x.above = y.above ↔ x = y := by
    cases x
    cases y
    simp
  simpa [test, Bool.or_eq_true, eq_iff] using List.all_eq_true.mp checked d mem

private theorem blocksSameColor (ord : StrictOrder 12 (appended sameColor))
    (actual : HasAtlasProfile (ofRows ord mark1.castSucc) 7 2 7 1) : False := by
  have forbidden := (twelve_seven_two_source_irreducible (ofRows ord mark1.castSucc)
    (by change Nat.card (Fin 12) = 12; simp) actual).1
  apply (noSameColorBeat_mark_iff (P := (ofRows ord mark1.castSucc).Point)
    (ofRows ord mark1.castSucc).mark).mp forbidden
    (10 : Fin 12) (11 : Fin 12)
    (by change (10 : Fin 12) ≠ mark1.castSucc; decide +kernel)
    (by change (11 : Fin 12) ≠ mark1.castSucc; decide +kernel)
  apply Or.inr
  change strict (appended sameColor) 11 10 = true ∧
    ∀ z : Fin 12, strict (appended sameColor) z 10 = true →
      z = (11 : Fin 12) ∨ strict (appended sameColor) z 11 = true
  decide +kernel

private def denseSurvivorRows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 92, 636]

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- Realize deletion of any specified finite label by a checked survivor order. -/
noncomputable def chosenLabelDeleteIso {n : Nat} {r q : Rows} (ord : StrictOrder (n+1) r)
    (target : StrictOrder n q) (mark : Fin (n+1))
    (compares : ∀ a b : Fin n, strict q a b = strict r (mark.succAbove a) (mark.succAbove b)) :
    CategoryOrder target ≃o {z : CategoryOrder ord // z ≠ mark} where
  toEquiv := finSuccAboveEquiv mark
  map_rel_iff' := by
    intro a b
    let i : Fin n := a
    let j : Fin n := b
    change (mark.succAbove i = mark.succAbove j ∨
      strict r (mark.succAbove i) (mark.succAbove j) = true) ↔
      (i = j ∨ strict q i j = true)
    rw [Fin.succAbove_right_inj, compares i j]

private theorem blocksDense (ord : StrictOrder 12 (appended dense))
    (actual : HasAtlasProfile (ofRows ord mark1.castSucc) 7 2 7 1) : False := by
  classical
  let target : StrictOrder 11 denseSurvivorRows := orderCheck_sound (by decide +kernel)
  let survivor := chosenLabelDeleteIso ord target mark1.castSucc (by decide +kernel)
  obtain ⟨_, finite, _, ends⟩ := actual
  letI : Finite ((ofRows ord mark1.castSucc).Point) := finite
  letI := Fintype.ofFinite ((ofRows ord mark1.castSucc).Point)
  have endpoint := ends.holds.2.2
  have profile := endpoint.of_orderIso survivor
  have first := Nat.find_spec profile.2.2.1.1
  have depth : Nat.find profile.2.2.1.1 = 1 := profile.2.2.2
  rw [depth] at first
  exact (DeepEightComparability.no_firstCover_of_encodedDenseRetract target
    (orderCheck_sound (show orderCheck 8 [248,248,248,0,0,0,0,0] = true by decide +kernel))
    ![0,1,10,2,3,4,5,6] ![0,1,3,4,5,6,7,3,3,2,2]
    (by decide +kernel) (by decide +kernel)) first.1

/-- Any actual twelve-point source of this profile whose ordinary beat deletion
has the indicated marked intermediate is represented by public row 27. -/
theorem represented_of_intermediate1 (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) (actual : HasAtlasProfile M 7 2 7 1) (y : M.Point)
    (beat : UpBeat y ∨ DownBeat y)
    (base : CategoryOrder intermediate1 ≃o {z : M.Point // z ≠ y})
    (marked : (base mark1).val = M.mark) : Represents M 1 := by
  classical
  let restore := encodePinnedDownUp intermediate1 y base
  have dominated : BeatDominatedBy y M.mark := by
    obtain ⟨d, h⟩ : ∃ d, BeatDominatedBy y d := by
      rcases beat with ⟨d, h⟩ | ⟨d, h⟩
      · exact ⟨d, Or.inl h⟩
      · exact ⟨d, Or.inr h⟩
    exact twelve_seven_two_beat_dominated_by_mark M size actual h ▸ h
  have member := restore.mem_beatInsertionDescriptorsAt mark1 (marked.symm ▸ dominated)
  have pin := (restore.old mark1).trans marked
  have reversed : restore.iso.symm M.mark = mark1.castSucc :=
    restore.iso.symm_apply_eq.mpr pin.symm
  letI : Finite ((ofRows restore.order mark1.castSucc).Point) :=
    inferInstanceAs (Finite (Fin 12))
  have copied : HasAtlasProfile (ofRows restore.order mark1.castSucc) 7 2 7 1 :=
    actual.of_orderIso restore.iso.symm reversed
  rcases classified restore.descriptor member with nonweak | color | obstruction | iso
  · obtain ⟨_, finite, _, ends⟩ := copied
    letI : Finite ((ofRows restore.order mark1.castSucc).Point) := finite
    letI := Fintype.ofFinite ((ofRows restore.order mark1.castSucc).Point)
    have weak := (weakWithin_iff_isWeakPoint restore.order mark1.castSucc).mpr ends.holds.1
    exact False.elim (Bool.false_ne_true (nonweak.symm.trans weak))
  · have rejected (d : DownUpDescriptor) (ord : StrictOrder 12 (appended d))
        (h : HasAtlasProfile (ofRows ord mark1.castSucc) 7 2 7 1)
        (eq : d = sameColor) : False := by
      subst d
      exact blocksSameColor ord h
    exact False.elim (rejected restore.descriptor restore.order copied color)
  · have rejected (d : DownUpDescriptor) (ord : StrictOrder 12 (appended d))
        (h : HasAtlasProfile (ofRows ord mark1.castSucc) 7 2 7 1)
        (eq : d = dense) : False := by
      subst d
      exact blocksDense ord h
    exact False.elim (rejected restore.descriptor restore.order copied obstruction)
  · let representative := TwelveDeepSevenRows.order (sourceSlot 1)
    obtain ⟨raw, good⟩ := (markedIsoCheck_iff_orderIso restore.order representative).mp iso
    let label : CategoryOrder restore.order ≃o CategoryOrder representative := raw
    have good' : label mark1.castSucc = Fin.last 11 := good
    have fixed : label.symm (Fin.last 11) = mark1.castSucc :=
      label.symm_apply_eq.mpr good'.symm
    exact ⟨label.symm.trans restore.iso, (congrArg restore.iso fixed).trans pin⟩

private theorem row27_beat :
    BeatDominatedBy (show CategoryOrder (TwelveDeepSevenRows.order (sourceSlot 1)) from (0 : Fin 12))
      (show CategoryOrder (TwelveDeepSevenRows.order (sourceSlot 1)) from Fin.last 11) := by
  apply Or.inr
  change strict (TwelveDeepSevenRows.row (sourceSlot 1)) 11 0 = true ∧
    ∀ i : Fin 12, strict (TwelveDeepSevenRows.row (sourceSlot 1)) i 0 = true →
      i = Fin.last 11 ∨ strict (TwelveDeepSevenRows.row (sourceSlot 1)) i 11 = true
  decide +kernel

private theorem row27_intermediate :
    ∃ label : CategoryOrder intermediate1 ≃o
      {z : CategoryOrder (TwelveDeepSevenRows.order (sourceSlot 1)) // z ≠ (0 : Fin 12)},
      (label mark1).val = Fin.last 11 := by
  let source := TwelveDeepSevenRows.order (sourceSlot 1)
  let q : Rows := [1016,1016,736,0,0,0,0,0,0,0,996]
  let survivor := orderCheck_sound (show orderCheck 11 q = true by decide +kernel)
  let after := chosenLabelDeleteIso source survivor 0 (by decide +kernel)
  have congruent : markedIsoCheck intermediateRows1 q mark1 10 = true := by decide +kernel
  obtain ⟨encoded, pinned⟩ := (markedIsoCheck_iff_orderIso intermediate1 survivor).mp congruent
  let matched : CategoryOrder intermediate1 ≃o CategoryOrder survivor := encoded
  refine ⟨matched.trans after, ?_⟩
  change (after (matched mark1)).val = _
  have pin : matched mark1 = (10 : Fin 11) := pinned
  rw [pin]
  change ((0 : Fin 12).succAbove (10 : Fin 11)) = Fin.last 11
  decide +kernel

/-- The ordinary-deletion shape that characterizes the second representative. -/
def HasIntermediate1 (M : MarkedOrder.{0}) : Prop :=
  ∃ y : M.Point, (UpBeat y ∨ DownBeat y) ∧
    ∃ label : CategoryOrder intermediate1 ≃o {z : M.Point // z ≠ y},
      (label mark1).val = M.mark

/-- Within the actual fibre, this marked intermediate singles out public row 27. -/
theorem hasIntermediate1_iff_represented (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) (actual : HasAtlasProfile M 7 2 7 1) :
    HasIntermediate1 M ↔ Represents M 1 := by
  constructor
  · rintro ⟨y, beat, label, pinned⟩
    exact represented_of_intermediate1 M size actual y beat label pinned
  · rintro ⟨marked, pin⟩
    let rowOrder := TwelveDeepSevenRows.order (sourceSlot 1)
    let other : CategoryOrder rowOrder := (0 : Fin 12)
    let carried : {z : CategoryOrder rowOrder // z ≠ other} ≃o
        {z : M.Point // z ≠ marked other} :=
      ⟨marked.toEquiv.subtypeEquiv (fun z => (marked.injective.eq_iff).not.symm),
        fun {_ _} => marked.le_iff_le⟩
    obtain ⟨incident, fixed⟩ := row27_intermediate
    refine ⟨marked other, (row27_beat.of_orderIso marked).isBeat, incident.trans carried, ?_⟩
    change marked (incident mark1).val = M.mark
    rw [fixed]
    exact pin

#print axioms hasIntermediate1_iff_represented

#print axioms chosenLabelDeleteIso
#print axioms represented_of_intermediate1

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame