module

public import FiniteTopologyModernSevenHeightOneSeedR6
import all FiniteTopologyModernSevenHeightOneSeedR6
public import FiniteTopologyModernTwelveSevenDeepRows
import all FiniteTopologyModernTwelveSevenDeepRows
public import FiniteTopologyModernTwelveSevenTwoBeatRows

public section

set_option linter.style.haveILetI false

/-! Ordinary beat folds to the ten-point r6 seed on fixed deep-seven source representatives. -/
namespace FiniteTopology.MarkedOrder.TwelveDeepSevenRows

open Topology

private structure FoldWitness where
  row : Fin 29
  first : Fin 12
  firstDominator : Fin 12
  second : Fin 12
  secondDominator : Fin 12
  seedLabel : Fin 10 → Fin 12

private def folds : List FoldWitness := [
  ⟨7, 0, 11, 3, 11, ![1, 11, 2, 5, 6, 7, 8, 9, 10, 4]⟩,
  ⟨14, 0, 11, 3, 11, ![1, 11, 2, 5, 6, 7, 8, 9, 10, 4]⟩,
  ⟨17, 0, 11, 3, 11, ![1, 11, 2, 5, 6, 7, 8, 9, 10, 4]⟩,
  ⟨20, 0, 11, 3, 11, ![1, 11, 2, 5, 6, 7, 8, 9, 10, 4]⟩,
  ⟨21, 0, 11, 3, 11, ![1, 11, 2, 5, 6, 7, 8, 9, 10, 4]⟩
]

private def getWitness (i : Fin 5) : FoldWitness :=
  folds[i.val]'(by simpa only [folds, List.length_cons, List.length_nil] using i.isLt)

def deepR6SourceSlot (i : Fin 5) : Fin 29 := (getWitness i).row

private def beatsOn (rel : Rows) (live : Fin 12 → Bool) (x y : Fin 12) : Bool :=
  (strict rel x y && (List.finRange 12).all (fun z => !(live z && strict rel x z) || leEncoded rel y z)) ||
  (strict rel y x && (List.finRange 12).all (fun z => !(live z && strict rel z x) || leEncoded rel z y))

private theorem beatsOn_sound {rel : Rows} {live : Fin 12 → Bool} {x y : Fin 12}
    (checked : beatsOn rel live x y = true) :
    (strict rel x y = true ∧ ∀ z : Fin 12, live z = true → strict rel x z = true →
      leEncoded rel y z = true) ∨
    (strict rel y x = true ∧ ∀ z : Fin 12, live z = true → strict rel z x = true →
      leEncoded rel z y = true) := by
  unfold beatsOn at checked
  rw [Bool.or_eq_true] at checked
  rcases checked with up | down
  · rw [Bool.and_eq_true] at up
    refine Or.inl ⟨up.1, fun z hz strictEdge => ?_⟩
    have point := List.all_eq_true.mp up.2 z (List.mem_finRange z)
    simpa only [hz, strictEdge, Bool.and_self, Bool.not_true, Bool.false_or] using point
  · rw [Bool.and_eq_true] at down
    refine Or.inr ⟨down.1, fun z hz strictEdge => ?_⟩
    have point := List.all_eq_true.mp down.2 z (List.mem_finRange z)
    simpa only [hz, strictEdge, Bool.and_self, Bool.not_true, Bool.false_or] using point

private def validFold (w : FoldWitness) : Bool :=
  let rel := row w.row
  decide (w.second ≠ w.first ∧ w.secondDominator ≠ w.first) &&
  beatsOn rel (fun _ => true) w.first w.firstDominator &&
  beatsOn rel (fun z => decide (z ≠ w.first)) w.second w.secondDominator &&
  decide (Function.Injective w.seedLabel) &&
  decide (∀ i : Fin 10, w.seedLabel i ≠ w.first ∧ w.seedLabel i ≠ w.second) &&
  decide (∀ i j : Fin 10, strict MarkedOrder.TwelveDeepSevenEndpoints.SeedR6.targetRows i j = strict rel (w.seedLabel i) (w.seedLabel j))

private theorem validFold_checked : ∀ i : Fin 5, validFold (getWitness i) = true := by
  decide +kernel

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- These five public representatives have the exact source category and depth
coordinates of the deep ordinary-seven fibre. -/
theorem source_profile_of_r6_representative (index : Fin 5) :
    OrderCategoryDepthAt (CategoryOrder (order (deepR6SourceSlot index))) 2 2 7 2 := by
  let w := getWitness index
  let rowOrder := order w.row
  let P := CategoryOrder rowOrder
  let t : P := w.first
  let Q := {v : P // v ≠ t}
  have checks : validFold w = true := validFold_checked index
  simp only [validFold, Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨⟨⟨⟨⟨liveSecond, first⟩, second⟩, injective⟩, stays⟩, allEdges⟩ := checks
  let z : Q := ⟨w.second, liveSecond.1⟩
  let R := {v : Q // v ≠ z}
  have beatT : UpBeat t ∨ DownBeat t := by
    rcases beatsOn_sound first with up | down
    · exact Or.inl ⟨w.firstDominator, up.1, fun v hv =>
        (leEncoded_iff rowOrder _ _).mp (up.2 v rfl hv)⟩
    · exact Or.inr ⟨w.firstDominator, down.1, fun v hv =>
        (leEncoded_iff rowOrder _ _).mp (down.2 v rfl hv)⟩
  have beatZ : UpBeat z ∨ DownBeat z := by
    let d : Q := ⟨w.secondDominator, liveSecond.2⟩
    have inScope (v : Q) : decide ((show Fin 12 from v.val) ≠ w.first) = true :=
      decide_eq_true v.property
    rcases beatsOn_sound second with up | down
    · exact Or.inl ⟨d, up.1, fun v hv =>
        (leEncoded_iff rowOrder _ _).mp (up.2 v.val (inScope v) hv)⟩
    · exact Or.inr ⟨d, down.1, fun v hv =>
        (leEncoded_iff rowOrder _ _).mp (down.2 v.val (inScope v) hv)⟩
  have countP : Nat.card P = 12 := by change Nat.card (Fin 12) = 12; simp
  have countQ : Nat.card Q + 1 = Nat.card P := deleteNatCard_add_one t
  have countR : Nat.card R + 1 = Nat.card Q := deleteNatCard_add_one z
  let numbering : R ≃ Fin 10 :=
    Finite.equivFinOfCardEq (by omega)
  let label (i : Fin 10) : R := ⟨⟨w.seedLabel i, (stays i).1⟩,
    fun same => (stays i).2 (congrArg (fun (v : Q) => v.val) same)⟩
  have injection : Function.Injective label :=
    fun _ _ eq => injective (congrArg (fun (v : R) => v.val.val) eq)
  have all : Function.Surjective (numbering ∘ label) :=
    Finite.surjective_of_injective (numbering.injective.comp injection)
  have onto : Function.Surjective label := by
    intro y
    obtain ⟨i, eq⟩ := all (numbering y)
    exact ⟨i, numbering.injective eq⟩
  let seed : StrictOrder 10 MarkedOrder.TwelveDeepSevenEndpoints.SeedR6.targetRows := orderCheck_sound (by decide +kernel)
  let relabel : CategoryOrder seed → R := fun i => label (show Fin 10 from i)
  have bijective : Function.Bijective relabel := ⟨injection, onto⟩
  let labels : CategoryOrder seed ≃o R := ⟨Equiv.ofBijective relabel bijective, by
    intro i j
    simp only [Equiv.ofBijective_apply]
    let a : Fin 10 := i
    let b : Fin 10 := j
    change (w.seedLabel a = w.seedLabel b ∨ strict (row w.row) (w.seedLabel a) (w.seedLabel b) = true) ↔
      (a = b ∨ strict MarkedOrder.TwelveDeepSevenEndpoints.SeedR6.targetRows a.val b.val = true)
    rw [injective.eq_iff, allEdges a b]⟩
  exact (orderCategoryDepthAt_iff_of_beatDeletion beatT).mpr
    ((orderCategoryDepthAt_iff_of_beatDeletion beatZ).mpr ((MarkedOrder.TwelveDeepSevenEndpoints.SeedR6.profile seed).of_orderIso labels.symm))

#print axioms source_profile_of_r6_representative

end FiniteTopology.MarkedOrder.TwelveDeepSevenRows
