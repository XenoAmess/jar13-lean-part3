module

public import FiniteTopologyElevenDeepSixFourNineCoreFloor
public import FiniteTopologyModernCocycleClique
import all FiniteTopologyElevenDeepSixFourNineCoreFloor
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 0
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
open Topology ObstructionStructure T11DeepSixFour
open private FiniteTopology.MarkedOrder.T11DeepSixFour.core_retraction
  from FiniteTopologyElevenDeepSixFourNineCoreFloor

/-- The two lower corners may depend on the pair of selected upper corners.
The mark need not belong to the terminal core. -/
theorem five_tips_force_floor {P S : Type} [PartialOrder P] [DecidableEq P] [Fintype P]
    [PartialOrder S] {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (e : S ≃o t) (height : HeightLEOne S) (mark : P)
    (v : Fin 5 → S) (safe : ∀ i, (e (v i)).val ≠ mark)
    (pairs : ∀ i j, i ≠ j → v i ≠ v j ∧ ∃ a b : S, (e a).val ≠ mark ∧
      (e b).val ≠ mark ∧ a ≠ b ∧ a < v i ∧ a < v j ∧ b < v i ∧ b < v j) :
    ¬ HasCategoricalOpenCover (WithLowerSet {x : P // x ≠ mark}) 4 := by
  classical
  intro cover
  obtain ⟨_, fold, fixed⟩ := T11DeepSixFour.core_retraction path
  let Q := {x : P // x ≠ mark}
  let go : Q →o S :=
    ⟨fun x => e.symm (fold ⟨x.val, Finset.mem_univ x.val⟩),
      fun _ _ h => e.symm.monotone (fold.monotone h)⟩
  let keep (a : S) (h : (e a).val ≠ mark) : Q := ⟨(e a).val, h⟩
  have retr (a : S) (h : (e a).val ≠ mark) : go (keep a h) = a := by
    have eq : fold ⟨(e a).val, Finset.mem_univ _⟩ = e a :=
      Subtype.ext (fixed _ (e a).property)
    change e.symm (fold ⟨(e a).val, Finset.mem_univ _⟩) = a
    rw [eq, e.symm_apply_apply]
  let tips (i : Fin 5) := keep (v i) (safe i)
  have separates : ∀ i j, i ≠ j → ∃ (a b : Q) (w : BinaryOneCocycle Q),
      a ≤ tips i ∧ a ≤ tips j ∧ b ≤ tips i ∧ b ≤ tips j ∧
      w.weight a (tips i) - w.weight a (tips j) - w.weight b (tips i) + w.weight b (tips j) ≠ 0 := by
    intro i j diff
    obtain ⟨neq, a,b,ha,hb,ab,ai,aj,bi,bj⟩ := pairs i j diff
    let weight (x y : S) : ZMod 2 := if x = a ∧ y = v i then 1 else 0
    have diag (x : S) : weight x x = 0 := by
      unfold weight
      exact ite_eq_right (fun h => ai.ne (h.1.symm.trans h.2))
    have triangle (x y z : S) (xy : x ≤ y) (yz : y ≤ z) :
        weight x y + weight y z = weight x z := by
      rcases xy.eq_or_lt with rfl | lt
      · rw [diag, zero_add]
      rcases yz.eq_or_lt with rfl | gt
      · rw [diag, add_zero]
      exact (height lt gt).elim
    let c : BinaryOneCocycle Q :=
      ⟨fun x y => weight (go x) (go y), by
        intro x y z h k
        exact triangle _ _ _ (go.monotone h) (go.monotone k)⟩
    refine ⟨keep a ha, keep b hb, c, e.monotone ai.le, e.monotone aj.le,
      e.monotone bi.le, e.monotone bj.le, ?_⟩
    change weight (go (keep a ha)) (go (tips i)) - weight (go (keep a ha)) (go (tips j)) -
      weight (go (keep b hb)) (go (tips i)) + weight (go (keep b hb)) (go (tips j)) ≠ 0
    simp only [tips, retr]
    simp [weight, neq.symm, ab.symm]
  have five : HasCategoricalOpenCover (WithLowerSet Q) 5 := by
    obtain ⟨U, cat, all⟩ := id cover
    let select (i : Fin 5) : Fin 4 := if h : i.val < 4 then ⟨i.val,h⟩ else 0
    refine ⟨fun i => U (select i), fun i => cat _, ?_⟩
    intro x
    obtain ⟨i, inside⟩ := all x
    refine ⟨i.castSucc, ?_⟩
    have back : select i.castSucc = i := by simp [select, i.isLt]
    change x ∈ U (select i.castSucc)
    rw [back]
    exact inside
  have exactFive := ordinary_of_cocycle_clique tips separates five
  exact exactFive.2 4 (by decide) cover

#print axioms five_tips_force_floor
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
