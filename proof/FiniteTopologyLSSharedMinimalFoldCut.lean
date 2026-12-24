module

public import FiniteTopologyLSSharedMinimalFoldForests
public import FiniteTopologyLSForestPathCut
import all FiniteTopologyLSSharedMinimalFold
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

/-! At most one maximal principal ideal is separated from each forest chart
before folding the two attached minima. -/

namespace FiniteTopology.SharedMinimalFold

open Set SimpleGraph
open private strictBelow_eq_of_attachment from FiniteTopologyLSSharedMinimalFold

variable {P : Type*} [PartialOrder P] [Finite P] {x y z : P}

theorem foldedHull_acyclic_or_remove_maximal
    (minimum : IsMin x) (xy : x < y) (xz : x < z) (different : y ≠ z)
    (first : BeatDominatedBy y x) (second : BeatDominatedBy z x)
    (height : HeightLEOne (Retained y z))
    (covered : ∀ u : P, x < u → u ≠ y → u ≠ z → y < u ∨ z < u)
    {tips : Set (Survivor x)}
    (old : ∀ v ∈ tips, v.val ≠ y ∧ v.val ≠ z)
    (forest : (hasse (lowerHull tips)).IsAcyclic) :
    let g := foldPoint xy.ne xz.ne
    (hasse (lowerHull (g '' tips))).IsAcyclic ∨
      ∃ top ∈ tips, (hasse (lowerHull (g '' (tips \ {top})))).IsAcyclic := by
  classical
  dsimp only
  by_cases safe : FoldPreservesForest tips y z
  · exact Or.inl (foldedHull_isAcyclic_of_foldPreservesForest minimum xy xz different first second
      height covered old forest safe)
  · right
    have ht := heightLEOne_after_delete_shared_minimal_dominator minimum xy xz first second height
    let orig := lowerHull tips
    change ¬ ∀ a b : orig, a.val.val = y → b.val.val = z →
      ¬ (hasse orig).Reachable a b ∨ ∃ c : orig, (hasse orig).Adj a c ∧ (hasse orig).Adj b c at safe
    push_neg at safe
    obtain ⟨a,b,ay,bz,route,_⟩ := safe
    have aDifferent : a ≠ b := fun eq => different (ay.symm.trans
      ((congrArg (fun u : orig => u.val.val) eq).trans bz))
    have aNonadjacent : ¬ (hasse orig).Adj a b := by
      intro edge
      rcases (hasse_adj_iff_of_heightLEOne ht.subtype).mp edge with ab | ba
      · have strict : a.val.val < z := bz ▸ (show a.val.val < b.val.val from ab)
        exact a.val.property (strictBelow_eq_of_attachment minimum xz second strict)
      · have strict : b.val.val < y := ay ▸ (show b.val.val < a.val.val from ba)
        exact b.val.property (strictBelow_eq_of_attachment minimum xy first strict)
    obtain ⟨cut,awayA,awayB,toCut,separated⟩ :=
      forest_neighbor_cut_of_reachable_nonadjacent forest aDifferent aNonadjacent route
    have aboveA : a.val < cut.val := by
      rcases (hasse_adj_iff_of_heightLEOne ht.subtype).mp toCut with edge | edge
      · exact edge
      · have strict : cut.val.val < y := ay ▸ (show cut.val.val < a.val.val from edge)
        exact (cut.val.property (strictBelow_eq_of_attachment minimum xy first strict)).elim
    have cutTop : IsMax cut.val := by
      intro v worse
      rcases lt_or_eq_of_le worse with rising | h
      · exact (ht aboveA rising).elim
      · exact h.symm.le
    have cutTip : cut.val ∈ tips := by
      obtain ⟨p,member,below⟩ := cut.property
      exact (cutTop.eq_of_le below).symm ▸ member
    refine ⟨cut.val,cutTip,?_⟩
    let smaller := tips \ {cut.val}
    let trim := lowerHull smaller
    have subset : trim ⊆ orig \ {cut.val} := lowerHull_remove_maximal_subset cutTop
    let copy (p : trim) : {v : orig // v ≠ cut} :=
      ⟨⟨p.val,(subset p.property).1⟩, fun eq =>
        (subset p.property).2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val eq))⟩
    let toCutGraph : hasse trim →g (hasse orig).induce {v : orig | v ≠ cut} :=
      ⟨copy, fun {i j} adj => by
        change (hasse orig).Adj (copy i).val (copy j).val
        have compare : i < j ∨ j < i :=
          (hasse_adj_iff_of_heightLEOne (show HeightLEOne trim from ht.subtype)).mp adj
        exact (hasse_adj_iff_of_heightLEOne ht.subtype).mpr compare⟩
    let toOriginal := (SimpleGraph.Embedding.induce {v : orig | v ≠ cut}).toHom.comp toCutGraph
    have injection : Function.Injective toOriginal := fun _ _ eq =>
      Subtype.ext (congrArg (fun v : orig => v.val) eq)
    have trimmedForest : (hasse trim).IsAcyclic := by
      intro u walk cycle
      exact forest (walk.map toOriginal) (cycle.map injection)
    have safeAfterCut : FoldPreservesForest smaller y z := by
      intro u v uy vz
      left
      intro hit
      have uCopy : copy u = ⟨a,awayA⟩ :=
        Subtype.ext (Subtype.ext (Subtype.ext (uy.trans ay.symm)))
      have vCopy : copy v = ⟨b,awayB⟩ :=
        Subtype.ext (Subtype.ext (Subtype.ext (vz.trans bz.symm)))
      exact separated (uCopy ▸ vCopy ▸ hit.map toCutGraph)
    exact foldedHull_isAcyclic_of_foldPreservesForest minimum xy xz different first second height
      covered (fun p hp => old p hp.1) trimmedForest safeAfterCut

#print axioms foldedHull_acyclic_or_remove_maximal

end FiniteTopology.SharedMinimalFold
