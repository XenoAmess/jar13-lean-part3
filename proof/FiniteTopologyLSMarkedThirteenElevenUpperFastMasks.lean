module

public import FiniteTopologyLSMarkedThirteenElevenUpperMarkedRoutes
public import FiniteTopologyLSMarkedPackedGreedyBeat

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster ThirteenDualOneOutsider

def packedGreedyWeakCheck (n : Nat) (r : Rows) (live : List Nat) (x : Nat) : Bool :=
  let above := live.filter (strict r x)
  let below := live.filter (fun y => strict r y x)
  packedGreedyBeatContraction n r above.length above ||
    packedGreedyBeatContraction n r below.length below

theorem packedGreedyWeakCheck_eq {n : Nat} {r : Rows} {live : List Nat} {x : Nat}
    (bounded : ∀ i ∈ live, i < n) :
    packedGreedyWeakCheck n r live x = greedyWeakCheck r live x := by
  unfold packedGreedyWeakCheck greedyWeakCheck
  dsimp only
  have fits (test : Nat → Bool) : ∀ i ∈ live.filter test, i < n :=
    fun i member => bounded i (List.mem_filter.mp member).1
  rw [packedGreedyBeatContraction_eq (fits _),packedGreedyBeatContraction_eq (fits _)]

theorem packedGreedyWeakCheck_eq_weakWithin {n : Nat} {r : Rows}
    (order : StrictOrder n r) {live : List Nat} {x : Nat}
    (unique : live.Nodup) (bounded : ∀ i ∈ live, i < n) :
    packedGreedyWeakCheck n r live x = weakWithin r live x := by
  rw [packedGreedyWeakCheck_eq bounded]
  exact Bool.eq_iff_iff.mpr (greedyWeakCheck_iff order unique bounded x)

def elevenUpperAttachmentMasksFast (r : Rows) : List Nat :=
  let beats := elevenUpperBeatEdges r
  let required := elevenUpperRequiredMask r beats
  let forbidden := elevenUpperForbiddenMask r beats
  if required &&& forbidden != 0 then []
  else
    let available := (2^11-1) ^^^ (required ||| forbidden)
    ((extensionSubmasks available 11).map (fun add => required ||| add)).filter (fun up =>
      lowerMaskCheck 11 r up &&
        !packedGreedyWeakCheck 13 (rows 0 11 [] r 0 up) (List.range 13) (place 0 11 (.inr 0)).val)

theorem mem_elevenUpperAttachmentMasksFast_iff {r : Rows} {up : Nat}
    (encoded : StrictOrder 13 (rows 0 11 [] r 0 up)) :
    up ∈ elevenUpperAttachmentMasksFast r ↔ up ∈ elevenUpperAttachmentMasks r := by
  have equal := packedGreedyWeakCheck_eq_weakWithin (x := (place 0 11 (.inr 0)).val)
    encoded List.nodup_range (fun _ found => List.mem_range.mp found)
  unfold elevenUpperAttachmentMasksFast elevenUpperAttachmentMasks
  dsimp only
  split <;> simp only [List.mem_filter,equal]

/-- The actual hypotheses justify using greedy contraction to enumerate the
finite attachment masks. -/
theorem actual_eleven_upper_among_fast_masks {roster : List Rows}
    (coverage : CoversElevenUpperLinks 11 roster)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r ∈ roster, ∃ up ∈ elevenUpperAttachmentMasksFast r,
      ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
        MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  obtain ⟨r,seen,up,legal,encoded,related⟩ :=
    actual_eleven_upper_among_packed_masks coverage M size actual irred empty one
  exact ⟨r,seen,up,(mem_elevenUpperAttachmentMasksFast_iff encoded).mpr legal,encoded,related⟩

#print axioms packedGreedyWeakCheck_eq_weakWithin
#print axioms actual_eleven_upper_among_fast_masks

end FiniteTopology.MarkedOrder.ThirteenOneSide
