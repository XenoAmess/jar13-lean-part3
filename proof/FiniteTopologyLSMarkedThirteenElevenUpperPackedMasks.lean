module

public import FiniteTopologyLSMarkedThirteenElevenUpperRouteBridge
public import FiniteTopologyBeatDescriptorEnumeration

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualOneOutsider
open ThirteenDualPath.Arithmetic (bits bits_bound bits_testBit)


/-- Only one bounded row subset test is needed after an edge has been found. -/
def upperBeatSuccessorPacked (n : Nat) (r : Rows) (u v : Fin n) : Bool :=
  strict r u v && faceSubset (extensionAbove n r u)
    (extensionAbove n r v ||| 2^v.val)

theorem upperBeatSuccessorPacked_eq {n : Nat} {r : Rows} (u v : Fin n) :
    upperBeatSuccessorPacked n r u v = upperBeatSuccessor n r u v := by
  unfold upperBeatSuccessorPacked upperBeatSuccessor
  congr 1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro covered
    apply List.all_eq_true.mpr
    intro x _
    cases edge : strict r u x
    · simp
    · have present : (extensionAbove n r u).testBit x = true := by simpa only [testBit_extensionAbove] using edge
      have after := faceSubset_iff.mp covered x present
      rw [Nat.testBit_or,testBit_extensionAbove,Nat.testBit_two_pow] at after
      have exactTest : decide (v.val = x.val) = (v == x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]
      rw [exactTest] at after
      simpa only [edge,Bool.not_true,Bool.false_or,Bool.or_comm] using after
  · intro known
    apply subset_mask_of_bits (extensionAbove_bound n r u)
    intro x present
    have edge : strict r u x = true := by simpa only [testBit_extensionAbove] using present
    have observation := List.all_eq_true.mp known x (List.mem_finRange x)
    rw [edge,Bool.not_true,Bool.false_or] at observation
    rw [Nat.testBit_or,testBit_extensionAbove,Nat.testBit_two_pow]
    rcases Bool.or_eq_true_iff.mp observation with eq | after
    · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (congrArg Fin.val (beq_iff_eq.mp eq))))
    · exact Bool.or_eq_true_iff.mpr (Or.inl after)

def elevenUpperBeatEdges (r : Rows) : List (Fin 11 × Fin 11) :=
  (List.finRange 11).flatMap fun u =>
    ((List.finRange 11).filter (upperBeatSuccessorPacked 11 r u)).map fun v => (u,v)

theorem mem_elevenUpperBeatEdges {r : Rows} {u v : Fin 11} :
    (u,v) ∈ elevenUpperBeatEdges r ↔ upperBeatSuccessor 11 r u v = true := by
  simp [elevenUpperBeatEdges,upperBeatSuccessorPacked_eq]

def elevenUpperRequiredMask (r : Rows) (edges : List (Fin 11 × Fin 11)) : Nat :=
  bits (fun p => edges.any fun e => p == e.1.val || strict r p e.1) 11

def elevenUpperForbiddenMask (r : Rows) (edges : List (Fin 11 × Fin 11)) : Nat :=
  bits (fun p => edges.any fun e => e.2.val == p || strict r e.2 p) 11

private theorem required_is_subset {r : Rows} {up : Nat} (R : StrictOrder 11 r)
    (ideal : ∀ i j : Fin 11, strict r i j = true → up.testBit j = true → up.testBit i = true)
    (blocks : ∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
        up.testBit (show Fin 11 from u).val = true ∧ up.testBit (show Fin 11 from v).val = false) :
    faceSubset (elevenUpperRequiredMask r (elevenUpperBeatEdges r)) up = true := by
  apply subset_mask_of_bits (bits_bound _ _)
  intro i required
  change (bits (fun p => (elevenUpperBeatEdges r).any fun e => p == e.1.val || strict r p e.1) 11).testBit i = true at required
  rw [bits_testBit _ i.isLt] at required
  obtain ⟨⟨u,v⟩,edge,before⟩ := List.any_eq_true.mp required
  have beat := (upperBeatSuccessor_iff R u v).mp (mem_elevenUpperBeatEdges.mp edge)
  have keep := (blocks u v beat.1 beat.2).1
  rcases Bool.or_eq_true_iff.mp before with same | strict
  · exact beq_iff_eq.mp same ▸ keep
  · exact ideal i u strict keep

private theorem forbidden_is_omitted {r : Rows} {up : Nat} (R : StrictOrder 11 r)
    (ideal : ∀ i j : Fin 11, strict r i j = true → up.testBit j = true → up.testBit i = true)
    (blocks : ∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
        up.testBit (show Fin 11 from u).val = true ∧ up.testBit (show Fin 11 from v).val = false) :
    ∀ i, (elevenUpperForbiddenMask r (elevenUpperBeatEdges r)).testBit i = true → up.testBit i = false := by
  intro i forbidden
  by_cases bound : i < 11
  · change (bits (fun p => (elevenUpperBeatEdges r).any fun e => e.2.val == p || strict r e.2 p) 11).testBit i = true at forbidden
    rw [bits_testBit _ bound] at forbidden
    obtain ⟨⟨u,v⟩,edge,after⟩ := List.any_eq_true.mp forbidden
    have beat := (upperBeatSuccessor_iff R u v).mp (mem_elevenUpperBeatEdges.mp edge)
    have blocked := (blocks u v beat.1 beat.2).2
    rcases Bool.or_eq_true_iff.mp after with same | strict
    · exact beq_iff_eq.mp same ▸ blocked
    · apply Bool.eq_false_iff.mpr
      intro present
      exact Bool.false_ne_true (blocked.symm.trans (ideal v ⟨i,bound⟩ strict present))
  · have high : 2^11 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have cap : elevenUpperForbiddenMask r (elevenUpperBeatEdges r) < 2^11 := bits_bound _ _
    exact False.elim (Bool.false_ne_true
      ((Nat.testBit_lt_two_pow (cap.trans_le high)).symm.trans forbidden))

def elevenUpperAttachmentMasks (r : Rows) : List Nat :=
  let beats := elevenUpperBeatEdges r
  let required := elevenUpperRequiredMask r beats
  let forbidden := elevenUpperForbiddenMask r beats
  if required &&& forbidden != 0 then []
  else
    let available := (2^11-1) ^^^ (required ||| forbidden)
    ((extensionSubmasks available 11).map (fun add => required ||| add)).filter (fun up =>
      lowerMaskCheck 11 r up &&
        !weakWithin (rows 0 11 [] r 0 up) (List.range 13) (place 0 11 (.inr 0)).val)

theorem mem_elevenUpperAttachmentMasks_of_geometry {r : Rows} {up : Nat} (R : StrictOrder 11 r)
    (ideal : up ∈ ideals 11 r)
    (blocks : ∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
        up.testBit (show Fin 11 from u).val = true ∧ up.testBit (show Fin 11 from v).val = false)
    (outsider : weakWithin (rows 0 11 [] r 0 up) (List.range 13) (place 0 11 (.inr 0)).val = false) :
    up ∈ elevenUpperAttachmentMasks r := by
  obtain ⟨size,closed⟩ := (mem_ideals_iff up).mp ideal
  let required := elevenUpperRequiredMask r (elevenUpperBeatEdges r)
  let forbidden := elevenUpperForbiddenMask r (elevenUpperBeatEdges r)
  have included := faceSubset_iff.mp (required_is_subset R closed blocks)
  have excluded := forbidden_is_omitted R closed blocks
  have allowed : required &&& forbidden = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit]
    cases needed : required.testBit i
    · rfl
    · apply Bool.eq_false_iff.mpr
      intro both
      have avoid := excluded i (Bool.and_eq_true_iff.mp both).2
      exact Bool.false_ne_true (avoid.symm.trans (included i needed))
  let rest := up ^^^ required
  have boundRequired : required < 2^11 := bits_bound _ _
  have boundRest : rest < 2^11 := Nat.xor_lt_two_pow size boundRequired
  have restAllowed : faceSubset rest ((2^11-1) ^^^ (required ||| forbidden)) = true := by
    apply subset_mask_of_bits boundRest
    intro i remaining
    unfold rest at remaining
    rw [Nat.testBit_xor] at remaining
    have noReq : required.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro needed
      have chosen := included i needed
      simp [needed,chosen] at remaining
    have chosen : up.testBit i = true := by simpa [noReq] using remaining
    have noForbid : forbidden.testBit i = false := Bool.eq_false_iff.mpr fun blocked =>
      Bool.false_ne_true ((excluded i blocked).symm.trans chosen)
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or]
    simp [i.isLt,noReq,noForbid]
  have whole : required ||| rest = up := by
    unfold rest
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_xor]
    cases needed : required.testBit i
    · simp
    · have chosen := included i needed
      simp [chosen]
  unfold elevenUpperAttachmentMasks
  change up ∈ (if required &&& forbidden != 0 then [] else _)
  simp only [allowed,bne_self_eq_false,Bool.false_eq_true,ite_false]
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨rest,mem_extensionSubmasks_iff.mpr ⟨boundRest,restAllowed⟩,whole⟩,?_⟩
  simp [outsider,lowerMaskCheck_iff.mpr closed]

/-- An actual eleven-upper marked type appears among the bounded optional
submasks of some link in a covered roster. -/
theorem actual_eleven_upper_among_packed_masks {roster : List Rows}
    (coverage : CoversElevenUpperLinks 11 roster)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r ∈ roster, ∃ up ∈ elevenUpperAttachmentMasks r,
      ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
        MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  obtain ⟨r,listed,R,up,ideal,blocks,encoded,outsider,related⟩ :=
    actual_eleven_upper_link_of_covered_roster coverage M size actual irred empty one
  exact ⟨r,listed,up,mem_elevenUpperAttachmentMasks_of_geometry R ideal blocks outsider,encoded,related⟩

#print axioms mem_elevenUpperAttachmentMasks_of_geometry
#print axioms actual_eleven_upper_among_packed_masks

end FiniteTopology.MarkedOrder.ThirteenOneSide
