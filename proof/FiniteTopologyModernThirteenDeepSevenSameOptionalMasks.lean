module

public import FiniteTopologyModernThirteenDeepSevenSameFinalAnchorPruning

@[expose] public section

namespace FiniteTopology.DeepEightScreen

/-- Enumerate the remaining bits after requiring one mask and forbidding a second. -/
def restrictedSubmasks (n room required forbidden : Nat) : List Nat :=
  if faceSubset required room && (required &&& forbidden == 0) then
    let optional := room &&& ((2^n-1) ^^^ (required ||| forbidden))
    (extensionSubmasks optional n).map (fun x => required ||| x)
  else []

theorem mem_restrictedSubmasks {n room required forbidden mask : Nat}
    (bounded : mask < 2^n) (boundedRequired : required < 2^n)
    (within : faceSubset mask room = true) (contains : faceSubset required mask = true)
    (excludes : ∀ i, forbidden.testBit i = true → mask.testBit i = false) :
    mask ∈ restrictedSubmasks n room required forbidden := by
  have available : faceSubset required room = true := faceSubset_iff.mpr fun i need =>
    faceSubset_iff.mp within i (faceSubset_iff.mp contains i need)
  have disjoint : required &&& forbidden = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.zero_testBit]
    cases need : required.testBit i
    · rfl
    · apply Bool.eq_false_iff.mpr
      intro both
      exact Bool.false_ne_true ((excludes i (Bool.and_eq_true_iff.mp both).2).symm.trans
        (faceSubset_iff.mp contains i need))
  let rest := mask ^^^ required
  have boundRest : rest < 2^n := Nat.xor_lt_two_pow bounded boundedRequired
  have optional : faceSubset rest (room &&& ((2^n-1) ^^^ (required ||| forbidden))) = true := by
    apply subset_mask_of_bits boundRest
    intro i restOn
    unfold rest at restOn
    rw [Nat.testBit_xor] at restOn
    have noReq : required.testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro needed
      have chosen := faceSubset_iff.mp contains i needed
      simp [needed,chosen] at restOn
    have chosen : mask.testBit i = true := by simpa [noReq] using restOn
    have noForbid : forbidden.testBit i = false := Bool.eq_false_iff.mpr fun blocked =>
      Bool.false_ne_true ((excludes i blocked).symm.trans chosen)
    have fitting := faceSubset_iff.mp within i chosen
    simp [Nat.testBit_two_pow_sub_one, i.isLt, fitting,noReq,noForbid]
  have whole : required ||| rest = mask := by
    unfold rest
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_xor]
    cases needed : required.testBit i
    · simp
    · have chosen := faceSubset_iff.mp contains i needed
      simp [chosen]
  simp only [restrictedSubmasks,available,disjoint,beq_self_eq_true,Bool.true_and,ite_true]
  exact List.mem_map.mpr ⟨rest,mem_extensionSubmasks_iff.mpr ⟨boundRest,optional⟩,whole⟩

#print axioms mem_restrictedSubmasks

end FiniteTopology.DeepEightScreen

