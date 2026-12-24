module

public import FiniteTopologyDeepEightOldDominatorGate
public import FiniteTopologyDeepEightLastInsertion

@[expose] public section

namespace FiniteTopology.DeepEightScreen

/-- An anchored insertion whose lower mask is the principal downset of
the mark. The other side may be any permitted upper submask. -/
def principalLowerDescriptors (r : Rows) (mark : Fin 12) : List DownUpDescriptor :=
  (((extensionSubmasks (extensionAbove 12 r mark) 12).filter (upperMaskCheck 12 r)).map
    (fun upper => ⟨extensionPrincipalLower 12 r mark, upper⟩))

/-- An anchored insertion whose upper mask is the principal upset of
the mark. The other side may be any permitted lower submask. -/
def principalUpperDescriptors (r : Rows) (mark : Fin 12) : List DownUpDescriptor :=
  (((extensionSubmasks (extensionBelow 12 r mark) 12).filter (lowerMaskCheck 12 r)).map
    (fun lower => ⟨lower, extensionPrincipalUpper 12 r mark⟩))

theorem at_mark_in_a_principal_branch {r : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (listed : d ∈ beatInsertionDescriptorsAt 12 r mark) :
    d ∈ principalLowerDescriptors r mark ∨ d ∈ principalUpperDescriptors r mark :=
  List.mem_append.mp listed

def OldDominator.blocksPrincipalLower (claim : OldDominator) (r : Rows) (mark : Fin 12) : Bool :=
  claim.holds r mark &&
    (if claim.lower then !(extensionAbove 12 r mark).testBit claim.point
     else !(extensionPrincipalLower 12 r mark).testBit claim.point ||
       (extensionPrincipalLower 12 r mark).testBit claim.witness)

def OldDominator.blocksPrincipalUpper (claim : OldDominator) (r : Rows) (mark : Fin 12) : Bool :=
  claim.holds r mark &&
    (if claim.lower then !(extensionPrincipalUpper 12 r mark).testBit claim.point ||
       (extensionPrincipalUpper 12 r mark).testBit claim.witness
     else !(extensionBelow 12 r mark).testBit claim.point)

private theorem avoided_bit_in_submask {a b i : Nat}
    (included : faceSubset a b = true) (absent : (!b.testBit i) = true) :
    a.testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have inParent := faceSubset_iff.mp included i yes
  simp [inParent] at absent

/-- A blocked principal branch needs no enumeration of its opposite
submask. The same old beat witness survives in every member. -/
theorem OldDominator.exclude_principalLower (claim : OldDominator) {r : Rows} {mark : Fin 12}
    (blocked : claim.blocksPrincipalLower r mark = true)
    {d : DownUpDescriptor} (member : d ∈ principalLowerDescriptors r mark)
    (order : StrictOrder 13 (appendDownUp 12 r d)) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows order mark.castSucc) 8 2 8 1 := by
  obtain ⟨permitted, condition⟩ := Bool.and_eq_true_iff.mp blocked
  obtain ⟨upper, valid, rfl⟩ := List.mem_map.mp member
  by_cases lower : claim.lower = true
  · have smaller := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp valid).1).2
    have off : upper.testBit claim.point = false :=
      avoided_bit_in_submask smaller (by simpa only [lower, ite_true] using condition)
    exact claim.rejects permitted (by simp [OldDominator.survives, lower, off]) order
  · have up : claim.lower = false := Bool.eq_false_iff.mpr lower
    exact claim.rejects permitted
      (by simpa only [OldDominator.survives, up, Bool.false_eq_true, ite_false] using condition) order

theorem OldDominator.exclude_principalUpper (claim : OldDominator) {r : Rows} {mark : Fin 12}
    (blocked : claim.blocksPrincipalUpper r mark = true)
    {d : DownUpDescriptor} (member : d ∈ principalUpperDescriptors r mark)
    (order : StrictOrder 13 (appendDownUp 12 r d)) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows order mark.castSucc) 8 2 8 1 := by
  obtain ⟨permitted, condition⟩ := Bool.and_eq_true_iff.mp blocked
  obtain ⟨lowerMask, valid, rfl⟩ := List.mem_map.mp member
  by_cases lower : claim.lower = true
  · exact claim.rejects permitted (by simpa only [OldDominator.survives, lower, ite_true] using condition) order
  · have up : claim.lower = false := Bool.eq_false_iff.mpr lower
    have smaller := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp valid).1).2
    have off : lowerMask.testBit claim.point = false :=
      avoided_bit_in_submask smaller (by simpa only [up, Bool.false_eq_true, ite_false] using condition)
    exact claim.rejects permitted (by simp [OldDominator.survives, up, off]) order

#print axioms at_mark_in_a_principal_branch
#print axioms OldDominator.exclude_principalLower
#print axioms OldDominator.exclude_principalUpper

end FiniteTopology.DeepEightScreen
