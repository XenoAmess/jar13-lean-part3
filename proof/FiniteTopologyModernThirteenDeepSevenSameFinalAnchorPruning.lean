module

public import FiniteTopologyModernThirteenDeepSevenSameDominators
public import FiniteTopologyModernThirteenDeepSevenSameOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder

/-- The principal lower side is fixed, and the upper side varies inside the strict upper link. -/
def lowerAnchorBlocked (r : Rows) (mark : Fin 12) (claim : OldDominator) : Bool :=
  if claim.lower then !(extensionAbove 12 r mark).testBit claim.point
  else claim.survives ⟨extensionPrincipalLower 12 r mark,0⟩

/-- The principal upper side is fixed, and the lower side varies inside the strict lower link. -/
def upperAnchorBlocked (r : Rows) (mark : Fin 12) (claim : OldDominator) : Bool :=
  if claim.lower then claim.survives ⟨0, extensionPrincipalUpper 12 r mark⟩
  else !(extensionBelow 12 r mark).testBit claim.point

theorem lowerAnchorBlocked_survives {r : Rows} {mark : Fin 12} {claim : OldDominator}
    {d : DownUpDescriptor} (fixed : d.below = extensionPrincipalLower 12 r mark)
    (within : faceSubset d.above (extensionAbove 12 r mark) = true)
    (blocked : lowerAnchorBlocked r mark claim = true) : claim.survives d = true := by
  unfold lowerAnchorBlocked at blocked
  by_cases side : claim.lower = true
  · simp only [side,ite_true,Bool.not_eq_true'] at blocked
    have absent : d.above.testBit claim.point = false := by
      apply Bool.eq_false_iff.mpr
      intro test
      exact Bool.false_ne_true (blocked.symm.trans (faceSubset_iff.mp within _ test))
    simp [OldDominator.survives,side,absent]
  · have side' : claim.lower = false := Bool.eq_false_iff.mpr side
    simpa only [OldDominator.survives, side', Bool.false_eq_true, ite_false, fixed] using blocked

theorem upperAnchorBlocked_survives {r : Rows} {mark : Fin 12} {claim : OldDominator}
    {d : DownUpDescriptor} (fixed : d.above = extensionPrincipalUpper 12 r mark)
    (within : faceSubset d.below (extensionBelow 12 r mark) = true)
    (blocked : upperAnchorBlocked r mark claim = true) : claim.survives d = true := by
  unfold upperAnchorBlocked at blocked
  by_cases side : claim.lower = true
  · simpa only [OldDominator.survives,side,ite_true,fixed] using blocked
  · have side' : claim.lower = false := Bool.eq_false_iff.mpr side
    simp only [side',Bool.false_eq_true,ite_false,Bool.not_eq_true'] at blocked
    have absent : d.below.testBit claim.point = false := by
      apply Bool.eq_false_iff.mpr
      intro test
      exact Bool.false_ne_true (blocked.symm.trans (faceSubset_iff.mp within _ test))
    simp [OldDominator.survives,side',absent]

structure AnchorBlockers (r : Rows) (mark : Fin 12) where
  lower : Option OldDominator
  upper : Option OldDominator
  lowerCorrect : ∀ claim, lower = some claim →
    claim.holds r mark = true ∧ lowerAnchorBlocked r mark claim = true
  upperCorrect : ∀ claim, upper = some claim →
    claim.holds r mark = true ∧ upperAnchorBlocked r mark claim = true

def AnchorBlockers.expand {r : Rows} {mark : Fin 12} (p : AnchorBlockers r mark) :
    List DownUpDescriptor :=
  (if p.lower.isSome then [] else
    (((extensionSubmasks (extensionAbove 12 r mark) 12).filter (upperMaskCheck 12 r)).map
      (fun hi => ⟨extensionPrincipalLower 12 r mark, hi⟩))) ++
  (if p.upper.isSome then [] else
    (((extensionSubmasks (extensionBelow 12 r mark) 12).filter (lowerMaskCheck 12 r)).map
      (fun lo => ⟨lo, extensionPrincipalUpper 12 r mark⟩)))

theorem AnchorBlockers.completeness {r : Rows} {mark : Fin 12}
    (p : AnchorBlockers r mark) {d : DownUpDescriptor}
    (present : d ∈ beatInsertionDescriptorsAt 12 r mark)
    (ord : StrictOrder 13 (appendDownUp 12 r d))
    (actual : HasAtlasProfile (ofRows ord mark.castSucc) 7 2 7 1)
    (irreducible : NoSameColorBeat (fun x : CategoryOrder ord => x = mark.castSucc)) :
    d ∈ p.expand := by
  rcases List.mem_append.mp present with low | high
  · apply List.mem_append_left
    cases chosen : p.lower with
    | none => simpa only [chosen,Option.isSome_none,Bool.false_eq_true,ite_false] using low
    | some witness =>
      obtain ⟨valid,blocked⟩ := p.lowerCorrect witness chosen
      obtain ⟨hi,used,rfl⟩ := List.mem_map.mp low
      have contained := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp used).1).2
      have spared := lowerAnchorBlocked_survives (d := ⟨extensionPrincipalLower 12 r mark, hi⟩) rfl contained blocked
      have checked := witness.check_appended valid spared
      exact ((KnownDominator.rejects_same_seven ord mark.castSucc _ checked actual) irreducible).elim
  · apply List.mem_append_right
    cases chosen : p.upper with
    | none => simpa only [chosen,Option.isSome_none,Bool.false_eq_true,ite_false] using high
    | some witness =>
      obtain ⟨valid,blocked⟩ := p.upperCorrect witness chosen
      obtain ⟨lo,used,rfl⟩ := List.mem_map.mp high
      have contained := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp used).1).2
      have spared := upperAnchorBlocked_survives (d := ⟨lo, extensionPrincipalUpper 12 r mark⟩) rfl contained blocked
      have checked := witness.check_appended valid spared
      exact ((KnownDominator.rejects_same_seven ord mark.castSucc _ checked actual) irreducible).elim

#print axioms lowerAnchorBlocked_survives
#print axioms upperAnchorBlocked_survives
#print axioms AnchorBlockers.completeness

end FiniteTopology.DeepEightScreen

