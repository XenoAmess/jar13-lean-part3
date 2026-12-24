module

public import FiniteTopologyModernThirteenDeepSevenSameOptionalMasks

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder

/-- Aggregate the endpoint restrictions of already certified old dominators. -/
def forcedMask (claims : List OldDominator) (lower forbidden : Bool) : Nat :=
  extensionMask (fun i => claims.any fun c =>
    (c.lower == lower) && (i == (if forbidden then c.witness else c.point).val)) 12

theorem forcedMask_bound (claims : List OldDominator) (lower forbidden : Bool) :
    forcedMask claims lower forbidden < 2^12 := extensionMask_bound _ _

theorem forcedMask_witness {claims : List OldDominator} {lower forbidden : Bool} {i : Nat}
    (hit : (forcedMask claims lower forbidden).testBit i = true) :
    ∃ c ∈ claims, c.lower = lower ∧ i = (if forbidden then c.witness else c.point).val := by
  simp only [forcedMask,testBit_extensionMask,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨c,present,selected⟩ := List.any_eq_true.mp hit.2
  obtain ⟨side,vertex⟩ := Bool.and_eq_true_iff.mp selected
  exact ⟨c,present,beq_iff_eq.mp side,beq_iff_eq.mp vertex⟩

theorem required_by_old_dominator {r : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (ord : StrictOrder 13 (appendDownUp 12 r d)) (claim : OldDominator)
    (known : claim.holds r mark = true) (actual : HasAtlasProfile (ofRows ord mark.castSucc) 7 2 7 1)
    (irreducible : NoSameColorBeat (fun p : CategoryOrder ord => p = mark.castSucc)) :
    let mask := if claim.lower then d.above else d.below
    mask.testBit claim.point = true ∧ mask.testBit claim.witness = false := by
  let mask := if claim.lower then d.above else d.below
  have gone : ¬ claim.survives d = true := by
    intro survives
    have retained := claim.check_appended known survives
    exact KnownDominator.rejects_same_seven ord mark.castSucc _ retained actual irreducible
  change ¬ (!(mask.testBit claim.point) || mask.testBit claim.witness) = true at gone
  have neither := Bool.eq_false_iff.mpr gone
  change mask.testBit claim.point = true ∧ mask.testBit claim.witness = false
  cases low : mask.testBit claim.point <;> cases high : mask.testBit claim.witness <;>
    simp_all

private theorem masks_disjoint_of_exclusion {a b : Nat}
    (excluded : ∀ i, a.testBit i = true → b.testBit i = false) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases first : a.testBit i
  · rfl
  · exact excluded i first

def permittedMask (n required forbidden : Nat) : Bool :=
  faceSubset required n && (forbidden &&& n == 0)

theorem permittedMask_true {n required forbidden : Nat}
    (contains : faceSubset required n = true)
    (excluded : ∀ i, forbidden.testBit i = true → n.testBit i = false) :
    permittedMask n required forbidden = true :=
  Bool.and_eq_true_iff.mpr ⟨contains,beq_iff_eq.mpr (masks_disjoint_of_exclusion excluded)⟩

def packedAnchoredInserts (r : Rows) (mark : Fin 12) (claims : List OldDominator) :
    List DownUpDescriptor :=
  let lowNeed := forcedMask claims false false
  let lowBan := forcedMask claims false true
  let highNeed := forcedMask claims true false
  let highBan := forcedMask claims true true
  let lower := extensionPrincipalLower 12 r mark
  let upper := extensionPrincipalUpper 12 r mark
  if lowNeed &&& highNeed != 0 then [] else
    (if permittedMask lower lowNeed lowBan then
      (((restrictedSubmasks 12 (extensionAbove 12 r mark) highNeed highBan).filter
        (upperMaskCheck 12 r)).map (fun hi => ⟨lower,hi⟩)) else []) ++
    (if permittedMask upper highNeed highBan then
      (((restrictedSubmasks 12 (extensionBelow 12 r mark) lowNeed lowBan).filter
        (lowerMaskCheck 12 r)).map (fun lo => ⟨lo,upper⟩)) else [])

theorem packedAnchoredInserts_complete {r : Rows} {mark : Fin 12}
    (claims : List OldDominator) (verified : claims.all (fun c => c.holds r mark) = true)
    {d : DownUpDescriptor} (present : d ∈ beatInsertionDescriptorsAt 12 r mark)
    (ord : StrictOrder 13 (appendDownUp 12 r d))
    (actual : HasAtlasProfile (ofRows ord mark.castSucc) 7 2 7 1)
    (irreducible : NoSameColorBeat (fun p : CategoryOrder ord => p = mark.castSucc)) :
    d ∈ packedAnchoredInserts r mark claims := by
  have forced (side : Bool) (i : Nat) (hit : (forcedMask claims side false).testBit i = true) :
      (if side then d.above else d.below).testBit i = true := by
    obtain ⟨c,listed,matching,equal⟩ := forcedMask_witness hit
    have old := List.all_eq_true.mp verified c listed
    simpa only [Bool.false_eq_true,ite_false,matching,equal] using (required_by_old_dominator ord c old actual irreducible).1
  have omitted (side : Bool) (i : Nat) (hit : (forcedMask claims side true).testBit i = true) :
      (if side then d.above else d.below).testBit i = false := by
    obtain ⟨c,listed,matching,equal⟩ := forcedMask_witness hit
    have old := List.all_eq_true.mp verified c listed
    simpa only [ite_true,matching,equal] using (required_by_old_dominator ord c old actual irreducible).2
  have bothSides : forcedMask claims false false &&& forcedMask claims true false = 0 := by
    apply masks_disjoint_of_exclusion
    intro i low
    apply Bool.eq_false_iff.mpr
    intro high
    have index : i < 12 := by
      by_contra! tooLarge
      have noBit := Nat.testBit_lt_two_pow
        ((forcedMask_bound claims false false).trans_le (Nat.pow_le_pow_right (by decide) tooLarge))
      exact Bool.false_ne_true (noBit.symm.trans low)
    let p : Fin 12 := ⟨i,index⟩
    have left : strict (appendDownUp 12 r d) p.castSucc (Fin.last 12) = true := by
      rw [appendDownUp_old_last]
      exact forced false i low
    have right : strict (appendDownUp 12 r d) (Fin.last 12) p.castSucc = true := by
      rw [appendDownUp_last_old]
      exact forced true i high
    exact Bool.false_ne_true ((ord.irrefl p.castSucc).symm.trans (ord.trans _ _ _ left right))
  have belowNeed : faceSubset (forcedMask claims false false) d.below = true :=
    faceSubset_iff.mpr (forced false)
  have aboveNeed : faceSubset (forcedMask claims true false) d.above = true :=
    faceSubset_iff.mpr (forced true)
  simp only [packedAnchoredInserts,bothSides,bne_self_eq_false,Bool.false_eq_true,ite_false]
  rcases List.mem_append.mp present with left | right
  · obtain ⟨hi,admitted,rfl⟩ := List.mem_map.mp left
    obtain ⟨bounded,contained⟩ := mem_extensionSubmasks_iff.mp (List.mem_filter.mp admitted).1
    rw [show permittedMask (extensionPrincipalLower 12 r mark) (forcedMask claims false false)
      (forcedMask claims false true) = true from permittedMask_true belowNeed (omitted false)]
    apply List.mem_append_left
    simp only [ite_true]
    refine List.mem_map.mpr ⟨hi,List.mem_filter.mpr ⟨?_,(List.mem_filter.mp admitted).2⟩,rfl⟩
    exact mem_restrictedSubmasks bounded (forcedMask_bound claims true false) contained aboveNeed (omitted true)
  · obtain ⟨lo,admitted,rfl⟩ := List.mem_map.mp right
    obtain ⟨bounded,contained⟩ := mem_extensionSubmasks_iff.mp (List.mem_filter.mp admitted).1
    rw [show permittedMask (extensionPrincipalUpper 12 r mark) (forcedMask claims true false)
      (forcedMask claims true true) = true from permittedMask_true aboveNeed (omitted true)]
    apply List.mem_append_right
    simp only [ite_true]
    refine List.mem_map.mpr ⟨lo,List.mem_filter.mpr ⟨?_,(List.mem_filter.mp admitted).2⟩,rfl⟩
    exact mem_restrictedSubmasks bounded (forcedMask_bound claims false false) contained belowNeed (omitted false)

#print axioms required_by_old_dominator
#print axioms packedAnchoredInserts_complete

end FiniteTopology.DeepEightScreen

