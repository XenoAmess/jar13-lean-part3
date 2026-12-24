module

public import FiniteTopologyModernSevenOneMiddleCoordinates
public import FiniteTopologyDeepEightLastInsertion

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open DeepSevenMaximalAttachments

/-- Rows for the eleven-point parent with the middle at label three. -/
def oneMiddleParent (masks : List Nat) : Rows :=
  maximalAttachmentRows 4 7 (singleMiddleBase false) (fun i => masks[i.val]?.getD 0)

def oneMiddleSource (masks : List Nat) (d : DownUpDescriptor) : Rows :=
  appendDownUp 11 (oneMiddleParent masks) d

def middleCenters : Fin 12 × Fin 12 := (Fin.last 11,3)

def starCommon (adj : Fin 12 → Fin 12 → Bool) : List (Fin 12) :=
  (List.finRange 12).filter fun x => adj x middleCenters.1 && adj x middleCenters.2

/-- Test the two-star strict link, either in the encoded order or in its dual. -/
def starCheck (adj : Fin 12 → Fin 12 → Bool) (mark : Fin 12) : Bool :=
  adj middleCenters.1 mark && adj middleCenters.2 mark &&
    !adj middleCenters.1 middleCenters.2 && !adj middleCenters.2 middleCenters.1 &&
    decide (∀ x : Fin 12, adj x mark = true →
      x = middleCenters.1 ∨ x = middleCenters.2 ∨
        adj x middleCenters.1 = true ∨ adj x middleCenters.2 = true) &&
    ((starCommon adj).length == 1)

theorem starCheck_of_comparisons {adj : Fin 12 → Fin 12 → Bool} {mark : Fin 12}
    (atFirst : adj middleCenters.1 mark = true) (atSecond : adj middleCenters.2 mark = true)
    (awayFirst : adj middleCenters.1 middleCenters.2 ≠ true)
    (awaySecond : adj middleCenters.2 middleCenters.1 ≠ true)
    (covers : ∀ x : Fin 12, adj x mark = true →
      x = middleCenters.1 ∨ x = middleCenters.2 ∨
        adj x middleCenters.1 = true ∨ adj x middleCenters.2 = true)
    (overlap : ∃! x : Fin 12, adj x middleCenters.1 = true ∧ adj x middleCenters.2 = true) :
    starCheck adj mark = true := by
  obtain ⟨p, both, only⟩ := overlap
  have member (x : Fin 12) : x ∈ starCommon adj ↔
      adj x middleCenters.1 = true ∧ adj x middleCenters.2 = true := by
    simp [starCommon]
  have allEqual : (starCommon adj).toFinset = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨List.mem_toFinset.mpr ((member p).mpr both),fun x mem => ?_⟩
    exact only x ((member x).mp (List.mem_toFinset.mp mem))
  have nd : (starCommon adj).Nodup := (List.nodup_finRange 12).filter _
  have len : (starCommon adj).length = 1 := by
    rw [← List.toFinset_card_of_nodup nd,allEqual,Finset.card_singleton]
  have noFirst : adj middleCenters.1 middleCenters.2 = false := Bool.eq_false_iff.mpr awayFirst
  have noSecond : adj middleCenters.2 middleCenters.1 = false := Bool.eq_false_iff.mpr awaySecond
  simpa [starCheck,atFirst,atSecond,noFirst,noSecond,len] using covers

def parentCleanCheck (r : Rows) : Bool :=
  !(List.finRange 11).any (fun i => (List.finRange 11).any (fun w =>
    (strict r i w && decide (∀ q : Fin 11, strict r i q = true → leEncoded r w q = true)) ||
    (strict r w i && decide (∀ q : Fin 11, strict r q i = true → leEncoded r q w = true))))

theorem parentCleanCheck_of_noBeat {r : Rows} (ord : StrictOrder 11 r)
    (clean : NoBeat (CategoryOrder ord)) : parentCleanCheck r = true := by
  rw [parentCleanCheck, Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [List.any_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, true_and] at h
  obtain ⟨i,w,up|down⟩ := h
  · exact (clean i).1 ⟨w,up.1,fun q hit => (leEncoded_iff ord _ _).mp (up.2 q hit)⟩
  · exact (clean i).2 ⟨w,down.1,fun q hit => (leEncoded_iff ord _ _).mp (down.2 q hit)⟩

def oneMiddleParentAdmissible (masks : List Nat) : Bool :=
  decide (∃ s t : Fin 7, s ≠ t ∧ masks[s.val]?.getD 0 = 15 ∧ masks[t.val]?.getD 0 = 15) &&
    parentCleanCheck (oneMiddleParent masks)

structure MiddleInsertion where
  mark : Fin 11
  d : DownUpDescriptor

def MiddleInsertion.key (input : MiddleInsertion) : Fin 11 × Nat × Nat :=
  (input.mark,input.d.below,input.d.above)

theorem MiddleInsertion.key_injective : Function.Injective MiddleInsertion.key := by
  rintro ⟨left,⟨lo,hi⟩⟩ ⟨right,⟨low,high⟩⟩ same
  simp only [MiddleInsertion.key,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rfl

def MiddleInsertion.starCheck (parent : Rows) (input : MiddleInsertion) : Bool :=
  let r := appendDownUp 11 parent input.d
  let adj := fun i j : Fin 12 => strict r i j
  TwelveDeepSevenSame.starCheck adj input.mark.castSucc ||
    TwelveDeepSevenSame.starCheck (fun i j => adj j i) input.mark.castSucc

def oneMiddleInputs (parent : Rows) : List MiddleInsertion :=
  (List.finRange 11).flatMap fun m =>
    ((beatInsertionDescriptorsAt 11 parent m).map fun d => ⟨m,d⟩).filter
      (MiddleInsertion.starCheck parent)

theorem MiddleInsertion.mem_oneMiddleInputs {parent : Rows} (input : MiddleInsertion)
    (inserted : input.d ∈ beatInsertionDescriptorsAt 11 parent input.mark)
    (tested : input.starCheck parent = true) : input ∈ oneMiddleInputs parent :=
  List.mem_flatMap.mpr ⟨input.mark,List.mem_finRange _,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨input.d,inserted,rfl⟩,tested⟩⟩

#print axioms starCheck_of_comparisons
#print axioms parentCleanCheck_of_noBeat
#print axioms MiddleInsertion.mem_oneMiddleInputs

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
