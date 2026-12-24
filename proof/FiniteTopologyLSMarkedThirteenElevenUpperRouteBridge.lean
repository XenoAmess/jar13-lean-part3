module

public import FiniteTopologyLSMarkedThirteenElevenOutsiderNoncontractible
public import FiniteTopologyLSMarkedThirteenElevenUpperLinkPrunedStep
import all FiniteTopologyLSMarkedThirteenModernContractibleLinks
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath ThirteenDualOneOutsider
open private card_splitMark from FiniteTopologyLSMarkedThirteenModernContractibleLinks

theorem actual_dual_eleven_upper_link_conditions
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    Nat.card {x : M.Point // M.mark < x} = 11 ∧
      ElevenUpperLinkConditions {x : M.Point // M.mark < x}ᵒᵈ := by
  let U := {x : M.Point // M.mark < x}
  have total := card_splitMark (x := M.mark)
  have eleven : Nat.card U = 11 := by
    change Nat.card {x : M.Point // M.mark < x} = 11
    omega
  obtain ⟨_,_,nonBeat,_,_⟩ := actual_endpoints M actual
  obtain ⟨_,_,direction⟩ := single_link_size_constraints M size actual irred
  have upperContract : ContractibleSpace (WithUpperSet U) := by
    rcases direction with ⟨small,_,_,_⟩ | ⟨_,_,_,contract⟩
    · omega
    · exact contract
  refine ⟨eleven,⟨?_,?_,?_,?_⟩⟩
  · intro x
    rintro ⟨y,step,greatest⟩
    let u := OrderDual.ofDual x
    let v := OrderDual.ofDual y
    have goesUp : u.val < v.val := step
    apply (noSameColorBeat_mark_iff M.mark).mp irred u.val v.val u.property.ne.symm v.property.ne.symm
    refine Or.inl ⟨goesUp,fun z beyond => ?_⟩
    let w : Uᵒᵈ := OrderDual.toDual ⟨z,u.property.trans beyond⟩
    exact greatest w beyond
  · intro x greatest
    let u := OrderDual.ofDual x
    apply (not_or.mp nonBeat).1
    exact ⟨u.val,u.property,fun y above => greatest (OrderDual.toDual ⟨y,above⟩ : Uᵒᵈ)⟩
  · exact (WithUpperSet.toDualHomeomorph (α := Uᵒᵈ)).contractibleSpace_iff.mpr
      ((contractible_upperSet_iff_lowerSet U).mp upperContract)
  · let e : {x : Uᵒᵈ // IsMin x} ≃ {x : U // IsMax x} :=
      Equiv.subtypeEquiv (OrderDual.ofDual : Uᵒᵈ ≃ U) (fun x => by
        exact isMin_toDual_iff (a := OrderDual.ofDual x))
    exact (actual_single_outsider_upper_maxima_at_least_three M actual one).trans_eq
      (Nat.card_congr e).symm

/-- Complete coverage of the dual eleven-point link roster leaves only the
finite ideal masks, with all necessary pruning conditions supplied by the
actual thirteen-point hypotheses. -/
theorem actual_eleven_upper_link_of_covered_roster {roster : List Rows}
    (coverage : CoversElevenUpperLinks 11 roster)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r ∈ roster, ∃ R : StrictOrder 11 r, ∃ up ∈ ideals 11 r,
      (∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
        up.testBit (show Fin 11 from u).val = true ∧
        up.testBit (show Fin 11 from v).val = false) ∧
      ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
        weakWithin (rows 0 11 [] r 0 up) (List.range 13) (place 0 11 (.inr 0)).val = false ∧
        MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  let U := {x : M.Point // M.mark < x}
  obtain ⟨linkSize,conditions⟩ := actual_dual_eleven_upper_link_conditions M size actual irred empty one
  obtain ⟨r,listed,R,⟨high⟩⟩ := coverage Uᵒᵈ linkSize conditions
  obtain ⟨bottom,bottomOrder,bottomLength,⟨low⟩⟩ :=
    exists_strictOrder_rows {x : M.Point // x < M.mark} empty
  have bottomNull := List.length_eq_zero_iff.mp bottomLength
  subst bottom
  let lowIso : {x : M.Point // x < M.mark} ≃o CategoryOrder bottomOrder := low
  let highIso : CategoryOrder R ≃o Uᵒᵈ := high
  obtain ⟨atOut⟩ := oneOutsider one
  obtain ⟨down,downIdeal,up,upIdeal,encoded,labels,pin⟩ :=
    covers_actual lowIso.symm highIso atOut size
  have zero : down = 0 := by
    have small := (mem_ideals_iff down).mp downIdeal
    omega
  subst down
  let _ : Finite (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)).Point := by
    change Finite (Fin 13)
    infer_instance
  have related : MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M :=
    ⟨labels,pin⟩
  obtain ⟨back,mark⟩ := related.symm
  have rosterActual := actual.of_orderIso back mark
  exact ⟨r,listed,R,up,upIdeal,
    fun _ _ edge least => eleven_upper_ideal_blocks_required_beats R encoded
      (related.noSameColorBeat_iff.mpr irred) edge least,
    encoded,eleven_upper_outsider_check_of_actual encoded rosterActual,related⟩

#print axioms actual_dual_eleven_upper_link_conditions
#print axioms actual_eleven_upper_link_of_covered_roster


def upperBeatSuccessor (n : Nat) (r : Rows) (u v : Fin n) : Bool :=
  strict r u v && (List.finRange n).all (fun x => !strict r u x || v == x || strict r v x)

theorem upperBeatSuccessor_iff {n : Nat} {r : Rows} (order : StrictOrder n r) (u v : Fin n) :
    upperBeatSuccessor n r u v = true ↔
      (show CategoryOrder order from u) < (show CategoryOrder order from v) ∧
        ∀ x : CategoryOrder order, (show CategoryOrder order from u) < x →
          (show CategoryOrder order from v) ≤ x := by
  unfold upperBeatSuccessor
  rw [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨strictUV,least⟩
    refine ⟨strictUV,fun x edge => ?_⟩
    have seen := List.all_eq_true.mp least (show Fin n from x) (List.mem_finRange _)
    have edgeTest : strict r u (show Fin n from x) = true := edge
    rw [edgeTest,Bool.not_true,Bool.false_or] at seen
    exact (Bool.or_eq_true_iff.mp seen).elim (fun equal => Or.inl (beq_iff_eq.mp equal)) Or.inr
  · rintro ⟨strictUV,least⟩
    refine ⟨strictUV,List.all_eq_true.mpr fun x _ => ?_⟩
    cases edge : strict r u x
    · simp
    · rw [Bool.not_true,Bool.false_or]
      rcases least x edge with equal | ordered
      · simp [equal]
      · exact Bool.or_eq_true_iff.mpr (Or.inr ordered)

def elevenUpperBlocks (r : Rows) (up : Nat) : Bool :=
  (List.finRange 11).all fun u => (List.finRange 11).all fun v =>
    !upperBeatSuccessor 11 r u v || (up.testBit u && !up.testBit v)

def elevenUpperAttachmentTest (r : Rows) (up : Nat) : Bool :=
  elevenUpperBlocks r up &&
    !weakWithin (rows 0 11 [] r 0 up) (List.range 13) (place 0 11 (.inr 0)).val

theorem elevenUpperAttachmentTest_of_geometry {r : Rows} {up : Nat} (R : StrictOrder 11 r)
    (blocks : ∀ u v : CategoryOrder R, u < v → (∀ x : CategoryOrder R, u < x → v ≤ x) →
        up.testBit (show Fin 11 from u).val = true ∧ up.testBit (show Fin 11 from v).val = false)
    (outsider : weakWithin (rows 0 11 [] r 0 up) (List.range 13) (place 0 11 (.inr 0)).val = false) :
    elevenUpperAttachmentTest r up = true := by
  unfold elevenUpperAttachmentTest
  rw [outsider,Bool.not_false,Bool.and_true]
  apply List.all_eq_true.mpr
  intro u _
  apply List.all_eq_true.mpr
  intro v _
  cases successor : upperBeatSuccessor 11 r u v
  · simp
  · have ordered := (upperBeatSuccessor_iff R u v).mp successor
    obtain ⟨yes,no⟩ := blocks u v ordered.1 ordered.2
    simp [yes,no]

/-- Conditional finite routing from a roster, with the actual endpoint
quantifiers and both proved removal filters already discharged. -/
theorem actual_eleven_upper_in_checked_attachments {roster : List Rows}
    (coverage : CoversElevenUpperLinks 11 roster)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (empty : Nat.card {x : M.Point // x < M.mark} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    ∃ r ∈ roster, ∃ up ∈ (ideals 11 r).filter (elevenUpperAttachmentTest r),
      ∃ encoded : StrictOrder 13 (rows 0 11 [] r 0 up),
        MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11)) M := by
  obtain ⟨r,listed,R,up,ideal,blocks,encoded,outsider,related⟩ :=
    actual_eleven_upper_link_of_covered_roster coverage M size actual irred empty one
  exact ⟨r,listed,up,List.mem_filter.mpr ⟨ideal,elevenUpperAttachmentTest_of_geometry R blocks outsider⟩,
    encoded,related⟩

#print axioms upperBeatSuccessor_iff
#print axioms actual_eleven_upper_in_checked_attachments

end FiniteTopology.MarkedOrder.ThirteenOneSide
