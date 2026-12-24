module

public import FiniteTopologyAttachmentAtPrescribedBase
import all FiniteTopologyLSMaximalAttachmentThreePairStreaming
import all FiniteTopologyLSWideRoofChunkCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee ObstructionStructure
open private bitwiseCover_of_attachment from FiniteTopologyLSMaximalAttachmentThreePairStreaming

universe u

/-- An old least strict successor must lose a new point above its predecessor.
This implication needs neither connectivity nor restrictions on the number of new points. -/
theorem separates_old_pair {k : Nat} {base : Rows} {lower : Fin k → Nat}
    (order : StrictOrder (8 + k) (maximalAttachmentRows 8 k base lower))
    (clean : NoBeat (CategoryOrder order))
    {i j : Fin 8} (up : up8 base i j = true) :
    ∃ t : Fin k, (lower t).testBit i = true ∧ (lower t).testBit j = false := by
  let e : Fin 8 ⊕ Fin k → CategoryOrder order := fun a => finSumFinEquiv a
  have cmp (a b : Fin 8 ⊕ Fin k) : maximalAttachmentRelation base lower a b = true ↔ e a < e b := by
    change _ ↔ strict (maximalAttachmentRows 8 k base lower) (finSumFinEquiv a) (finSumFinEquiv b) = true
    rw [strict_maximalAttachmentRows]
  have onto : Function.Surjective e := fun x => finSumFinEquiv.surjective x
  obtain ⟨ij,least⟩ := Bool.and_eq_true_iff.mp up
  by_contra missing
  apply (clean (e (.inl i))).1
  refine ⟨e (.inl j), (cmp _ _).mp ij, ?_⟩
  intro z iz
  obtain ⟨a,rfl⟩ := onto z
  cases a with
  | inl w =>
    have iw : strict base i w = true := (cmp _ _).mpr iz
    have ok := List.all_eq_true.mp least w (List.mem_finRange _)
    have pass : below8 base j w = true := by simpa only [iw,Bool.not_true,Bool.false_or] using ok
    rcases Bool.or_eq_true_iff.mp pass with same | lt
    · rw [of_decide_eq_true same]
    · exact ((cmp (.inl j) (.inl w)).mp lt).le
  | inr t =>
    have it : (lower t).testBit i = true := (cmp _ _).mpr iz
    have jt : (lower t).testBit j = true := by
      cases h : (lower t).testBit j with
      | true => rfl
      | false => exact (missing ⟨t,it,h⟩).elim
    exact ((cmp (.inl j) (.inr t)).mp jt).le

def scanLowerTriples (n : Nat) (base : Rows) (accept : (Fin 3 → Nat) → Bool) : Bool :=
  let masks := maximalAttachmentMasks n base
  masks.all fun a =>
    masks.all fun b =>
      !(decide (a ≤ b) && bitwiseCover n a b) ||
        masks.all fun c =>
          !(decide (b ≤ c) && bitwiseCover n a c && bitwiseCover n b c) ||
            accept (![a,b,c])

theorem scanLowerTriples_of_attachment {n : Nat} {base : Rows}
    (baseOrder : StrictOrder n base) {lower : Fin 3 → Nat}
    (valid : BeatFreeMaximalAttachment n 3 base lower) (accept : (Fin 3 → Nat) → Bool)
    (screened : scanLowerTriples n base accept = true) :
    accept lower = true := by
  have visible (i : Fin 3) : lower i ∈ maximalAttachmentMasks n base := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (valid.bounded i),?_⟩
    simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.mem_finRange,true_implies]
    exact ⟨⟨valid.nonempty i,valid.ideal i⟩,valid.nonprincipal i⟩
  unfold scanLowerTriples at screened
  dsimp only at screened
  have first := List.all_eq_true.mp screened (lower 0) (visible 0)
  have second := List.all_eq_true.mp first (lower 1) (visible 1)
  have ab := bitwiseCover_of_attachment valid baseOrder (by decide : (0 : Fin 3) ≠ 1)
  have ac := bitwiseCover_of_attachment valid baseOrder (by decide : (0 : Fin 3) ≠ 2)
  have bc := bitwiseCover_of_attachment valid baseOrder (by decide : (1 : Fin 3) ≠ 2)
  have sortedAB : lower 0 ≤ lower 1 := valid.sorted (by decide)
  have sortedBC : lower 1 ≤ lower 2 := valid.sorted (by decide)
  have third : (maximalAttachmentMasks n base).all (fun c =>
      !(decide (lower 1 ≤ c) && bitwiseCover n (lower 0) c && bitwiseCover n (lower 1) c) ||
        accept (![lower 0, lower 1, c])) = true := by
    simpa only [ab,decide_eq_true sortedAB,Bool.and_true,Bool.not_true,Bool.false_or] using second
  have accepted := List.all_eq_true.mp third (lower 2) (visible 2)
  have recovered : (![lower 0,lower 1,lower 2] : Fin 3 → Nat) = lower := by
    funext i
    fin_cases i <;> rfl
  simpa only [ac,bc,decide_eq_true sortedBC,Bool.and_true,Bool.not_true,Bool.false_or,recovered] using accepted

def separates (lower : Fin 3 → Nat) (p : Fin 8 × Fin 8) : Bool :=
  (List.finRange 3).any fun t => (lower t).testBit p.1 && !(lower t).testBit p.2

/-- The list of pairs is untrusted and may be incomplete. An omitted test weakens pruning. -/
def checkSeparatedRows (base : Rows) (pairs : List (Fin 8 × Fin 8)) (targets : List Rows) : Bool :=
  let table := Std.HashSet.ofList targets
  (pairs.all fun p => up8 base p.1 p.2) &&
    scanLowerTriples 8 base (fun lower =>
      !(pairs.all (separates lower)) || table.contains (maximalAttachmentRows 8 3 base lower))

theorem mem_checked_rows {base : Rows} {pairs : List (Fin 8 × Fin 8)} {targets : List Rows}
    {lower : Fin 3 → Nat} (baseOrder : StrictOrder 8 base)
    (valid : BeatFreeMaximalAttachment 8 3 base lower)
    (order : StrictOrder (8+3) (maximalAttachmentRows 8 3 base lower))
    (clean : NoBeat (CategoryOrder order))
    (checked : checkSeparatedRows base pairs targets = true) :
    maximalAttachmentRows 8 3 base lower ∈ targets := by
  obtain ⟨tests,screen⟩ := Bool.and_eq_true_iff.mp checked
  have hit := scanLowerTriples_of_attachment baseOrder valid _ screen
  have ok : pairs.all (separates lower) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have up : up8 base p.1 p.2 = true := List.all_eq_true.mp tests p hp
    obtain ⟨t,i,j⟩ := separates_old_pair order clean up
    exact List.any_eq_true.mpr ⟨t,List.mem_finRange _,by simp only [i,j,Bool.not_false,Bool.and_true]⟩
  exact List.contains_iff_mem.mp
    (by simpa only [ok,Bool.not_true,Bool.false_or,Std.HashSet.contains_ofList] using hit)

#print axioms separates_old_pair
#print axioms scanLowerTriples_of_attachment
#print axioms mem_checked_rows
end FiniteTopology.ExposedUpBeats
