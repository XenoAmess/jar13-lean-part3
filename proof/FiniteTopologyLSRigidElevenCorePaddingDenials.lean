module

public import FiniteTopologyLSThirteenMarkedCutSourceModel
public import FiniteTopologyLSBeatRowStages

@[expose] public section

namespace FiniteTopology.RigidElevenPaddingDenials

open Topology ObstructionStructure ThirteenExceptionalTenCoreMarkCheck
universe u

structure PaddingBank where
  seeds : Array Rows
  padded : Array Rows
  marks : List (Nat × Rows)
  stages : CheckedBeatRowStages 11 seeds 1 padded
  seedsChecked : seeds.all (markedCutCheck 11 marks) = true
  paddedChecked : padded.all (markedCutCheck 12 marks) = true

def seedRows (banks : List PaddingBank) : List Rows :=
  banks.flatMap fun bank => bank.seeds.toList

def markedRows (banks : List PaddingBank) : List (Nat × Rows) :=
  banks.flatMap PaddingBank.marks

/-- Find the actual marked source in the checked eleven-point padding roster. -/
theorem source_model (banks : List PaddingBank)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (listed : row ∈ seedRows banks) (order : StrictOrder 11 row)
    (names : CategoryOrder order ≃o t) :
    ∃ m raw, (m+1,raw) ∈ markedRows banks ∧ ∃ source : StrictOrder (m+1) raw,
      ∃ names : CategoryOrder source ≃o P, names (Fin.last m) = x := by
  obtain ⟨bank,inBanks,seed⟩ := List.mem_flatMap.mp listed
  let Q := {z : P // z ≠ x}
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨equiv⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 1
    exact missing (first.of_homotopyEquiv equiv.symm)
  letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin 11))
  have sizeT : Fintype.card t = 11 :=
    (Fintype.card_congr names.toEquiv).symm.trans (Fintype.card_fin 11)
  have qMin : t.card ≤ Fintype.card Q := Finset.card_le_univ t
  rw [← Fintype.card_coe t,sizeT] at qMin
  have qMax : Fintype.card Q ≤ 12 := by
    change Fintype.card {z : P // z ≠ x} ≤ 12
    simp only [Nat.card_eq_fintype_card] at small
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let full : (Finset.univ : Finset Q) ≃o Q :=
    ⟨⟨Subtype.val,fun q => ⟨q,Finset.mem_univ q⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have finish {steps : Nat} {pool : Array Rows}
      (size : Fintype.card Q = 11 + steps)
      (certified : CheckedBeatRowStages 11 bank.seeds steps pool)
      (observed : pool.all (markedCutCheck (11+steps) bank.marks) = true) :
      ∃ m raw, (m+1,raw) ∈ markedRows banks ∧ ∃ source : StrictOrder (m+1) raw,
        ∃ names : CategoryOrder source ≃o P, names (Fin.last m) = x := by
    have actual : (Finset.univ : Finset Q).card = 11 + steps := by
      simpa only [Finset.card_univ] using size
    obtain ⟨candidate,present,rowOrder,⟨labels⟩⟩ :=
      path.exists_representative_of_checkedBeatStages certified actual
        (Array.mem_def.mpr seed) order names
    obtain ⟨raw,listed,source,names,fixed⟩ := markedCutCheck_source_model
      weak nonBeat rigid first missing rowOrder (labels.trans full)
      (Array.all_eq_true'.mp observed candidate present)
    exact ⟨11+steps,raw,List.mem_flatMap.mpr ⟨bank,inBanks,listed⟩,source,names,fixed⟩
  have sizes : Fintype.card Q = 11 ∨ Fintype.card Q = 12 := by omega
  rcases sizes with eleven | twelve
  · exact finish (steps := 0) eleven .done bank.seedsChecked
  · exact finish (steps := 1) twelve bank.stages bank.paddedChecked

/-- Exact one-beat padding tables and source denials suffice to rule out
a rigid first loss over any of their listed eleven-point roots. -/
theorem excludes (banks : List PaddingBank) (denials : List DenialModel)
    (sourceKeys : (markedRows banks).all (DenialModel.keys denials).contains = true)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (listed : row ∈ seedRows banks) (order : StrictOrder 11 row)
    (names : CategoryOrder order ≃o t) : False := by
  obtain ⟨m,raw,member,source,label,_⟩ :=
    source_model banks small weak rigid first missing path listed order names
  have hit := List.all_eq_true.mp sourceKeys (m+1,raw) member
  exact DenialModel.forbids denials
    (List.contains_iff_mem.mp hit) source
    (first.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr label 1)))

#print axioms source_model
#print axioms excludes
end FiniteTopology.RigidElevenPaddingDenials