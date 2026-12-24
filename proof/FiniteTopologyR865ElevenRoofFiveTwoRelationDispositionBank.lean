module

public import FiniteTopologyR865ElevenRoofFiveTwoRelationModelDisposition
public import FiniteTopologyR865ElevenRoofFiveCertifiedModelTree

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open PairBaseFourComplete

/-- A checked model has an original first cover, a mixed-colouring
obstruction, or one of the two original marked obstructions. -/
def OriginalTwoRelationDispositionBank (entries : List (Nat × Rows)) : Prop :=
  ∀ {index row}, (index, row) ∈ entries → OriginalTwoRelationModelDisposition row

theorem OriginalTwoRelationDispositionBank.of_basic {entries : List (Nat × Rows)}
    (bank : DispositionBank entries) : OriginalTwoRelationDispositionBank entries := by
  intro index row listed
  rcases bank listed with ⟨cover⟩ | ⟨denial⟩
  · exact .firstCovered cover
  · exact .mixedDenied denial

theorem OriginalTwoRelationDispositionBank.append {left right : List (Nat × Rows)}
    (leftBank : OriginalTwoRelationDispositionBank left)
    (rightBank : OriginalTwoRelationDispositionBank right) :
    OriginalTwoRelationDispositionBank (left ++ right) := by
  intro index row listed
  rcases List.mem_append.mp listed with earlier | later
  · exact leftBank earlier
  · exact rightBank later

/-- The test uses the archived two marked residual rows exactly. Other
entries must match a row with a checked ordinary disposition. -/
def originalTwoRelationEntryCheck (tree : CertifiedModelTree) (entry : Nat × Rows) : Bool :=
  ThirteenActualElevenFiveRoofResidualsClosed.rows.contains entry.2 || tree.check entry

theorem OriginalTwoRelationDispositionBank.covers_models
    {tree : CertifiedModelTree} {entries : List (Nat × Rows)}
    (checked : entries.all (originalTwoRelationEntryCheck tree) = true) :
    OriginalTwoRelationDispositionBank entries := by
  intro index row listed
  have passes := List.all_eq_true.mp checked (index, row) listed
  rcases Bool.or_eq_true_iff.mp passes with marked | basic
  · exact .markedResidual (List.contains_iff_mem.mp marked)
  · rcases CertifiedModelTree.sound basic with ⟨cover⟩ | ⟨denial⟩
    · exact .firstCovered cover
    · exact .mixedDenied denial

#print axioms OriginalTwoRelationDispositionBank.of_basic
#print axioms OriginalTwoRelationDispositionBank.append
#print axioms OriginalTwoRelationDispositionBank.covers_models

end FiniteTopology.R865OriginalElevenRoofCovers
