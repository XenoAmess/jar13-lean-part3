module

public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete

/-- An original address can be used only after its concrete row has the
first-cover or mixed-denial proof stored with it. -/
inductive CertifiedModelTree where
  | empty
  | node (key : Nat) (row : Rows) (checked : ModelDisposition row)
      (left right : CertifiedModelTree)

def CertifiedModelTree.lookup : CertifiedModelTree → Nat → Option {row : Rows // ModelDisposition row}
  | .empty, _ => none
  | .node key row checked left right, index =>
    if index = key then some ⟨row, checked⟩
    else if index < key then left.lookup index
    else right.lookup index

def CertifiedModelTree.check (tree : CertifiedModelTree) (entry : Nat × Rows) : Bool :=
  match tree.lookup entry.1 with
  | none => false
  | some known => known.val == entry.2

theorem CertifiedModelTree.sound {tree : CertifiedModelTree} {entry : Nat × Rows}
    (checked : tree.check entry = true) : ModelDisposition entry.2 := by
  cases selected : tree.lookup entry.1 with
  | none => simp only [CertifiedModelTree.check, selected, Bool.false_eq_true] at checked
  | some known =>
    have equal : known.val = entry.2 :=
      beq_iff_eq.mp (by simpa only [CertifiedModelTree.check, selected] using checked)
    exact equal ▸ known.property

theorem CertifiedModelTree.covers_models {tree : CertifiedModelTree} {entries : List (Nat × Rows)}
    (checked : entries.all tree.check = true) : DispositionBank entries := by
  intro index row listed
  exact CertifiedModelTree.sound (List.all_eq_true.mp checked (index, row) listed)

#print axioms CertifiedModelTree.sound
#print axioms CertifiedModelTree.covers_models

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete
