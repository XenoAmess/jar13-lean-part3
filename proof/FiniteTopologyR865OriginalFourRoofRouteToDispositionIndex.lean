module

public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RoutedIndex

/-- A hint selects an entry. Neither sortedness nor correctness of the hint
    generator is needed. The stored index and the entire row must agree. -/
inductive Tree where
  | leaf (start : Nat) (entries : List (Nat × Rows))
  | join (cut : Nat) (left right : Tree)

def Tree.pick : Tree → Nat → Option (Nat × Rows)
  | .leaf start rows, k => rows[k - start]?
  | .join cut a b, k => if k < cut then a.pick k else b.pick k

def Tree.rows : Tree → List (Nat × Rows)
  | .leaf _ xs => xs
  | .join _ a b => a.rows ++ b.rows

def Tree.Sound (t : Tree) : Prop :=
  ∀ k i row, t.pick k = some (i, row) → ModelDisposition.{u} row

theorem Tree.sound_of_bank (t : Tree) (h : DispositionBank.{u} t.rows) : Tree.Sound.{u} t := by
  intro k i row pick
  apply h (index := i)
  clear h
  induction t with
  | leaf start entries =>
    rw [Tree.pick] at pick
    rw [Tree.rows]
    exact List.mem_of_getElem? pick
  | join cut a b left right =>
    rw [Tree.rows]
    rw [Tree.pick] at pick
    split at pick
    · exact List.mem_append_left _ (left pick)
    · exact List.mem_append_right _ (right pick)

theorem Tree.join_sound {a b : Tree} (cut : Nat)
    (l : Tree.Sound.{u} a) (r : Tree.Sound.{u} b) : Tree.Sound.{u} (Tree.join cut a b) := by
  intro k i row hit
  rw [Tree.pick] at hit
  split at hit
  · exact l k i row hit
  · exact r k i row hit

def Tree.check (t : Tree) : List Nat → List (Nat × Rows) → Bool
  | [], [] => true
  | n :: ns, x :: xs => (t.pick n == some x) && t.check ns xs
  | _, _ => false

theorem Tree.bank_of_check {t : Tree} {hints : List Nat}
    {xs : List (Nat × Rows)} (cert : t.check hints xs = true)
    (h : Tree.Sound.{u} t) : DispositionBank.{u} xs := by
  induction hints generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      intro i row e
      cases e
    | cons => simp [Tree.check] at cert
  | cons n ns ih =>
    cases xs with
    | nil => simp [Tree.check] at cert
    | cons x rest =>
      rw [Tree.check, Bool.and_eq_true] at cert
      intro i row mem
      rcases List.mem_cons.mp mem with eq | tail
      · subst x
        exact h n i row (beq_iff_eq.mp cert.1)
      · exact ih cert.2 tail

theorem Tree.bank_of_children {a b : Tree} {cut : Nat}
    (l : DispositionBank.{u} a.rows) (r : DispositionBank.{u} b.rows) :
    DispositionBank.{u} (Tree.join cut a b).rows := by
  rw [Tree.rows]
  exact DispositionBank.append l r

#print axioms Tree.sound_of_bank
#print axioms Tree.join_sound
#print axioms Tree.bank_of_check
#print axioms Tree.bank_of_children
end RoutedIndex

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
