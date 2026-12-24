module

public import FiniteTopologyTwelveSixFourNoBeatArchiveGate
public import FiniteTopologyR490ArchivedNoBeatFast
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open WeakDeletionLevelLayouts WeakDeletionMaskedBeat R490FloorChecks

def upperDegreeFast (n : Nat) (r : Rows) (i : Nat) : Nat :=
  ((List.finRange n).filter (fun j => strict r i j.val)).length

theorem upperDegreeFast_eq (n : Nat) (r : Rows) (i : Nat) :
    upperDegreeFast n r i = upperDegree n r i := by
  have enum : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext v
    simp
  change ((List.finRange n).filter (fun j => strict r i j.val)).length =
    (((Finset.univ : Finset (Fin n)).filter (fun j => strict r i j.val = true))).card
  rw [← enum, ← List.toFinset_filter]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm

def minimaDegreeSortedFast (n m : Nat) (r : Rows) : Bool :=
  (List.range m).all fun i => (List.range m).all fun j =>
    !(i ≤ j) || upperDegreeFast n r i ≤ upperDegreeFast n r j

theorem minimaDegreeSortedFast_eq (n m : Nat) (r : Rows) :
    minimaDegreeSortedFast n m r = minimaDegreeSorted n m r := by
  simp only [minimaDegreeSortedFast, minimaDegreeSorted, upperDegreeFast_eq]

/-- Same predicate as the archived check, using the original bit-mask contraction
for the two-maxima obstruction and a list implementation of the initial rank sort. -/
def archivedRowCheckFast (m k : Nat) (buckets : Array (List SourceAddress)) (r : Rows) : Bool :=
  let up := upperMasks 12 r
  let down := lowerMasks 12 r
  let active := fullMask 12
  (!(minimaDegreeSortedFast 12 m r) || maxCount 12 r != k) ||
    ((List.finRange 12).any (maskedBeat up down active) || disconnectedRow 12 r) ||
    (decide (k = 6) && pairCheckFast 12 r) ||
    sourceLookup buckets r || (List.finRange 12).all (fun mark => !maskedWeak up down mark)

theorem archivedRowCheckFast_eq (m k : Nat) (buckets : Array (List SourceAddress)) :
    archivedRowCheckFast m k buckets = archivedRowCheck m k buckets := by
  funext r
  simp only [archivedRowCheckFast, archivedRowCheck, minimaDegreeSortedFast_eq,
    pairCheckFast_eq, coreRejected, noWeakMark]

#print axioms upperDegreeFast_eq
#print axioms minimaDegreeSortedFast_eq
#print axioms archivedRowCheckFast_eq

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
