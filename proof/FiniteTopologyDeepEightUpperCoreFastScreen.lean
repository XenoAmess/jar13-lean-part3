module

public import FiniteTopologyDeepEightUpperCoreAudit
public import FiniteTopologyDeepEightFastInsertionAudit

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen WeakDeletionMaskedBeat

/-- Short screen witnesses for a quotiented marked larger-core row. -/
structure UpperCoreScreen where
  bad : List KnownDominator
  upperIsolates : List (Fin 13 × Fin 13)
  lowerIsolates : List (Fin 13 × Fin 13)
  final : List UpperCoreMarkWitness

def checkedActiveNeighborhood (r : Rows) (active : Nat)
    (pairs : List (Fin 13 × Fin 13)) : Bool :=
  if pairs.any (fun w => isolatedPairCheck r active w.1 w.2) then false
  else maskedGreedy (upperMasks 13 r) (lowerMasks 13 r) 13 active

private theorem checkedActiveNeighborhood_eq {r : Rows} (order : StrictOrder 13 r) (active : Nat)
    (pairs : List (Fin 13 × Fin 13)) :
    checkedActiveNeighborhood r active pairs = maskedGreedy (upperMasks 13 r) (lowerMasks 13 r) 13 active := by
  unfold checkedActiveNeighborhood
  split
  next found =>
    obtain ⟨⟨p,q⟩, _, tested⟩ := List.any_eq_true.mp found
    exact (isolated_pair_blocks_masked_contraction order active p q tested).symm
  next => rfl

def UpperCoreScreen.checkBeatFree (hints : UpperCoreScreen) (r : Rows) : Bool :=
  let mark := (12 : Fin 13)
  !((checkedActiveNeighborhood r (extensionAbove 13 r mark) hints.upperIsolates) ||
    (checkedActiveNeighborhood r (extensionBelow 13 r mark) hints.lowerIsolates)) ||
      checkUpperCoreMark hints.final r mark

theorem UpperCoreScreen.checkedBeatFree_excludes (hints : UpperCoreScreen) {r : Rows}
    (order : StrictOrder 13 r) (checked : hints.checkBeatFree r = true) :
    ¬ HasAtlasProfile (ofRows order 12) 8 2 8 1 := by
  intro actual
  rcases Bool.or_eq_true_iff.mp checked with shortcut | regular
  · rw [checkedActiveNeighborhood_eq order, checkedActiveNeighborhood_eq order] at shortcut
    have necessary := masked_weak_necessary order 12 actual
    have above : (upperMasks 13 r).get (12 : Fin 13) = extensionAbove 13 r (12 : Fin 13) :=
      Vector.getElem_ofFn (f := fun i : Fin 13 => extensionAbove 13 r i) (12 : Fin 13).isLt
    have below : (lowerMasks 13 r).get (12 : Fin 13) = extensionBelow 13 r (12 : Fin 13) :=
      Vector.getElem_ofFn (f := fun i : Fin 13 => extensionBelow 13 r i) (12 : Fin 13).isLt
    rw [maskedWeak, above, below] at necessary
    change (!((maskedGreedy (upperMasks 13 r) (lowerMasks 13 r) 13 (extensionAbove 13 r 12)) ||
      (maskedGreedy (upperMasks 13 r) (lowerMasks 13 r) 13 (extensionBelow 13 r 12)))) = true at shortcut
    change (((maskedGreedy (upperMasks 13 r) (lowerMasks 13 r) 13 (extensionAbove 13 r 12)) ||
      (maskedGreedy (upperMasks 13 r) (lowerMasks 13 r) 13 (extensionBelow 13 r 12)))) = true at necessary
    rw [necessary] at shortcut
    contradiction
  · exact checkUpperCoreMark_excludes order 12 regular actual

def UpperCoreScreen.oneBeatFastGroup (hints : UpperCoreScreen) (r : Rows) : FastLastInsertionGroup :=
  ⟨⟨r, hints.bad, []⟩, [], hints.upperIsolates, hints.lowerIsolates⟩

def UpperCoreScreen.checkOneBeatAtAnchor (hints : UpperCoreScreen) (r : Rows) (d : DownUpDescriptor) : Bool :=
  let source := appendDownUp 12 r d
  hints.bad.any (KnownDominator.check source 11) ||
    (hints.oneBeatFastGroup r).fastReject d ||
    checkUpperCoreMark hints.final source 11

theorem UpperCoreScreen.checkedOneBeatAtAnchor_excludes (hints : UpperCoreScreen)
    {r : Rows} {d : DownUpDescriptor} (order : StrictOrder 13 (appendDownUp 12 r d))
    (checked : hints.checkOneBeatAtAnchor r d = true) :
    ¬ HasAtlasProfile (ofRows order 11) 8 2 8 1 := by
  intro actual
  rcases Bool.or_eq_true_iff.mp checked with earlier | canonical
  · rcases Bool.or_eq_true_iff.mp earlier with wrong | contraction
    · obtain ⟨w, _, recognized⟩ := List.any_eq_true.mp wrong
      exact w.rejects order 11 recognized actual
    · exact FastLastInsertionGroup.fastReject_sound order contraction actual
  · exact checkUpperCoreMark_excludes order 11 canonical actual

#print axioms UpperCoreScreen.checkedBeatFree_excludes
#print axioms UpperCoreScreen.checkedOneBeatAtAnchor_excludes

end FiniteTopology.DeepEightCatalogue
