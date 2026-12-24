module

public import ThirteenTwinCanonicalAnchor

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology

def rowIncidencePriority (raw : Rows) (mark : Fin 12) : Nat :=
  if strict raw mark.castSucc (Fin.last 12) then 2
  else if strict raw (Fin.last 12) mark.castSucc then 1 else 0

theorem rowIncidencePriority_append (r : Rows) (d : DownUpDescriptor) (p : Fin 12) :
    rowIncidencePriority (appendDownUp 12 r d) p = incidencePriority d p := by
  simp only [rowIncidencePriority,incidencePriority,appendDownUp_old_last,appendDownUp_last_old]

def twinCanonicalRow (r : Rows) (mark : Fin 12) (raw : Rows) : Prop :=
  ∀ a b : Fin 12, a < b → a ≠ mark → b ≠ mark → sameStrictNeighbours r a b →
    rowIncidencePriority raw b ≤ rowIncidencePriority raw a

theorem twin_canonical_append {r : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (anchored : orderedTwinAttachments r mark d) :
    twinCanonicalRow r mark (appendDownUp 12 r d) := by
  intro a b rel awayA awayB same
  rw [rowIncidencePriority_append,rowIncidencePriority_append]
  exact anchored a b rel awayA awayB same

instance (r : Rows) (a b : Fin 12) : Decidable (sameStrictNeighbours r a b) := by
  unfold sameStrictNeighbours
  infer_instance

def usefulTwinPair (r : Rows) (mark : Fin 12) (ab : Fin 12 × Fin 12) : Prop :=
  ab.1 < ab.2 ∧ ab.1 ≠ mark ∧ ab.2 ≠ mark ∧ sameStrictNeighbours r ab.1 ab.2

instance (r : Rows) (mark : Fin 12) (ab : Fin 12 × Fin 12) : Decidable (usefulTwinPair r mark ab) := by
  unfold usefulTwinPair
  infer_instance

def canonicalProposalBank (r : Rows) (up down : List (Fin 12 × Fin 12)) (mark : Fin 12)
    (twins : List (Fin 12 × Fin 12)) : List DownUpDescriptor :=
  (knownProposals r up down mark).filter fun d =>
    twins.all fun p => decide (incidencePriority d p.2 ≤ incidencePriority d p.1)

theorem checked_canonical_routes_sound {r raw : Rows} {mark : Fin 12} {entries : List RouteWitness}
    {up down twins : List (Fin 12 × Fin 12)} {proposals : List DownUpDescriptor}
    (upOk : upPairs r = up) (downOk : downPairs r = down)
    (twinOk : twins.all (fun p => decide (usefulTwinPair r mark p)) = true)
    (known : canonicalProposalBank r up down mark twins = proposals)
    (checked : checkPreparedRoutes r mark entries proposals = true)
    (scan : raw ∈ prunedMarkedRows r mark) (canonical : twinCanonicalRow r mark raw) :
    ∃ entry ∈ entries, entry.mark = mark ∧ entry.raw = raw := by
  have bitScan := bit_scan_covers_pruned scan
  rw [← bitPrunedKnownPairs_eq mark upOk downOk] at bitScan
  obtain ⟨d,accepted,rfl⟩ := List.mem_map.mp bitScan
  obtain ⟨named,passed⟩ := List.mem_filter.mp accepted
  change d ∈ knownProposals r up down mark at named
  have constraints : (twins.all fun p => decide (incidencePriority d p.2 ≤ incidencePriority d p.1)) = true := by
    apply List.all_eq_true.mpr
    intro p index
    obtain ⟨lt,left,right,same⟩ := of_decide_eq_true (List.all_eq_true.mp twinOk p index)
    have sorted := canonical p.1 p.2 lt left right same
    exact decide_eq_true (by simpa only [rowIncidencePriority_append] using sorted)
  have candidate : d ∈ canonicalProposalBank r up down mark twins :=
    List.mem_filter.mpr ⟨named,constraints⟩
  have inside : d ∈ proposals := known ▸ candidate
  have observed := List.all_eq_true.mp checked d inside
  simp only [passed,Bool.not_true,Bool.false_or] at observed
  obtain ⟨entry,listed,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp observed)
  exact ⟨entry,listed,congrArg Prod.fst same,congrArg Prod.snd same⟩

#print axioms checked_canonical_routes_sound

end ThirteenNoBeatLayout.OneBeatCore