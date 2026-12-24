module

public import FiniteTopologyTwelveSevenReducibleParents
public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyMarkedIsomorphism
public import FiniteTopologyLSMarkedAtlasStepSound
public import Std.Data.HashSet.Lemmas

@[expose] public section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySevenRegrowth436

def permValue (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0

/-- Check an explicit relabelling and the distinguished label in the same direction. -/
def checkedMarkedPermutation {n : Nat} (raw model : Rows) (x y : Fin n) (p : List Nat) : Bool :=
  checkedPermutation n raw model p && (permValue p x.val == y.val)

theorem orderIso_of_checkedMarkedPermutation {n : Nat} {raw model : Rows} {p : List Nat}
    (src : StrictOrder n raw) (tgt : StrictOrder n model) {x y : Fin n}
    (checked : checkedMarkedPermutation raw model x y p = true) :
    ∃ iso : CategoryOrder src ≃o CategoryOrder tgt, iso x = y := by
  obtain ⟨permutation,matched⟩ := Bool.and_eq_true_iff.mp checked
  simp only [checkedPermutation, Bool.and_eq_true, decide_eq_true_eq] at permutation
  obtain ⟨⟨bounded,injective⟩,compares⟩ := permutation
  let f (j : Fin n) : Fin n := ⟨permValue p j, bounded j⟩
  have inj : Function.Injective f := fun i j h => injective i j (congrArg Fin.val h)
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine (markedIsoCheck_iff_orderIso src tgt).mp ((markedIsoCheck_iff src tgt).mpr ⟨e,?_,compares⟩)
  exact Fin.ext (beq_iff_eq.mp matched)

#print axioms orderIso_of_checkedMarkedPermutation

/-- An indexed relabelling from an inserted mark-preserving beat point
to a selected representative at the next size. -/
structure AtlasBeatRoute where
  lower : Nat
  upper : Nat
  target : Nat
  relabel : List Nat

def AtlasBeatRoute.key (entry : AtlasBeatRoute) : Nat × Nat :=
  (entry.lower, entry.upper)

def beatDescriptorKey (desc : DownUpDescriptor) : Nat × Nat :=
  (desc.below, desc.above)

def fastRoutePayloadCheck {n : Nat} (m : Rows × Fin n)
    (bank : Array Rows) (entry : AtlasBeatRoute) : Bool :=
  match bank[entry.target]? with
  | none => false
  | some row =>
    orderCheck (n+1) row &&
      checkedMarkedPermutation
        (appendDownUp n m.1 ⟨entry.lower,entry.upper⟩) row m.2.castSucc (Fin.last n)
        entry.relabel

/-- Verify payloads once and use a finite key set to check descriptor coverage. -/
def fastAtlasBeatRouteCheck {n : Nat} (m : Rows × Fin n) (bank : Array Rows)
    (routes : List AtlasBeatRoute) : Bool :=
  let keys := Std.HashSet.ofList (routes.map AtlasBeatRoute.key)
  ((markedBeatInsertionDescriptors m.1 m.2).all fun desc => keys.contains (beatDescriptorKey desc)) &&
    routes.all (fastRoutePayloadCheck m bank)

theorem fastAtlasBeatRouteCheck_sound {n : Nat} {m : Rows × Fin n}
    {bank : Array Rows} {routes : List AtlasBeatRoute}
    (checked : fastAtlasBeatRouteCheck m bank routes = true)
    {desc : DownUpDescriptor} (eligible : desc ∈ markedBeatInsertionDescriptors m.1 m.2)
    (source : StrictOrder (n+1) (appendDownUp n m.1 desc)) :
    ∃ (index : Nat) (row : Rows), bank[index]? = some row ∧ ∃ order : StrictOrder (n+1) row,
      ∃ iso : CategoryOrder source ≃o CategoryOrder order, iso m.2.castSucc = Fin.last n := by
  obtain ⟨complete, valid⟩ := Bool.and_eq_true_iff.mp checked
  have keyKnown := List.all_eq_true.mp complete desc eligible
  have present : beatDescriptorKey desc ∈ routes.map AtlasBeatRoute.key :=
    List.contains_iff_mem.mp (by simpa only [Std.HashSet.contains_ofList] using keyKnown)
  obtain ⟨entry, listed, same⟩ := List.mem_map.mp present
  have entries : (⟨entry.lower, entry.upper⟩ : DownUpDescriptor) = desc := by
    cases desc
    cases same
    rfl
  have payload := List.all_eq_true.mp valid entry listed
  unfold fastRoutePayloadCheck at payload
  split at payload
  · contradiction
  · rename_i row found
    obtain ⟨goodOrder, relabel⟩ := Bool.and_eq_true_iff.mp payload
    rw [entries] at relabel
    let order := orderCheck_sound goodOrder
    obtain ⟨iso, fixed⟩ := orderIso_of_checkedMarkedPermutation source order relabel
    exact ⟨entry.target, row, found, order, iso, fixed⟩

#print axioms fastAtlasBeatRouteCheck_sound

def decodeRoutes (text : String) : List AtlasBeatRoute :=
  ((text.splitOn " ").filterMap String.toNat?).map fun word =>
    let labels := (List.range 12).map (fun i => (word >>> (29 + 4 * i)) &&& 15)
    ⟨word &&& 2047, (word >>> 11) &&& 2047, (word >>> 22) &&& 127, labels⟩

end FiniteTopology.MarkedOrder.TwelveOrdinarySevenRegrowth436
