module

public import ThirteenOneBeatCoreQuotientSupport
public import ThirteenOneBeatCachedScanner

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology

def coordinateKey (row : Rows) : Nat :=
  row.foldl (fun k word => 4096*k + word) 0

structure IndexedCoreLink where
  key : Nat
  link : CoreLink

def searchCoreKeys (items : Array IndexedCoreLink) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, high =>
      if lo < high then
        let mid := (lo+high)/2
        match items[mid]? with
        | none => none
        | some entry =>
            if key < entry.key then searchCoreKeys items key fuel lo mid
            else if entry.key < key then searchCoreKeys items key fuel (mid+1) high
            else some mid
      else none

def coreLinkLookup (items : Array IndexedCoreLink) (raw : Rows) : Option CoreLink := do
  let idx ← searchCoreKeys items (coordinateKey raw) 24 0 items.size
  let entry ← items[idx]?
  some entry.link

def hasCoreLink (items : Array IndexedCoreLink) (raw : Rows) : Bool :=
  (coreLinkLookup items raw).any (fun link => link.raw == raw)

theorem coreLinkLookup_sound {items : Array IndexedCoreLink} {raw : Rows}
    (accepted : hasCoreLink items raw = true) :
    ∃ entry ∈ items, entry.link.raw = raw := by
  unfold hasCoreLink coreLinkLookup at accepted
  cases which : searchCoreKeys items (coordinateKey raw) 24 0 items.size with
  | none => simp [which] at accepted
  | some i =>
      cases found : items[i]? with
      | none => simp [which,found] at accepted
      | some entry =>
          have eq : entry.link.raw = raw := by simpa [which,found] using accepted
          exact ⟨entry,Array.mem_iff_getElem?.mpr ⟨i,found⟩,eq⟩

#print axioms coreLinkLookup_sound

end ThirteenNoBeatLayout.OneBeatCore
