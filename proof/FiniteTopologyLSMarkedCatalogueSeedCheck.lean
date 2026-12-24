module

public import FiniteTopologyLSMarkedPaddingProfileSound
public import FiniteTopologyLSMarkedWeakInsertion

@[expose] public section


namespace FiniteTopology.MarkedOrder

open Topology

def labelLe {n : Nat} (rows : Rows) (a b : Fin n) : Prop :=
  a = b ∨ strict rows a b = true

local instance {n : Nat} (rows : Rows) (a b : Fin n) : Decidable (labelLe rows a b) := by
  unfold labelLe
  infer_instance

def comparisonReach {n : Nat} (rows : Rows) (root : Fin n) : Nat → Finset (Fin n)
  | 0 => {root}
  | fuel+1 =>
    let visited := comparisonReach rows root fuel
    Finset.univ.filter fun a => ∃ b ∈ visited,
      labelLe rows a b ∨ labelLe rows b a

theorem comparisonReach_sound {n : Nat} {rows : Rows}
    (order : StrictOrder n rows) (root : Fin n) {fuel : Nat} {a : Fin n}
    (found : a ∈ comparisonReach rows root fuel) :
    Relation.ReflTransGen (fun a b : CategoryOrder order => a ≤ b ∨ b ≤ a) a root := by
  induction fuel generalizing a with
  | zero =>
    have e : a = root := Finset.mem_singleton.mp found
    subst a
    exact .refl
  | succ fuel prev =>
    obtain ⟨b,member,relation⟩ := (Finset.mem_filter.mp found).2
    have step : (show CategoryOrder order from a) ≤ (show CategoryOrder order from b) ∨
        (show CategoryOrder order from b) ≤ (show CategoryOrder order from a) := relation
    exact (Relation.ReflTransGen.single
      (r := fun x y : CategoryOrder order => x ≤ y ∨ y ≤ x) step).trans (prev member)

def connectedFrom {n : Nat} (rows : Rows) (root : Fin n) : Bool :=
  let visited := comparisonReach rows root n
  decide (∀ a : Fin n, a ∈ visited)

theorem connectedFrom_sound {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    (root : Fin n) (checked : connectedFrom rows root = true) :
    orderComponentCount (CategoryOrder order) = 1 :=
  (orderComponentCount_eq_one_iff_connected (show CategoryOrder order from root)).mpr
    (fun a => comparisonReach_sound order root ((of_decide_eq_true checked) a))

def labelBeat {n : Nat} (rows : Rows) (y d : Fin n) : Prop :=
  (strict rows y d = true ∧ ∀ z : Fin n, strict rows y z = true → labelLe rows d z) ∨
  (strict rows d y = true ∧ ∀ z : Fin n, strict rows z y = true → labelLe rows z d)

local instance {n : Nat} (rows : Rows) (y d : Fin n) : Decidable (labelBeat rows y d) := by
  unfold labelBeat
  infer_instance

def irreducibleAt {n : Nat} (rows : Rows) (mark : Fin n) : Bool :=
  decide (∀ y d : Fin n, y ≠ mark → d ≠ mark → ¬ labelBeat rows y d)

theorem irreducibleAt_sound {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    (mark : Fin n) (checked : irreducibleAt rows mark = true) :
    NoSameColorBeat (fun y : CategoryOrder order => y = (show CategoryOrder order from mark)) := by
  intro y d colors beat
  by_cases marked : y = mark
  · have also : d = mark := Eq.mp colors marked
    subst y
    subst d
    rcases beat with ⟨bad,_⟩ | ⟨bad,_⟩ <;> exact (lt_irrefl _) bad
  · have other : d ≠ mark := fun dm => marked (Eq.mpr colors dm)
    exact (of_decide_eq_true checked) y d marked other beat

def lastCutFits (n : Nat) (source target : Rows) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    strict source i j == strict target i j

noncomputable def lastCutOrderIso {n : Nat} {source target : Rows}
    (sourceOrder : StrictOrder (n+1) source) (targetOrder : StrictOrder n target)
    (checked : lastCutFits n source target = true) :
    CategoryOrder targetOrder ≃o
      {z : CategoryOrder sourceOrder // z ≠ (show CategoryOrder sourceOrder from Fin.last n)} := by
  let emb (z : CategoryOrder targetOrder) :
      {z : CategoryOrder sourceOrder // z ≠ (show CategoryOrder sourceOrder from Fin.last n)} :=
    ⟨(show Fin n from z).castSucc, Fin.castSucc_ne_last _⟩
  refine ⟨Equiv.ofBijective emb ⟨?_,?_⟩,?_⟩
  · intro a b h
    exact Fin.castSucc_injective n (congrArg Subtype.val h)
  · intro z
    obtain ⟨a,h⟩ := Fin.exists_castSucc_eq.mpr z.property
    exact ⟨a,Subtype.ext h⟩
  · intro a b
    have bits := beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checked a (List.mem_finRange a)) b (List.mem_finRange b))
    change ((show Fin n from a).castSucc = (show Fin n from b).castSucc ∨
      strict source (show Fin n from a).castSucc (show Fin n from b).castSucc = true) ↔
      (a = b ∨ strict target (show Fin n from a) (show Fin n from b) = true)
    rw [show strict source (show Fin n from a).castSucc (show Fin n from b).castSucc =
      strict target (show Fin n from a) (show Fin n from b) from bits]
    exact or_congr ⟨fun h => Fin.castSucc_injective n h,congrArg (fun i : Fin n => i.castSucc)⟩ Iff.rfl

/-- A candidate root uses the last source index as the distinguished weak point. -/
structure SeedRows where
  source : Rows
  target : Rows

def SeedRows.check (seed : SeedRows) : Bool :=
  let n := seed.target.length
  let mark := Fin.last n
  (seed.source.length == n+1) && orderCheck (n+1) seed.source && orderCheck n seed.target &&
  weakWithin seed.source (List.range (n+1)) n && !beatWithin seed.source (List.range (n+1)) n &&
  irreducibleAt seed.source mark && connectedFrom seed.source mark &&
  lastCutFits n seed.source seed.target

def SeedRows.Certifies (seed : SeedRows) : Prop :=
  let n := seed.target.length
  ∃ sourceOrder : StrictOrder (n+1) seed.source, ∃ targetOrder : StrictOrder n seed.target,
    let x : CategoryOrder sourceOrder := Fin.last n
    seed.source.length = n+1 ∧ IsWeakPoint x ∧ ¬ (UpBeat x ∨ DownBeat x) ∧
      NoSameColorBeat (fun z : CategoryOrder sourceOrder => z = x) ∧
      orderComponentCount (CategoryOrder sourceOrder) = 1 ∧
      Nonempty (CategoryOrder targetOrder ≃o {z : CategoryOrder sourceOrder // z ≠ x})

theorem SeedRows.sound (seed : SeedRows) (checked : seed.check = true) : seed.Certifies := by
  unfold SeedRows.check at checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨remaining,cut⟩ := checked
  obtain ⟨remaining,connected⟩ := remaining
  obtain ⟨remaining,irreducible⟩ := remaining
  obtain ⟨remaining,nonBeat⟩ := remaining
  obtain ⟨remaining,weak⟩ := remaining
  obtain ⟨remaining,target⟩ := remaining
  obtain ⟨size,source⟩ := remaining
  let ord := orderCheck_sound source
  let tgt := orderCheck_sound target
  let mark := Fin.last seed.target.length
  refine ⟨ord,tgt,size,(weakWithin_iff_isWeakPoint ord mark).mp weak,?_,
    irreducibleAt_sound ord mark irreducible,connectedFrom_sound ord mark connected,
    ⟨lastCutOrderIso ord tgt cut⟩⟩
  intro beat
  have yes := (beatWithin_full_iff ord (show CategoryOrder ord from mark)).mpr beat
  change beatWithin seed.source (List.range (seed.target.length+1)) seed.target.length = true at yes
  simp [yes] at nonBeat

theorem checked_seed_rows {bank : List SeedRows} (checked : bank.all SeedRows.check = true) :
    ∀ seed ∈ bank, seed.Certifies := by
  intro seed listed
  exact seed.sound (List.all_eq_true.mp checked seed listed)

#print axioms comparisonReach_sound
#print axioms irreducibleAt_sound
#print axioms lastCutOrderIso
#print axioms checked_seed_rows

end FiniteTopology.MarkedOrder
