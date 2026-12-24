module

public import ThirteenOneBeatCoreScreen

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

def coreCoordinate (coordinate : List Nat) (x : Fin 12) : Fin 12 :=
  ⟨(coordinate[x.val]?.getD 0) % 12, Nat.mod_lt _ (by decide)⟩

def CoreCoordinatesLink (raw canonical : Rows) (coordinate : List Nat) : Prop :=
  (∀ i j, coreCoordinate coordinate i = coreCoordinate coordinate j → i = j) ∧
  ∀ i j : Fin 12, strict raw i j = strict canonical (coreCoordinate coordinate i) (coreCoordinate coordinate j)

instance (raw canonical : Rows) (coordinate : List Nat) :
    Decidable (CoreCoordinatesLink raw canonical coordinate) := by
  unfold CoreCoordinatesLink
  infer_instance

noncomputable def coreOrderIsoFromCoordinates {raw canonical : Rows} {coordinate : List Nat}
    (orig : StrictOrder 12 raw) (model : StrictOrder 12 canonical)
    (checked : CoreCoordinatesLink raw canonical coordinate) : CategoryOrder orig ≃o CategoryOrder model := by
  let rename := Equiv.ofBijective (coreCoordinate coordinate)
    ⟨checked.1,Finite.surjective_of_injective checked.1⟩
  refine ⟨rename,?_⟩
  intro (x : Fin 12) (y : Fin 12)
  change (rename x = rename y ∨ strict canonical (rename x) (rename y) = true) ↔
    (x = y ∨ strict raw x y = true)
  exact or_congr (rename.apply_eq_iff_eq)
    (congrArg (· = true) (checked.2 x y).symm).to_iff

structure CoreLink where
  raw : Rows
  model : Rows
  labels : List Nat

def CoreLink.checked (entry : CoreLink) : Bool :=
  orderCheck 12 entry.model && decide (CoreCoordinatesLink entry.raw entry.model entry.labels)

theorem core_link_sound (entry : CoreLink) (valid : entry.checked = true)
    (ord : StrictOrder 12 entry.raw) :
    ∃ normalized : StrictOrder 12 entry.model, Nonempty (CategoryOrder ord ≃o CategoryOrder normalized) := by
  obtain ⟨validOrder,link⟩ := Bool.and_eq_true_iff.mp valid
  let normalized : StrictOrder 12 entry.model := orderCheck_sound validOrder
  exact ⟨normalized,⟨coreOrderIsoFromCoordinates ord normalized (of_decide_eq_true link)⟩⟩

#print axioms core_link_sound

end ThirteenNoBeatLayout.OneBeatCore
