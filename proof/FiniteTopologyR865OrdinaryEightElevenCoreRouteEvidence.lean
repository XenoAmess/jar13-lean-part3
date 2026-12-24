module

public import ThirteenElevenCoreFinalSupport
public import ThirteenTwinCanonicalRoutes

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 25000

def HasCanonicalMarkedModel (mark : Fin 12) (raw : Rows) : Prop :=
  ∀ ord : StrictOrder 13 raw, ∃ r ∈ models, ∃ model : StrictOrder 13 r,
    ∃ e : CategoryOrder ord ≃o CategoryOrder model,
      e (show CategoryOrder ord from mark.castSucc) = (show CategoryOrder model from (12 : Fin 13))

theorem has_canonical_marked_model {raw : Rows} {mark : Fin 12} {entries : List RouteWitness}
    (checked : entries.all RouteWitness.verified = true)
    (resolved : entries.all (fun entry => models.contains entry.model) = true)
    (seen : ∃ entry ∈ entries, entry.mark = mark ∧ entry.raw = raw) :
    HasCanonicalMarkedModel mark raw := by
  obtain ⟨entry,listed,rfl,rfl⟩ := seen
  intro ord
  have verified := List.all_eq_true.mp checked entry listed
  have known := List.contains_iff_mem.mp (List.all_eq_true.mp resolved entry listed)
  obtain ⟨target,iso,markAgrees⟩ := entry.sound verified ord
  exact ⟨entry.model,known,target,iso,markAgrees⟩

def CanonicalMarkedRoutesAt (old : Rows) : Prop :=
  ∀ {raw : Rows} {mark : Fin 12}, raw ∈ prunedMarkedRows old mark →
    twinCanonicalRow old mark raw → HasCanonicalMarkedModel mark raw

def CanonicalMarkedRoutes : List Rows → Prop
  | [] => True
  | current :: rest => CanonicalMarkedRoutesAt current ∧ CanonicalMarkedRoutes rest

theorem marked_routes_append {left right : List Rows}
    (coveredLeft : CanonicalMarkedRoutes left) (coveredRight : CanonicalMarkedRoutes right) :
    CanonicalMarkedRoutes (left ++ right) := by
  induction left with
  | nil => exact coveredRight
  | cons current rest ih =>
    exact ⟨coveredLeft.1,ih coveredLeft.2⟩

theorem marked_routes_at_member {row : Rows} {all : List Rows} (member : row ∈ all)
    (validated : CanonicalMarkedRoutes all) : CanonicalMarkedRoutesAt row := by
  induction all with
  | nil => simp at member
  | cons current rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact validated.1
    · exact ih member validated.2

#print axioms has_canonical_marked_model
#print axioms marked_routes_append
#print axioms marked_routes_at_member

end ThirteenElevenCore.FinalRoutes
