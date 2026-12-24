module

public import ThirteenNoBeatFilteredTableA3B3
public import ThirteenNoBeatFilteredTableA3B5
public import ThirteenNoBeatFilteredTableA3B7
public import ThirteenNoBeatFilteredTableA3B15
public import ThirteenNoBeatFilteredTableA7B7

@[expose] public section

namespace ThirteenNoBeatLayout

open FiniteTopology ObstructionStructure Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def observed (a b : Nat) : List (List Nat × List (Fin 13)) :=
  match a,b with
  | 3,3 => A3B3.observed
  | 3,5 => A3B5.observed
  | 3,7 => A3B7.observed
  | 3,15 => A3B15.observed
  | 7,7 => A7B7.observed
  | _,_ => []

theorem observed_actual_source {P : Type*} [PartialOrder P] [Fintype P]
    (size : Nat.card P = 13) (core : NoBeat P) (point : P) (weak : IsWeakPoint point)
    (connected : ∀ y, (comparabilitySetoid P).r y point)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) 8) :
    ∃ (a b : Nat) (top : List Nat) (marks : List (Fin 13)), (a,b) ∈ normalShapes ∧ (top,marks) ∈ observed a b ∧
      ∃ ord : StrictOrder 13 (orderedRows a b top), ∃ labels : CategoryOrder ord ≃o P,
        ∃ mark : Fin 13, mark ∈ marks ∧ labels mark = point := by
  obtain ⟨a,b,top,shape,seen,ord,labels,mark,marked,retained,pin⟩ :=
    normal_mark_in_filtered_layout size core point weak connected ordinary
  have entered : ∃ marks, (top,marks) ∈ observed a b ∧ (show Fin 13 from mark) ∈ marks := by
    simp only [normalShapes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at shape
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact A3B3.weak_mem_observed seen marked retained
    · exact A3B5.weak_mem_observed seen marked retained
    · exact A3B7.weak_mem_observed seen marked retained
    · exact A3B15.weak_mem_observed seen marked retained
    · exact A7B7.weak_mem_observed seen marked retained
  obtain ⟨marks,representative,pinned⟩ := entered
  exact ⟨a,b,top,marks,shape,representative,ord,labels,mark,pinned,pin⟩

#print axioms observed_actual_source

end ThirteenNoBeatLayout
