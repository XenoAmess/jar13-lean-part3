module

public import ThirteenShallowEightLowerTargetHyperedges

@[expose] public section

namespace ThirteenShallowEightLowerTargets.SparseFive

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows cocycle_of_rows)

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def rows : Rows := [1984, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1084]
theorem sparseOrder : StrictOrder 12 rows := orderCheck_sound (by decide +kernel)

def peaksA : Fin 4 → Fin 12 := ![2, 3, 4, 5]
def peaksB : Fin 4 → Fin 12 := ![6, 7, 8, 9]
def pivot : Fin 12 := 10

def leftPairs : List (CycleWitness 12) := [
  ⟨[],0,[]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],11,[2, 1, 3]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[3, 1, 4]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 1, 5]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩
]

def rightPairs : List (CycleWitness 12) := [
  ⟨[],0,[]⟩,
  ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩,
  ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 8]⟩,
  ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 9]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[7, 0, 8]⟩,
  ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[7, 0, 9]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[8, 0, 9]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩,
  ⟨[],0,[]⟩
]

def triples : List (CycleWitness 12) := [
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[2, 1, 6, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[2, 1, 7, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[2, 1, 8, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[2, 1, 9, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 1, 6, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 1, 7, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 1, 8, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 1, 9, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[4, 1, 6, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[4, 1, 7, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[4, 1, 8, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[4, 1, 9, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[5, 1, 6, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[5, 1, 7, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[5, 1, 8, 0, 10]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[5, 1, 9, 0, 10]⟩
]

def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def witnessAt (table : List (CycleWitness 12)) (i j : Fin 4) : CycleWitness 12 :=
  table[4*i.val+j.val]?.getD ⟨[],0,[]⟩

theorem cocycles_checked : weights.all (fun w => decide (@CocycleRows 12 rows w)) = true := by
  decide +kernel

theorem valid_of_listed {w : CycleWitness 12} (h : weights.contains w.weights = true) :
    @CocycleRows 12 rows w.weights :=
  of_decide_eq_true (List.all_eq_true.mp cocycles_checked _ (List.contains_iff_mem.mp h))

theorem left_paths (ord : StrictOrder 12 rows) :
    ∀ i j : Fin 4, i < j →
      (witnessAt leftPairs i j).PathValid ord (peaksA i) (peaksA j) ∧
      weights.contains (witnessAt leftPairs i j).weights = true := by
  have same : ord = sparseOrder := Subsingleton.elim _ _
  subst ord
  decide +kernel

theorem right_paths (ord : StrictOrder 12 rows) :
    ∀ i j : Fin 4, i < j →
      (witnessAt rightPairs i j).PathValid ord (peaksB i) (peaksB j) ∧
      weights.contains (witnessAt rightPairs i j).weights = true := by
  have same : ord = sparseOrder := Subsingleton.elim _ _
  subst ord
  decide +kernel

theorem triple_paths (ord : StrictOrder 12 rows) :
    ∀ i j : Fin 4,
      CycleWitness.HyperPath ord [peaksA i,peaksB j,pivot] (witnessAt triples i j) ∧
      weights.contains (witnessAt triples i j).weights = true := by
  have same : ord = sparseOrder := Subsingleton.elim _ _
  subst ord
  decide +kernel

theorem pair_clash (ord : StrictOrder 12 rows) {table : List (CycleWitness 12)}
    {labels : Fin 4 → Fin 12}
    (checked : ∀ i j : Fin 4, i < j → (witnessAt table i j).PathValid ord (labels i) (labels j) ∧
      weights.contains (witnessAt table i j).weights = true)
    (i j : Fin 4) (apart : i ≠ j) (U : Set (WithLowerSet (CategoryOrder ord)))
    (categorical : IsCategoricalOpen U)
    (left : WithLowerSet.toLowerSet (show CategoryOrder ord from labels i) ∈ U)
    (right : WithLowerSet.toLowerSet (show CategoryOrder ord from labels j) ∈ U) : False := by
  rcases lt_or_gt_of_ne apart with lt | gt
  · obtain ⟨path,listed⟩ := checked i j lt
    exact (witnessAt table i j).incompatible ord ⟨valid_of_listed listed,path⟩ categorical left right
  · obtain ⟨path,listed⟩ := checked j i gt
    exact (witnessAt table j i).incompatible ord ⟨valid_of_listed listed,path⟩ categorical right left

theorem lower (ord : StrictOrder 12 rows) {d : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) d) : 5 ≤ d := by
  apply ordinary_lower_of_two_four_cliques
    (fun i => (show CategoryOrder ord from peaksA i))
    (fun i => (show CategoryOrder ord from peaksB i))
    (show CategoryOrder ord from pivot)
    (pair_clash ord (left_paths ord)) (pair_clash ord (right_paths ord)) _ cover
  intro i j U categorical left right atPivot
  obtain ⟨path,listed⟩ := triple_paths ord i j
  exact no_open_of_hypercycle (tips := ([peaksA i,peaksB j,pivot] : List (CategoryOrder ord)))
    (cocycle_of_rows ord (valid_of_listed listed))
    path.1 path.2 categorical (by
      intro x member
      rcases List.mem_cons.mp member with first | rest
      · exact first.symm ▸ left
      · rcases List.mem_cons.mp rest with second | final
        · exact second.symm ▸ right
        · exact (List.mem_singleton.mp final).symm ▸ atPivot)

#print axioms lower

end ThirteenShallowEightLowerTargets.SparseFive
