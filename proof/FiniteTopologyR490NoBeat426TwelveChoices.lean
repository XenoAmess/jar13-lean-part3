module

public import FiniteTopologyR490NoBeat426FirstThirteen

@[expose] public section

namespace FiniteTopology.R490FloorChecks

def first426FromTwelve : List (Nat × Nat) := first426Candidates.drop 7

theorem first426FromTwelve_eq :
    first426FromTwelve = (12, 12) :: first426FromThirteen := by
  decide +kernel

theorem first426FromTwelve_keys : first426FromTwelve =
    [(12, 12), (13, 13), (14, 14), (15, 15), (23, 20), (27, 24), (31, 28),
     (39, 36), (43, 40), (47, 44), (51, 48), (55, 52), (59, 56), (63, 60)] := by
  rw [first426FromTwelve_eq, first426FromThirteen_eq, first426UpperTail_exact]

#print axioms first426FromTwelve_eq
#print axioms first426FromTwelve_keys

end FiniteTopology.R490FloorChecks
