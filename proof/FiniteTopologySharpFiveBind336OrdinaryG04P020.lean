module

public import FiniteTopologySharpFiveBind336OrdinaryCore
public import FiniteTopologySharpRise336TypedRecords0040

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group04

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def keys080 : List Rows := [
  [4088, 4088, 448, 4032, 4032, 3584, 0, 0, 0, 0, 0, 0], [4088, 4088, 2496, 4032, 4032, 3584, 0, 0, 0, 0, 0, 0], [4088, 4088, 3520, 4032, 4032, 3584, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 4032, 4032, 3584, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 960, 3264, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 1984, 3008, 3264, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 3008, 3264, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 960, 4032, 3264, 3840, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3008, 4032, 3264, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 4032, 3264, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 960, 3520, 3776, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 3008, 3520, 3776, 3840, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 3520, 3776, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 448, 4032, 3776, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 2496, 4032, 3776, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 3520, 4032, 3776, 3840, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 4032, 3776, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 192, 4032, 4032, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 2240, 4032, 4032, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 3264, 4032, 4032, 3840, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3776, 4032, 4032, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 4032, 4032, 3840, 0, 0, 0, 0, 0, 0], [4088, 4088, 448, 3776, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 2496, 3776, 3904, 3968, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3520, 3776, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 3776, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 192, 4032, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 2240, 4032, 3904, 3968, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3264, 4032, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 3776, 4032, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 4032, 3904, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 2112, 4032, 4032, 3968, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3136, 4032, 4032, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 3648, 4032, 4032, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 3904, 4032, 4032, 3968, 0, 0, 0, 0, 0, 0], [4088, 4088, 4032, 4032, 4032, 3968, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 3072, 4032, 4032, 4032, 0, 0, 0, 0, 0, 0], [4088, 4088, 3584, 4032, 4032, 4032, 0, 0, 0, 0, 0, 0], [4088, 4088, 3840, 4032, 4032, 4032, 0, 0, 0, 0, 0, 0], [4088, 4088, 3968, 4032, 4032, 4032, 0, 0, 0, 0, 0, 0],
  [4088, 4088, 4032, 4032, 4032, 4032, 0, 0, 0, 0, 0, 0]
]

def pending080 : List Rows := []

def decisions080 : List AttachedDecision := [
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry000 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry000_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry000_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry001 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry001_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry001_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry002 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry002_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry002_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry003 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry003_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry003_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry004 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry004_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry004_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry005 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry005_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry005_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry006 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry006_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry006_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry007 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry007_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry007_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry008 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry008_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry008_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry009 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry009_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry009_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry010 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry010_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry010_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry011 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry011_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry011_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry012 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry012_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry012_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry013 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry013_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry013_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry014 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry014_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry014_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry015 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry015_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry015_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry016 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry016_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry016_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry017 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry017_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry017_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry018 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry018_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry018_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry019 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry019_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry019_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry020 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry020_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry020_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry021 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry021_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry021_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry022 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry022_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry022_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry023 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry023_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry023_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry024 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry024_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry024_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry025 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry025_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry025_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry026 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry026_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry026_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry027 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry027_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry027_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry028 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry028_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry028_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry029 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry029_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry029_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry030 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry030_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry030_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry031 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry031_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry031_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry032 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry032_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry032_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry033 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry033_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry033_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry034 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry034_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry034_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry035 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry035_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry035_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry036 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry036_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry036_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry037 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry037_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry037_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry038 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry038_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry038_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry039 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry039_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry039_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0040.entry040 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry040_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0040.entry040_checked).2).2)
]

theorem checked080 : CoveredList keys080 pending080 :=
  fun listed => Or.inl (mem_decisions_of_equal_keys (evidence := decisions080) rfl listed)

def packageKeys020 : List Rows := keys080

def packagePending020 : List Rows := pending080

theorem packageCovered020 : CoveredList packageKeys020 packagePending020 :=
  checked080

#print axioms packageCovered020

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group04
