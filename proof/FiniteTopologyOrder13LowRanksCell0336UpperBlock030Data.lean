module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlockHeader

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock030

open Order13LowRanksCell0336

def targets : Array Rows := #[[8176, 8176, 8176, 8176, 6912, 6912, 7680, 5120, 6144, 6144, 0, 0, 0]]

def witnessesPart00 : List (Rows × WeakIncidenceCertificate) := [
  ([8176, 8176, 8176, 8176, 6912, 6912, 7680, 5120, 6144, 6144, 0, 0, 0], .archivedOrObstructed (.obstruction ⟨3, [529, 536, 577, 584, 1089, 1096, 1153, 1160, 4113, 4120, 4225, 4232], [4232]⟩))]

def witnesses : List (Rows × WeakIncidenceCertificate) := witnessesPart00

def upperPart00 : List (WeightedOrbitCertificate) := [
  ⟨[61, 63, 63, 63], #[1, 0, 0, 2, 0, 3, 2, 5, 0, 3, 2, 5, 3, 6, 5, 8, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 1, -2, 3, 0, 1, -2, 6, 3, 4, 1, 6, 3, 4, 1], 1, [-2, 1, 2, 3, 5, 6, 8], [(-2, [55]), (1, [63]), (2, [10, 6, 3]), (3, [47, 27, 23, 12, 9, 5]), (5, [14, 11, 7]), (6, [31, 13]), (8, [15])], []⟩,
  ⟨[63, 63, 63, 63], #[1, 0, 0, 3, 0, 3, 3, 6, 0, 3, 3, 6, 3, 6, 6, 9, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, -3, 3, 0, 0, -3, 6, 3, 3, 0, 6, 3, 3, 0], 0, [-3, 0, 3, 6, 9], [(-3, [55]), (0, [63]), (3, [47, 27, 23, 12, 10, 9, 6, 5, 3]), (6, [31, 14, 13, 11, 7]), (9, [15])], [⟨[12, 55, 63], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]⟩]

def upper : List (WeightedOrbitCertificate) := upperPart00

end Order13LowRanksCell0336.UpperBlock030

end FiniteTopology
