module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_108
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 15, 15, 15, 15, 63, 63]

def facets : List Nat := [65, 66, 68, 72, 129, 130, 132, 136, 273, 274, 276, 280, 289, 290, 292, 296, 529, 530, 532, 536, 545, 546, 548, 552]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨771, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1542, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨3084, ⟨[(4,2), (4,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨262405, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨264204, ⟨[(4,2), (4,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2313, ⟨[(4,0), (4,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨816, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨393222, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨786444, ⟨[(4,2), (4,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨655370, ⟨[(4,1), (4,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨536842, ⟨[(4,0), (4,3), (5,0), (5,1), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨66051, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨12291, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1285, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨133130, ⟨[(4,1), (4,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨14602, ⟨[(4,0), (4,3), (5,0), (5,1), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨168202, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨40970, ⟨[(5,1), (5,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨2101251, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2129930, ⟨[(5,1), (5,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨299276, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨4611, ⟨[(6,0), (6,1), (8,0), (8,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨327685, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨144389, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨405509, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨20485, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4198405, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨36873, ⟨[(5,0), (5,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1188869, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1449989, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1064965, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨5242885, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1081353, ⟨[(5,0), (5,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨173068, ⟨[(4,1), (4,2), (5,1), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨434188, ⟨[(4,1), (4,2), (5,1), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨49164, ⟨[(5,2), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨4227084, ⟨[(5,2), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨41017, ⟨[(5,1), (5,3), (6,0), (6,3), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2129977, ⟨[(5,1), (5,3), (6,0), (6,3), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨85, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨1632, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨41068, ⟨[(5,1), (5,3), (6,2), (6,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1360, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2523148, ⟨[(4,1), (4,2), (5,1), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2130028, ⟨[(5,1), (5,3), (6,2), (6,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨51, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨102, ⟨[(6,1), (6,2), (7,1), (7,2)], [66]⟩⟩,
  .edge ⟨393312, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨204, ⟨[(6,2), (6,3), (7,2), (7,3)], [68]⟩⟩,
  .edge ⟨2448, ⟨[(4,0), (4,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨67593, ⟨[(4,0), (4,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨133228, ⟨[(4,1), (4,3), (6,2), (6,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨3355392, ⟨[(8,4,0), (8,4,1), (8,5,0), (8,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [273]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨50576, ⟨[(4,0), (4,2), (5,2), (5,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨37008, ⟨[(5,0), (5,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨66565, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2233349, ⟨[(4,1), (4,2), (5,0), (5,1), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨39941, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨132192, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨24672, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2113632, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4202592, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨6291552, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1084421, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨44128, ⟨[(4,2), (4,3), (5,1), (5,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2133088, ⟨[(4,2), (4,3), (5,1), (5,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨196709, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨12389, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2101349, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1056869, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨3145829, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨133280, ⟨[(4,1), (4,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨922, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2570, ⟨[(4,1), (4,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨305248, ⟨[(4,2), (4,3), (5,1), (5,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨41120, ⟨[(5,1), (5,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2394208, ⟨[(4,2), (4,3), (5,1), (5,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2197605, ⟨[(4,0), (4,3), (5,1), (5,3), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2130080, ⟨[(5,1), (5,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1345541, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1081541, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨116741, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4294661, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨67781, ⟨[(4,0), (4,3), (6,0), (6,2), (7,2), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨301061, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨37061, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨262480, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨24582, ⟨[(5,1), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨20560, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1738, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨132149, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨24629, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨21450, ⟨[(4,0), (4,1), (5,0), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2113589, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨67728, ⟨[(4,0), (4,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1081488, ⟨[(5,0), (5,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨589833, ⟨[(4,0), (4,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨196656, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨655417, ⟨[(4,1), (4,3), (6,0), (6,3), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨393269, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨153, ⟨[(6,0), (6,3), (7,0), (7,3)], [65]⟩⟩,
  .edge ⟨3264, ⟨[(4,2), (4,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨525504, ⟨[(4,2), (4,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨264384, ⟨[(4,2), (4,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨22976, ⟨[(4,0), (4,3), (5,0), (5,2), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨38336, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨49344, ⟨[(5,2), (5,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨49930, ⟨[(4,0), (4,1), (5,2), (5,3), (6,1), (6,3), (8,0), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131331, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨6710784, ⟨[(8,4,1), (8,4,2), (8,5,1), (8,5,2), (9,4,1), (9,4,2), (9,5,1), (9,5,2)], [274]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨66202, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨170, ⟨[(6,1), (6,3), (7,1), (7,3)], [66]⟩⟩,
  .edge ⟨2720, ⟨[(4,1), (4,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨50698, ⟨[(4,1), (4,2), (5,2), (5,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8392713, ⟨[(5,0), (5,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨131497, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨12457, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2101417, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨25424, ⟨[(4,0), (4,1), (5,1), (5,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨937, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1065040, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨66640, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨27658, ⟨[(4,2), (4,3), (5,1), (5,2), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨132298, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2113738, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨24778, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨10250, ⟨[(6,1), (6,3), (8,1), (8,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨91290, ⟨[(4,0), (4,2), (5,1), (5,2), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨869, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2113542, ⟨[(5,1), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1065116, ⟨[(5,0), (5,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨66716, ⟨[(4,0), (4,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨9222, ⟨[(6,1), (6,2), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1065014, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨66614, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨115770, ⟨[(4,0), (4,2), (5,2), (5,3), (6,1), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1068090, ⟨[(4,2), (4,3), (5,0), (5,2), (6,1), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨3178, ⟨[(4,2), (4,3), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨133318, ⟨[(4,1), (4,3), (6,1), (6,2), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2130118, ⟨[(5,1), (5,3), (6,1), (6,2), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨41158, ⟨[(5,1), (5,3), (6,1), (6,2), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨5242960, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4294736, ⟨[(4,0), (4,3), (5,2), (5,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1345616, ⟨[(4,2), (4,3), (5,0), (5,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨327760, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨8393996, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1708, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨133267, ⟨[(4,1), (4,3), (6,0), (6,1), (7,0), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2130067, ⟨[(5,1), (5,3), (6,0), (6,1), (7,0), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨5242979, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨327779, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨196611, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4294755, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨3145731, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1084496, ⟨[(4,2), (4,3), (5,0), (5,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨132179, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2133075, ⟨[(4,2), (4,3), (5,1), (5,3), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨3161, ⟨[(4,2), (4,3), (6,0), (6,3), (7,0), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨66659, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1084515, ⟨[(4,2), (4,3), (5,0), (5,3), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1081507, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨116835, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4198499, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1056771, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨4229475, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨43365, ⟨[(4,0), (4,3), (5,1), (5,3), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4229381, ⟨[(4,0), (4,3), (5,2), (5,3), (6,0), (6,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨51808, ⟨[(4,1), (4,3), (5,2), (5,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨66149, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1436, ⟨[(4,0), (4,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨8405004, ⟨[(5,2), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨20636, ⟨[(5,0), (5,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨11184640, ⟨[(8,4,1), (8,4,3), (8,5,1), (8,5,3), (9,4,1), (9,4,3), (9,5,1), (9,5,3)], [274]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨8524042, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131482, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2625802, ⟨[(4,0), (4,3), (5,0), (5,1), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨10485770, ⟨[(5,1), (5,3), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2101402, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨524688, ⟨[(4,0), (4,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨8392848, ⟨[(5,0), (5,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨5592320, ⟨[(8,4,0), (8,4,2), (8,5,0), (8,5,2), (9,4,0), (9,4,2), (9,5,0), (9,5,2)], [273]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨12336, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2101296, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4200896, ⟨[(4,0), (4,3), (5,0), (5,2), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨1379, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2113619, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8394176, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨262828, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨549388, ⟨[(4,1), (4,3), (5,1), (5,2), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨24748, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4727308, ⟨[(4,1), (4,3), (5,1), (5,2), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨12582924, ⟨[(5,2), (5,3), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨1056816, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4202668, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨24659, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨25859, ⟨[(4,0), (4,2), (5,1), (5,2), (6,0), (6,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨44115, ⟨[(4,2), (4,3), (5,1), (5,3), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨41107, ⟨[(5,1), (5,3), (6,0), (6,1), (7,0), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨42435, ⟨[(4,0), (4,2), (5,1), (5,3), (6,0), (6,1), (7,2), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1481, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨20579, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4202502, ⟨[(5,1), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1056922, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨50441, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨8471561, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨9437193, ⟨[(5,0), (5,3), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨23561, ⟨[(4,2), (4,3), (5,0), (5,2), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨49258, ⟨[(5,2), (5,3), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨4202549, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8394090, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨525418, ⟨[(4,2), (4,3), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2102624, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨38250, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨36922, ⟨[(5,0), (5,3), (6,1), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨36956, ⟨[(5,0), (5,3), (6,2), (6,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨38490, ⟨[(4,1), (4,2), (5,0), (5,3), (6,1), (6,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1081436, ⟨[(5,0), (5,3), (6,2), (6,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨66134, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨854, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨22796, ⟨[(4,0), (4,3), (5,0), (5,2), (6,2), (6,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2362, ⟨[(4,0), (4,3), (6,1), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨20534, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1067430, ⟨[(4,0), (4,3), (5,0), (5,2), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨49318, ⟨[(5,2), (5,3), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨21254, ⟨[(4,0), (4,1), (5,0), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4200870, ⟨[(4,0), (4,3), (5,0), (5,2), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2103712, ⟨[(4,0), (4,3), (5,0), (5,1), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨264358, ⟨[(4,2), (4,3), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2467, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨14752, ⟨[(4,0), (4,3), (5,0), (5,1), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨43312, ⟨[(4,0), (4,3), (5,1), (5,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1619, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨23190, ⟨[(4,1), (4,3), (5,0), (5,2), (6,1), (6,2), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨50070, ⟨[(4,0), (4,1), (5,2), (5,3), (6,1), (6,2), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1581577, ⟨[(4,1), (4,3), (5,0), (5,1), (6,0), (6,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨66217, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1056937, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨132102, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨262454, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4229430, ⟨[(4,0), (4,3), (5,2), (5,3), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2132272, ⟨[(4,0), (4,3), (5,1), (5,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨131376, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨51510, ⟨[(4,0), (4,3), (5,2), (5,3), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨262739, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4202579, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8394150, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨525478, ⟨[(4,2), (4,3), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨3238, ⟨[(4,2), (4,3), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2102534, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨38310, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,2), (7,1), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨22064, ⟨[(4,1), (4,2), (5,0), (5,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨262858, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1334, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses020 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1084470, ⟨[(4,2), (4,3), (5,0), (5,3), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2132998, ⟨[(4,2), (4,3), (5,1), (5,3), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨39990, ⟨[(4,2), (4,3), (5,0), (5,3), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨23696, ⟨[(4,2), (4,3), (5,0), (5,2), (7,0), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4202698, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨38460, ⟨[(4,1), (4,2), (5,0), (5,3), (6,2), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨589882, ⟨[(4,0), (4,3), (6,1), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨8392762, ⟨[(5,0), (5,3), (6,1), (6,3), (7,0), (7,1)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨4229715, ⟨[(4,1), (4,3), (5,2), (5,3), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨14700, ⟨[(4,0), (4,3), (5,0), (5,1), (6,2), (6,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2707, ⟨[(4,1), (4,3), (6,0), (6,1), (7,0), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨3221, ⟨[(4,2), (4,3), (6,0), (6,2), (7,0), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨13664, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4200810, ⟨[(4,0), (4,3), (5,0), (5,2), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨264298, ⟨[(4,2), (4,3), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨2103562, ⟨[(4,0), (4,3), (5,0), (5,1), (6,1), (6,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨22890, ⟨[(4,0), (4,3), (5,0), (5,2), (6,1), (6,3), (7,1), (7,2)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨37740, ⟨[(4,0), (4,1), (5,0), (5,3), (6,2), (6,3), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩]

def witnesses021 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨39510, ⟨[(4,1), (4,3), (5,0), (5,3), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨131414, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2101334, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨786624, ⟨[(4,2), (4,3), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨4723136, ⟨[(4,0), (4,3), (5,0), (5,2), (7,2), (7,3)], [20, 36, 260, 516]⟩⟩,
  .edge ⟨168390, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,2), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨524998, ⟨[(4,1), (4,3), (6,1), (6,2), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨132268, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2113708, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨12374, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨43350, ⟨[(4,0), (4,3), (5,1), (5,3), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1589, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨537030, ⟨[(4,0), (4,3), (5,0), (5,1), (6,1), (6,2), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2617, ⟨[(4,1), (4,3), (6,0), (6,3), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1059420, ⟨[(4,1), (4,3), (5,0), (5,1), (6,2), (6,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨67676, ⟨[(4,0), (4,3), (6,2), (6,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨1056854, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨67747, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩]

def witnesses022 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨23715, ⟨[(4,2), (4,3), (5,0), (5,2), (6,0), (6,1), (7,1), (7,3)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨2396, ⟨[(4,0), (4,3), (6,2), (6,3), (7,0), (7,2)], [17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528]⟩⟩,
  .edge ⟨13770, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "BAyDAapFAJmBACNHAAkLAAHNAABcAAJJAABaAALPAADeAAXZAASXAAPRAAAKAARVAAAEAABUAAWRAAVVAAAaAADKAABiAAfXAAaVAAAEAAefAAdRAAAKAABUAABsAAjVAAiRAAAaAABiAADKABGNAAnJAABOAApPAABgAA5ZAAyRAAtXAAAKAAvfAAA2AAxbAAAYAACWAA4XAA1fAAA2AA3bAAAYAACWAABiAA_XAA-fAA9bAAAiAAFqAABsABFRABEfABDbAAAiAAFqAABsAABiABcVABJXAAAEABLbAAEIABVJABOPAADIABUfABRZAAA2ABTRAAAaAAHKAACWABXRAAAaABbfABaZAAA2AAFqAAHMABwZABffAAA2ABpXABiRAAAKABoJABlPAADIABnbAAAYAACWAABUABvPABsJAADIABubAAAYAACAAADKAB-JABzPAADIAB9XAB6fAB3bAAAiAB5RAAAKAAISAB8bAAD8AACWAADKACMRACBXAAAKACFfACEdAABGAACwACLPACKbACJpAAFGAAE0AACAAABsAABUAEvNACQLAABcACSJAABOADOPACxZACoRACXVAAAaACZbAAAYACbfAACqACdTAAAAACfjAADYAChdAAAyACjlAAAGACltAAA0ACnrAAAkAADaACqbAAAYACsfAACqACwjACvXAAEUAAHMAAHiADNbAC0VAAEIAC2pAAFGADEjAC5lAAAOAC7dAACuADDTAC-hAAAWADARAAAAADCtAAGSAAFoAAH0ADMRADLhADITAAAAADKdAACuAAH0AADCAAHiAAFqAD8ZADlRADSbAAAYADUTAAAAADWjAADYADkXADjfADaVAAAaADclAAAGADetAAA0ADgdAAAyADirAAAkAADaAACWAACOADnbAAAYAD7XAD6fADrVAAByADvhADuTAAAWAAAMAD5pADydAAAyAD4jAD1lAAAOAD3TAAAqAAAMAADCAAGAAACWAABiAESRAERbAEAVAAAaAECpAAFGAEQfAENXAEKhAEHdAACiAEJTAAAAAAH0AEMjAADYAADCAEPjAADYAACOAABsAAFqAEubAEtXAEWpAAFGAEsfAEfhAEaVAABuAEcdAACiAEeTAAAWAAAMAErjAEiVAAEIAEkdAACuAEqTAEnlAAAOAEptAAGSAAFoAAAMAADCAABsAABiAAFqAG_LAEyJAABaAF0PAFXVAE2XAAHuAE4bAAEIAE6RAAAaAFOdAE9hAABuAE_pAAA8AFNlAFCZAAAyAFEjAAAOAFGfAAG-AFMtAFJTAAACAFLrAAECAABoAAEaAACsAFQhAABuAFWpAFVZAFUTAAACAADsAACwAADwAFzRAFaXAAHIAFupAFddAAA8AFthAFsZAFhbAAAYAFjTAAAAAFljAADYAFnrAAAkAFplAAAGAFrtAAA0AADaAACwAADyAFydAFxfAAG-AAE0AADwAABUAGeVAGFZAF4RAAAaAF6bAAAYAGElAF9hAAAsAGDXAGAfAAByAGCdAAAyAADUAABiAACsAGHRAAAaAGLpAGKdAAA8AACwAGddAGOhAABuAGclAGbXAGSbAACuAGafAGVjAAAOAGXrAAECAGZTAAACAABoAABsAABiAACsAACwAG-RAGzZAGilAAAGAGkdAAAyAGypAGxhAGoTAAAAAGqtAAA0AGsbAAAYAGujAADYAGwrAAAkAADaAADyAADwAG9dAG2pAAA8AG8hAG7fAG6XAACiAADKAABsAADyAACwAABUAIJVAHCbAAEIAICJAHfPAHGXAAIQAHOrAHJZAAAkAHLRAAAaAHNdAAECAAB2AHedAHRRAAAaAHTZAAAyAHVjAAHaAHdlAHYhAAAsAHapAAA8AHcTAAACAABoAABeAAB2AHprAHiZAAAkAHmXAHlfAAH8AACWAHoRAAAaAAHKAIBfAH6XAH5tAHuhAABuAHwRAAAaAHyZAAA0AH0pAAA-AH2jAAHaAH4TAAACAABoAAB6AH8RAAAaAIAZAH_TAAACAADgAAHEAACWAIERAAAaAIIZAIHdAAAyAAB2AAFqAJZJAIyPAIRZAIObAAAYAIQdAAAyAAB2AIpbAIojAIVRAADYAInrAIYpAAEyAIahAAEuAIcdAACuAIefAAEoAImTAIhXAAEmAIjlAAAOAIltAAGSAAFoAABQAAGmAAB0AIxRAIsXAABiAIwfAIvjAADYAAB0AACAAAISAJObAI1ZAAAYAJNXAI6RAI5jAADYAAB0AJMrAI9pAAEyAI_dAACuAJLjAJChAAEuAJKfAJJnAJITAJHvAAFYAAF0AABQAADMAADSAAB0AAGmAADKAJYXAJXdAJSZAAAyAJWRAJVjAADYAAB0AAISAAB2AADKAJlRAJgZAJdbAAAYAJfdAAAyAAB2AJkdAJjbAACuAAFqAACwAABUAQAHALnNAJqLAABcAKqJAJtPAABgAKFXAKCfAJxbAAAiAJzRAAJEAJ1VAAAEAJ3lAAAIAJ5dAABGAJ7tAABIAJ9TAACSAJ_rAAAmAKBjAAAcAADaAKEbAAD8AACWAKRfAKIbAAAiAKORAKLZAAGsAKNTAAG0AADgAKQZAAGsAAHKAKpbAKUdAACuAKWVAAEIAKojAKZRAAIgAKnrAKctAAGSAKeZAAIiAKglAAAOAKmTAKjhAAGyAKlpAAI-AAFoAADgAACcAACOAACWAKsPAABgALEXAKvbAAD8ALDfAKyjAAAcAK0rAAAmALCZALBRAK4dAABGAK6lAAAIAK8VAAAEAK-tAABIALATAACSAADaAAHiAAFqAACWALOfALHbAAAiALNRALMZALLjAAAgAACOAAFqAABiALmRALlZALkbALjjALUVAAEIALWnAAASALYdAACuALavAAFaALiTALhhALgpALfrAABoAACcAAC-AAC8AADgAACOAACWAABsAABiANtLALqPAADeAMuJAMRVALuXAAAEAMKdALxZAAG6ALzbAACuAL1RAAH4AL3fAABGAL5jAAHaAL_nAL8hAAEMAL-lAAAQAADOAMJtAMCvAAFUAMIlAMFTAAACAMHrAAECAAFYAADOAAFuAMMRAAH4AMQZAMPfAAGqAADUAADQAMtXAMURAAG4AMWbAAD8AMcZAMZdAAG6AMbfAAGqAADUAMsnAMfjAAASAMrfAMidAABGAMklAAAIAMmtAABIAMorAAAmAMqTAACSAADaAADSAADMAADKANKXAMxVAAAEANJRAM4dAM1ZAAG2AM3fAABGAABsANIZANHfAM8lAAAIAM-bAAAeANAjAAAcANCrAAAmANEtAABIANGTAACSAADaAADUAACwAABUANsVANXfANOdAABGANWRANVZANSjAAAgANUlAAAoAADOAACwAABiANrdANqlANbbAACuANpRANoZANfvAAEiANhjAAAOANjrAAECANlTAAACANnnAAAQAAFYAABsAABiAADOAADUAADKAOnbANwVAAEIAOOJAOLPAN0dAACuAN2XAAD8AN4fAAAiAOKrAOJTAOIjAN9RAACQAN_tAAGSAOBZAAFiAODlAAAOAOFhAADcAOHpAAGUAAFoAAB0AABQAAB4AONXAAD8AADKAOQXAAD8AOmPAOTfAAAiAOlrAOWdAACuAOkjAOjTAOipAOhRAOgZAOdnAAASAOfhAABoAADyAACwAABUAADwAABQAAB0AACCAADKAPZJAPKPAPJdAPAVAOtRAAFSAOvXAAAEAOxfAABGAOzrAAECAO_lAO2jAAAOAO-tAO5vAAFUAO7TAAACAO9nAAAQAAFYAAB6AACUAPCfAABGAPIXAPFRAABiAPHZAAFWAAISAACAAAB2APSXAPNVAAAEAPRfAPQdAABGAAB2AACWAPYfAPXVAPWdAABGAAB2AADKAACWAPjXAPcVAAAEAPiRAPhdAPgZAAG2AAFqAAB2AABUAPnfAPmdAABGAAB2AP_PAP-VAP9lAP8dAPtjAAAOAP7RAP6ZAPxrAAECAP5tAP0vAAEiAP2TAAACAP4nAAAQAAFYAAB6AAFqAAHMAAB2AACUAACAAACWATULAQDNAABcASPJARIPAQnXAQIRAABiAQKVAAHuAQifAQNZAABsAQPdAAG-AQRhAAC8AQhvAQUbAACWAQWlAAHGAQYpAAC-AQaTAADgAQgnAQdjAACOAQfrAACcAABoAADAAADkAQmZAQldAAG6AAGWAAA2ARHRAQqVAAH4ARCZAQtdAAG6AQvfAABsARBhAQyjAADCAQ0bAAFqARApAQ3TAAAMAQ5rAAFsAQ7lAAHcAQ9nAAFkAQ_vAAFmAAFYAABAAABkARGfARFdAAG-AAGcAAA2AAAKARqVARLRAAH4ARVZARObAAEIARUXARRdAAG6ARTfAAH-AADUAAAKARpXARofARZbAAEIARbpAAH6ARdhAAEMARnnARmvARhjAAHaARjrAAH8ARlTAAACAABoAADkAADAAAA2AAAKASORARzdARuZAAG6ARyXARxfAAHkAAA2AADKASNXASMfAR3bAAHMASLnAR6jAAHiAR8rAAHgASEvAR_TAAAMASBlAAHcASDtAAHeAADaASGTAAAMASIlAAHcASKtAAHeAADaAADMAADUAADKAAGOATTPASyVASTXAAHuASdfASWdAAG-ASYbAACWAScRASbZAAHyAACwAAAKASxpASwZASvRASuhASjbAAEIASlTAAACASnjAAHaASprAAHwASrnAAHsAStvAAHqAAFYAABkAAAKAAA2AABAATSXAS9dAS2fAAG-AS8RAS7ZAS6pAAG8AABAAAA2AABUATRRATQZATPpATOhATDbAAHKATFjAACOATHrAAHEATJTAADgATLlAAHGATNtAAHCAADaAADyAADwAACwAABUAAE6AADIAYiJAVpNAUgPAT9RAT0ZATbVAABUATddAACwATfXAABiAThnAAFkATjfAABsATzhATypATnbAAIwATplAACsATrTAAGyATtjAAIgATvrAAIiATxtAAEaAADaAABAAABkAT2VAABUAT8fAT5XAABiAT7dAADUAAGcAAA2AUfXAUYfAUBVAADKAUDZAABsAUFpAAC-AUHhAAC8AUJdAADUAUXvAUMlAADOAUObAAEYAUWnAURTAAIqAUTjAAEUAUVrAAEWAABoAADAAADkAUaVAADKAUeZAUddAACwAAGWAAA2AAAKAVIbAUtRAUkZAAIwAUmVAABUAUodAACuAUsXAUrfAAIyAAA2AAGcAUvZAAIwAVHXAUypAAI-AVGfAU1VAAEIAU5hAU4TAAGyAADuAVFvAVETAU9dAACuAVDjAVAlAAAOAVCtAAGSAAFoAADmAADuAADkAAA2AAAKAVoZAVhRAVMTAAG0AVgpAVfhAVQVAABUAVSlAACsAVUdAACwAVeXAVdfAVYtAAEaAVajAAIgAVcrAAIiAADaAACWAADgAAHWAAHYAVnTAVmfAVlXAAIeAAAKAACWAADuAADoAXfPAWeVAVtbAAEIAWBXAWAdAVxZAAIAAV_fAV0RAABiAV2rAAECAV4jAAHaAV6pAAC-AV8TAAACAV-hAAC8AABoAAA2AAB2AWHfAWGdAWFRAABqAAAKAAB2AWddAWcZAWbRAWMrAAECAWalAWPTAAACAWRjAAAOAWTnAAFkAWZpAWYhAWXtAAFoAAB6AABkAABAAACUAAAKAAA2AAB2AWydAWpXAWkZAWjTAAHQAABQAWmRAABiAWobAACuAAISAWvfAWuRAWtTAAHSAABQAAAKAWxbAACuAACAAXKXAW1RAABiAW5ZAW4fAABsAAGWAXJbAXIfAXHrAW-hAAC8AXGvAXFjAXETAXDnAAFYAADAAABQAAB0AADkAAB4AAA2AAB2AXOfAXNZAABsAAGcAXebAXdZAXcrAXbRAXaTAXZhAXYjAXXpAABoAABAAAB0AABkAABQAAAKAAB4AAA2AAB2AX_VAXibAAEIAX6XAX5fAXmrAAH8AX4ZAXpTAAACAXrjAAHaAX3RAX2dAX1pAX0tAXzhAXylAAFoAABeAAHWAAB6AAHYAAB2AADmAADoAACWAX-ZAX9TAAACAADgAADoAYhXAYYbAYXRAYEdAACuAYWrAYVjAYUfAYTnAYSTAYLvAAFYAYRZAYQhAYPpAABoAAGaAAGYAADkAABQAADMAADUAAB0AAB4AAGOAYgZAYfdAYeTAYdRAAHAAAGOAABQAAB2AADoAADKAaoPAZrNAZKfAYnbAAEYAY9XAYqjAAEUAY8ZAY7RAYuVAADKAYwdAADQAY6nAYzlAADOAY1tAAFuAY3TAAIqAY5rAAEWAADaAADEAAHiAAFqAZJZAZIRAZBVAADSAZFnAZETAAIqAAI4AZHjAAIoAADEAAAKAAFqAZqbAZNVAAEIAZpZAZkRAZRnAAI2AZXXAZUdAACuAZWjAAEUAADEAZjhAZadAACuAZijAZhpAZgTAZfrAABoAABMAAI4AABAAADEAABkAZoXAZnjAAEUAAHiAAAKAAA2AABKAaFVAZubAAEIAaEfAZxjAAHaAaDdAaCRAaBZAZ2rAAECAZ4TAAACAaAhAZ_pAZ-tAZ9lAAFoAABeAAB6AAGAAADCAAFqAAHiAAB2AABKAaZbAaIdAACuAaYXAaXjAaWZAaVRAaUhAaTpAaSrAaRTAABoAABQAAB4AADwAADyAABUAACwAAB0AAE6AanXAamdAalRAakZAajjAaipAahTAAHAAABQAAGAAAB0AAFqAABUAAB2AAE6AADIAtFBAh4HAdFLAauJAABaAb6NAaxPAADeAbXXAbEZAa1RAAAKAa3fAAA2Aa5VAAESAa7bAAAYAa9rAAAkAa_hAABkAbBTAAAqAbDdAAGQAABqAbWfAbHVAAESAbJbAAAiAbLhAABkAbNrAAAmAbPRAAAKAbRpAABAAbTjAAAcAbVTAACSAABoAABsAbxZAbwRAbbVAAFwAbdfAAA2AbfrAAAkAbhbAAAYAbjjAADYAblTAAAAAbvhAbupAbpvAADkAbrtAAEqAbtnAADAAAFYAAC-AAC8AABiAb5fAb2VAb1RAAFwAABiAb4dAAGeAAIAAABsAb8PAADeAcmXAcPZAcARAAAKAcCfAAA2AcEhAABkAcOVAcNpAcIbAAAYAcKTAAAqAcMdAAGcAADUAAC-AABUAcRRAAAKAclfAcUhAABkAcWpAABAAckVAcjdAcabAAAiAcilAcdTAACSAcfjAAAcAchrAAAmAABoAACsAACwAABUAABsAc8ZAc7RAcqfAAA2Ac6pAc5hAcunAADAAcwvAADkAcyTAAAAAc0bAAAYAc2jAADYAc4rAAAkAAFYAAC8AAC-AABiAdERAdDfAdCVAdBdAAGWAACwAADKAABsAABiAe5JAd6NAdJPAADIAdfXAdMbAAD8AdefAdPVAAE6AdRTAACSAdTpAABAAdVZAAA2AdXhAABkAdZRAAAKAdbrAAAmAddjAAAcAABoAACWAd5TAdiZAAAqAdkRAAAAAd4bAdnpAAFGAdphAAAWAd3rAdsdAAFyAdufAAAiAd2jAdxVAAE2AdzlAAHmAd1tAAHoAAFoAACOAAHEAAHKAADgAd8PAADIAeWXAd_bAAD8AeVfAeCZAAA2AeERAAAKAeUVAeHrAAAmAeJhAABkAeTdAeStAeNTAACSAePjAAAcAeRpAABAAABoAAB6AAB2AAISAACWAegfAeZZAAA2AedRAecjAADYAACOAefrAAAmAAHEAe4rAe3bAekZAAAYAe2VAe1jAeoRAADYAe0dAernAAASAetpAAEyAezlAeytAexTAADaAADgAAFuAADOAADQAACOAADKAACWAACcAgXNAf8PAfdRAfSZAe_XAAAKAfBbAAAYAfDTAAAAAfFjAADYAfHrAAAkAfJVAAGOAfLfAAA2AfPnAfOhAADAAADCAfRvAADkAAFYAfcbAfVVAAGOAfXXAAAKAfZTAAAAAfbdAAD6AAH0AAFqAf3bAfgXAAD8AfiZAAAYAf2rAflpAAEyAfndAAD4Af1TAf0jAfrVAACyAfthAAAWAfvfAAAiAfxlAAH2AfztAAICAAFoAAHiAAAMAAFsAf7TAf6ZAAAqAAFqAAAMAgMZAgFRAgAXAAAKAgCfAAA2AgEjAADYAACOAgLXAgIbAAAYAgKfAAA2AACWAABiAgQXAgPbAAD8AAFqAgWRAgVfAgUTAAAAAADgAABsAABiAhLRAg2ZAgbXAAAKAgdfAAA2AgfbAAAYAg1PAgirAAAkAg0VAgljAADYAgzlAgydAgxhAgqTAAAAAgwtAgtvAADkAgvnAADAAAFYAAB6AADCAAB2AABeAACAAACWAg4XAAAKAhAfAg_dAg8VAAGWAg-jAADYAAB0AACwAhKPAhJbAhEpAAFGAhIVAhHdAAGGAACwAAE0AAFqAABsAhZZAhSXAhPbAAAYAhRTAAAqAAAMAhUfAAA2AhYPAhXbAAAYAAHMAABiAhzPAhybAhxrAhepAAEyAhwjAhhXAAAcAhjfAAAiAhlhAAEuAhvVAhulAhtdAhstAhrTAADaAAAMAAEaAACwAACsAABUAAHiAAFsAAFqAh3XAh2bAAD8AAFqAABiApwNAknLAh8JAABaAjUPAitXAiifAiBVAADKAiDdAADUAiFlAADOAiXtAiIRAAFIAiKbAAB6AiMhAAEwAiOrAAB8AiQTAADgAiSpAAEqAiUZAAFEAiWjAACOAABoAiZTAADgAibbAACWAihnAierAACcAigjAACOAADaAAAQAikVAADKAioZAintAAFEAABIAiqlAADOAisRAAHIAAAoAjTVAiwRAAFwAjIdAjHlAi0bAAB2Ai2rAAB4Ai4hAAEsAi6nAADMAjEtAi9ZAAFEAi_jAABeAjBpAAEqAjDTAABQAABoAjGTAABQAAF8AAAIAjSfAjRZAjMbAAAYAjOTAAAqAjQnAADMAAF4AAG2AABGAAAEAkEVAjtZAjYRAAFwAjadAAGQAjctAAFEAjsfAjrXAjgbAAAYAjiTAAAqAjqnAjlrAAAkAjnhAAE8AjppAAE-AAEEAAFkAABiAABGAkDfAkAXAj_dAjybAAB2Aj0hAAE8Aj2rAAB4Aj4RAAFwAj6TAABQAj8jAAB0Aj-pAAE-AABoAAFWAkCRAAFwAABiAABsAkcZAkHdAAGQAkJtAAFEAkbfAkaRAkNTAAAAAkPbAAAYAkZhAkSlAAEsAkYnAkVjAADYAkXrAAAkAADaAAAQAAEGAAFSAABGAkmdAklRAkkfAkjXAkihAAFCAAEGAAAEAABsAAFSAAFWAnDJAl4PAlXXAlOfAktVAADKAkvZAABsAkxlAADOAkzdAADUAk1RAABiAlHtAk4hAAC8Ak6pAAC-Ak8TAAIKAk-bAAGKAlGnAlFvAlCjAAEmAlErAAEoAABoAAEiAAAQAlNvAlKhAAC8AlMpAAC-AAFoAAEiAlQRAABiAlSlAADOAlWZAlVdAACwAABGAAAoAl3VAlaRAABUAlydAldfAADUAlxlAlgTAAHOAlibAAGEAlknAADMAlwtAlnhAADyAlppAADwAlrZAACwAltjAAE2AlvrAAFyAABoAABIAAAIAl2fAl1ZAABsAAG2AABGAAAEAmgTAmHdAl8bAAGEAl-VAAHOAmAlAAHmAmGfAmFXAmEtAAIKAAGCAAAEAACWAmJVAAHOAmfbAmMlAAHmAmOZAAAYAmeXAmdfAmStAAHoAmcvAmbjAmWRAAAAAmYhAAAWAmapAAFGAAFoAAIsAAFUAABGAAAEAAF6AmqbAmpVAmkdAAGEAmoXAmnfAAGIAABGAADgAAEkAnCdAnBVAnAlAm_tAmwpAADwAmyRAABUAm0hAADyAm2rAAFyAm-XAm9fAm6ZAACwAm8jAAE2AABoAACWAADgAAGCAAF2AAEkAAF6Ao1PAn4ZAn1RAngVAnJbAAAYAnLTAAAAAnNnAADMAnPXAADKAnRfAADSAnTjAADYAnflAnedAndtAncpAnZrAAAkAnbhAAFoAADCAAGAAABIAABGAAAIAn0XAnjTAAAAAnlbAAAYAnndAADQAnptAAFuAnrjAADYAnzfAnynAnvlAADOAnxrAAAkAADaAAF4AABCAAAEAn3TAAAqAAAMAoIRAoHbAoAVAn9fAAGMAn_dAAGGAABGAoCTAAAAAoGfAoFdAADUAAH0AAIEAAFqAoifAofXAoebAoNVAADKAodTAocjAobvAoShAAAWAoUlAADOAoarAoXpAAEyAoZnAAFYAAAQAAFsAAEiAAHiAAAMAAFqAohdAADUAAG2Ao0lAolXAADOAozbAoyVAoxdAowrAovjAouTAottAADaAABIAAAMAAHiAAFsAABGAAAEAAFqAAAoApPZAo4TAAAqAo6bAAAYApOfApNRApMdApLXApAjAADYApKVApJtApIlApHpApGhAAFoAADCAAGAAAF2AAGCAAEkAADgAAF6AAAMAACWApZRApYdApXbApUTAAAAApWVAAGGAAEkAAFqAAFWApvXApufAptdApsVAprbApqTAppjApihAAAWAporApnnApmvAAFYAAFmAAFkAAFsAAHiAAAMAAFqAAFSAAFWAABsAABiAq8JApzLAABaAq7PAqWfAqNXAp4ZAABsAp6RAABiAp8bAAGKAp-rAAEoAqMVAqLdAqKtAqDhAAC8AqFjAAEmAqHTAAIOAqJpAAC-AABoAAB6AAB2AAGmAqPZAABsAqTRAqSjAADYAABmAqVbAAGKAAIMAqiXAqhbAqaRAABiAqcZAAAYAqgrAqfTAAIOAAIcAABYAABSAq6bAq5rAqmZAAAYAqqRAqpjAADYAABmAq4dAq3lAq2VAqvpAAEyAq1TAq0jAqztAADaAABIAABmAAIcAAAEAAAIAABGAABYAABSAABgAtEPAsFLAriXArBRAAHIArZfArEhAAJAArGpAAFAArYdArXVArKZAAJCArWlArVtArOTAADgArQbAACWArSjAACOArUrAACcAABoAAEaAACsAABUAADwArhZArcTAAAqArgdArfVAAJCAABUAABGAAGsArufArtRArmpAAFAArshArpTAAAAArrbAACWAAI6AAI8AAJEAsEpAsDRAsChAsBZAr0TAAAAAr2bAAAYAr4jAADYAsAlAr_VAr-dAr9tAAFoAABIAABGAAAEAAAIAAGsAAI8AAJEAAGwAspbAsSRAsJZAAAYAsRfAsMjAADYAsQVAsPdAAGGAACwAAB0AAGsAsUZAAAYAsofAsnVAsmjAsldAsklAsjrAscpAAEyAsiTAsfhAAAWAshtAADaAAEaAAAMAAFsAACsAACwAAHiAABUAAGsAtDfAs-RAstjAADYAs9dAs8hAsxTAAAAAs7tAs6VAs5ZAs4lAs3pAAFoAAGAAABeAAFqAABQAAB6AADCAAB2AtCZAtBTAAAqAAAMAAFqAABSAABgA4_HA08NAvXLAtwXAtLPAADeAtRJAtOVAAESAtQRAAG4AAAaAtTVAAESAtpZAtoRAtXbAAAeAtZjAAAcAtbrAAIYAtnpAtedAAIaAtglAAIWAtmhAtjTAACSAtltAAIUAADaAAAsAAA4AAAaAtvfAtsbAAAiAtujAAAcAAAuAABsAu2JAuVZAt0PAADeAt-VAt3RAABUAt5dAACwAt7fAAGqAt9hAADyAACiAuURAuBfAAGqAuTpAuShAuFbAAFqAuHjAADCAuJrAAFsAuLdAACwAuNlAACsAuPTAAAMAuRtAAEaAADaAABuAAB-AAAaAuvVAuYPAADeAuudAubfAAGeAutlAustAufjAABeAuhbAAB2AujrAAB4AulRAABUAunhAADyAuppAADwAurTAABQAABoAAA0AACoAAAyAu1fAuyPAADeAu0dAAGeAAAyAAByAu4PAADeAvWVAvBfAvARAu9ZAAGoAu_dAAGeAAAyAABiAvVZAvURAvFrAAGmAvHbAAISAvJjAAB0AvTpAvShAvNTAABQAvPnAAGkAvRvAAGiAAFYAAC8AAC-AABiAABsAAIQAytJAwiPAv_RAv2ZAvdXAABiAvfVAABUAvhfAABsAv1pAvkdAACwAv0hAvnnAAFkAvpTAACQAvrvAAFmAvtlAACsAvvbAAGUAvxjAAFcAvzrAAFiAAFYAABuAAB-Av4VAABUAv6XAABiAv-fAv9dAADUAAAyAAByAwhVAwCXAADKAwIfAwFdAADUAwHZAABsAAAyAwglAwddAwctAwNbAAD6AwPTAACyAwRnAADMAwTrAAD4AwVhAADyAwXpAADwAwZZAACwAwbjAAD2AABoAAFMAwfhAADyAACiAAAGAAAaAxQXAwlbAAD8AxPfAw6VAwppAAE0AwrRAABUAw5lAwuhAADyAw4dAwxTAACSAwzZAACwAw1jAAAcAw3rAAAmAABoAAA8AAAGAw8jAAAcAxOpAxNZAxAlAAEeAxMRAxDrAAAmAxFdAACwAxLhAxItAAEaAxKTAACSAADaAAAsAAAGAAAuAAA4AACWAxqfAxfRAxWZAxVjAAAgAACOAxedAxZVAABUAxdjAxcTAADWAADgAACOAAAyAxlZAxkVAxjTAAGuAADgAAAaAxpVAxorAAAmAAHEAAAaAyYZAyHRAyEpAyBhAxwdAACwAyAjAx_rAx0nAAASAx2VAABUAx4lAACsAx6vAAFaAx-TAx9bAABoAACWAADgAACcAACOAyDdAACwAACiAyGVAABUAAB-AyPpAyMhAyLVAADyAAAaAyOdAACwAACiAyXVAyWlAyThAADyAyVdAACwAAA8AAAGAAAaAysVAyrlAycRAABUAyqtAyprAyodAynbAyihAADyAymjAylTAADaAADgAACOAACWAAAyAACcAAA0AACoAAByA0DPAzYVAy9bAyyXAADKAy0dAAD6Ay8ZAy3RAAJGAy5fAAAiAy7jAAD2AAHiAAAyAzXZAzURAzTdAzCXAADKAzEfAADSAzGjAAD2AzSlAzJTAACyAzLnAADMAzRtAzOrAAD4AzQvAAF0AAFYAAGgAADGAAC2AzWjAAD2AAHiAAFqAzybAzxRAzuZAzdXAAAeAzfdAAD6AztjAzifAAAgAzknAAASAzshAzrpAzqTAzprAABoAAC6AAI0AAA8AABuAAC0AzwdAAD6AAAyAAAaA0CjA0BZA0ARAz_dAz4XAAAcAz6fAAAgAz-pAz9TAAC4AAI0AAB-AAC2AAAaAAFqAAC0A0fXA0GbAAD8A0IjAAAcA0eZA0dRA0cpA0NrAAIYA0bdA0afA0RTAACSA0ZVA0YhA0XlA0WtAAFoAAGgAADGAADCAAC0AACWAAC2AAGAAAHiAAFqA0pfA0oRA0lZA0kjAAAgAACOA0nbAAAiAAFqAABiA07RA06ZA05jA04pA03hA02bA01rA0ynAAASA00TAABoAADgAACcAACWAAC8AAC-AACOAABsAABiA2gLA2fJA1APAADeA18ZA1PXA1ERAAG4A1GbAAD8A1OVA1JfAAGqA1NpA1MdAAEQAADUAACgAAAaA1RfAAGqA17hA16pA1nRA1WnAAIGA1YjAADCA1mVA1llA1cbAAFqA1kdA1fTAAAMA1hrAAFsA1jvAAIIAAFYAADUAADOAADKA15VA14lA1rbAAFqA1tjAADCA1vrAAFsA13dA1yTAAH0A10nAAIGA12vAAIIAAFYAADUAAAGAAAaAACgAACmA2WXA1_RAAG4A2VVA2UdA2TfA2EbAAAiA2GjAAAcA2SlA2JTAACSA2RtA2MhAAEOA2OrAAAmA2QpAAEQAABoAAA0AAAGAACqAAAyAAAaA2efA2dVA2cdA2bhAAEOAACmAAAyAADKAACqAABOA4-JA3nPA3OZA27RA2mXAABiA2ofAABsA2qrAAFiA26hA25pA2ubAAGUA2wTAACQA24VA23dA22lA21tAAFoAAB6AACUAAB2AABQAACMAACaA29fAABsA3DXA3AbAAD8A3CTAACSAAEAA3FrAAFiA3NVA3MhA3LbA3KpAAGUAACMAAFKAACaAAAaA3mbA3RXAAD8A3TfAAAiA3lrA3kVA3ZhA3YdAAD-AAAyA3jlA3idA3htA3gTA3fjAADaAACEAAFQAAA0AAAyAAAsAAByAACIAACGA4JXA3qbAAD8A4IZA3tjAAAcA4HpA34rA3xRAAIYA33VA32lA31TAACSAAEAAAAGAAAaA4GVA4FdA38TAACSA4EhA4DlA4CtA4BRAAFoAAEAAAB6AABeAACEAAB2AAB0AACKAACGA4dfA4cVA4ZZA4YjA4PRAAAgA4XTA4WlA4TrAAAmA4VdAADiAAB4AAAGAADgAACOA4brAAAmAACIAADKA49VA48lA47ZA46rA45bA44hA4tRA4mnAAAUA4spA4rTA4qjAABoAACOAADgAACgA43TA42pA41jA40dA4ztAADaAAFMAADUAACOAACgAADgAACmAACWAACcAACqAADOAADKAABOA8xLA7mNA6NVA5qJA5jfA5gXA5HPAADKA5JbAACAA5LpAAE0A5blA5OrAACCA5QhAADyA5adA5TTAABQA5VRAABUA5XZAACwA5ZjAABeAABoAAA8A5fdA5eRAABUAAAGAAA8A5iRAABUAAAKA5pZA5mRAABUA5odAACwAABGAAA2A6MPA5tXAADKA51fA5wdAADUA50ZA5zRAADSAAAKAAAyA6LlA6KtA6JdA56nAADMA58bAAB2A5-rAAB4A6AjAABeA6IhA6HpA6GZA6FRAAFoAAAKAAA2AABAAABkAABGAABIAAAIAADIA7lXA7CJA69fA6UPA6TRAABiAAAaA6elA6XbAACUA6ZpAAEeA6ddA6cRAACsAAAaAAA8A6odA6hbAAB2A6jZAACwA6njA6mRAAHiAAAGAAAuA68RA6rbAAHMA67hA6ujAADCA66ZA65pA6ytAAEaA60TAAAMA64nA63rAAFsAADaAAAQAAA4AAAuAAAsAAAGA7BZA7AdAACwAABGAAA2A7kPA7dfA7GlAADOA7IdAADUA7cZA7bRA7MtAAFuA7ObAACWA7apA7ZhA7STAADgA7YnA7VrAACcA7XjAACOAADaAAAQAAAsAAA8AAAGAAAyA7jZA7idA7hRAADQAAAaAABGAAA2AADIAAAEA8wJA8vPA8QfA7rZAABsA8HXA7uRAABiA7wpAAC-A8GvA7zhAAC8A8FlA8EVA8DdA8CtA75TAADgA77bAACWA8BnA7-jAACOA8ArAACcAABoAADAAAA0AAAyAAAaAAAGAADkA8PRA8KpAAC-A8OdA8NVAABqAAAEAAAyAAAKA8aXA8ZZA8URAABiA8YdA8XVAAIAAAAaAABGAAA2A8uZA8tpA8sRA8rhA8gbAAFqA8ijAADCA8qlA8pVA8odA8ntAAFoAABIAABGAAAEAAAIAABkAAAKAABAAAA2AABgAABOA_tNA-kJA9PPA9CXA83VAADKA87ZA86RAABiAAAaA89lAADOA9BfA9AhAAC8AAAsAAA2A9IfA9HVA9GRAABUAAAKAAAEA9OVA9NlA9MRAABUAAAKAAAIAAAEA97VA9ydA9rlA9URAABUA9WpAADwA9YZAACwA9qtA9bhAADyA9pXA9obA9nfA9mTA9lvA9kjA9jrAADaAADqAADmAADkAADuAAA2AADoAAAKAAA0A9tZAACwA9xfA9wRAABUAAAGAAA2A96fA93XA92pAAE0AAA8A95RAABUAAAKAABGA-XZA9-dAACwA-WfA-VhA-ClAAEgA-UXA-TpA-GtAAEaA-STA-RRA-QbA-PvA-OjA-NrAABoAAIuAAIsAAFUAAF6AAAGAAEkAAA8AAAEAABuAABGA-jXA-ibA-hRA-gdA-dlAACsA-fTAADsAAEkAAAyAAAaAADoAAAEA_sPA_NfA-yVA-pdAADUA-xZA-sRAADSA-wlA-vXAADKAAAKAAAGAAAyA-0dAADUA_MZA_LXA-4lAADOA_KjA_JRA-8tAAFuA_IbA_HhA_GpA_FvA_ETA_DrAABoAAC6AAI0AAFUAAA8AAAsAAC2AAAGAAC0AAAEAAAyA_ZXA_YZA_RVAADKA_XjA_WdA_VRAADQAAAaAABGAAC0AAA2A_rVA_qlA_pdA_otA_nRA_mZA_hnAADMA_lhA_kpAAFoAABAAABkAAA2AAAKAABIAABGAAAIAAAEAADIBAxJBAwPBAVfA_yZAABsA_8RA_7dA_2VAABqA_6jA_5XAABiAAAEAAB0AAAyBAUVBATXBAApAAC-BASbBARrBAQvBAFhAAC8BAPlBAOTBANdBAMtBALjAADaAACEAAA0AAAyAAEAAAAGAADkAACIAACGAAAKAAAaBAfXBAeZBAddBAahAAC8BAcVAAIAAABuAABGAAA2BAvZBAuVBAtlBAsdBArtBAqhBAppBAoRAAFoAAAKAABAAABkAABIAABGAAAIAAAEAAA2AABgAABOBm8FBUhBBIoHBE3LBB8NBA5JAABOBA7PAABgBBXfBBOXBA_ZAAA2BBBVAAAEBBDlAAAIBBFdAABGBBHtAABIBBJhAABkBBLpAABABBNRAAAKAAFoBBQZAAA2BBSdAABGBBWhBBVVAABuAAIAAAC8BB7ZBByRBBbVAAAaBBdXAAAKBBxpBBgbAACGBBirAACIBBkvAADkBBwhBBnlAAAGBBpTAAEABBrdAAAyBBttAAA0BBvjAACEAADaAAC8AAC-BB0dAAAyBB6VBB3jAAB0BB5XAAAEAABiAABqAABsBDGJBB_PAADIBCffBCUXBCDVAAAEBCFlAAAIBCHdAABGBCJtAABIBCLRAAAKBCNZAAA2BCTnBCQhAABkBCSpAABAAAFoAADMBCWZAAA2BCeVBCZjAAC0BCbdAABGBCdRAAAaAADQAADKBC7VBC6dBCjZAAAyBClXAAAEBC5lBCojAAC0BCqRAAAGBC4tBCtbAAC2BCvhAAAsBCxpAAA8BCzvAAFUBC1TAAI0BC3rAAC6AABoAAFuAADOAADUBDFdBC-ZAAAyBDERBDBlAAAGBDDXAAAKAADKAADSAADUBEcPBDxVBDWZBDLXAAAEBDNbAADoBDPRAAAaBDRdAAAyBDVlBDUTAAEkAADsAACsBDwdBDZfAABGBDbhAABuBDvlBDeXAAAEBDgpAAA8BDutBDjTAAEkBDlRAAAGBDnbAAF6BDpvAAFUBDrjAAIsBDtrAAIuAABoAAEaAAEgAACwBD7dBD0fAABGBD4XBD3RAAAKAABUBD6pAAA8AAE0BEDlBECZBD_fAAA2BEBRAAAGAABUAACwBEbRBEapBEZZBEItAAA0BEYhBELXAAAKBENbAADoBEPfAAA2BERTAADuBETvAADkBEVjAADmBEXrAADqAADaAADyAACwAADwAABUBEqXBElfBEgVAAAEBEilAAAIBEkRAAAKAABUBEnVAAAEBEpRAAAKAABUBE2VBEzZBEylBEvfAAA2BExhAAAsAAC8AADOBE1RAAAaAABiAADKBGDNBE6JAABOBE8PAABgBFcfBFTXBFAZAAA2BFCpAABABFERAAAKBFGhAABkBFSbBFRjBFKlAAAIBFMVAAAEBFOdAABGBFQtAABIAAFoAADCAAFqBFVZAAA2BFbRBFYdAABGBFaVAAAaAAIAAABiBGCZBFnXBFgRAAAKBFmpBFjdAAAyBFlVAAAEAABqAAC-BGBRBGApBFrvAADkBF_hBFulAAAGBFwVAAAaBFydAAAyBF0tAAA0BF-TBF9bBF4nAADABF8jBF7rAABoAACcAACOAACWAADgAAC8AAC-AABiAABsBHdVBGGXAAAEBGqJBGJPAADIBGRfBGMZAAA2BGOdAABGBGQRAAAaAADQBGplBGodBGVZAAAyBGXRAAAGBGntBGmbBGbpAAA8BGdhAAAsBGlTBGgnAAAQBGkrBGjjAADaAACOAACcAADgAACWAAFuAADUAADOBGwfBGtZAAA2BGvdAABGAACwBHaPBHRlBHIdBG1RAAAGBHHbBG4hAAAsBHGjBG7ZAAAuBG9pAAA4BHFtBHETBHBnAAAQBHDrAADaAAFsAAAMAAEaAADCAAHMBHQbBHPZBHMjAAAuBHORAAAGAAHiAACwAAB2BHZbBHYpBHVdAAA8BHXRAAAaAACsAAEeAACUBHcRAAAaAABiBIBJBHgPAADIBIAXBH5fBHklAAAIBHmtAABIBHodAABGBH4nBH3bBH2rBH1jBHuhAABkBHwpAABABHyZAAA2BH0RAAAKAAFoAABeAAB4AAB2AADMBH_dBH8ZAAAyBH-RAAAKAADSAADUAADKBIJfBIEZAAA2BIIRBIHdAABGAACwAABUBINXBIMRAAAKAABUBInPBImbBIlpBIWlBITdAAA8BIVRAAAGAABUBIkrBIjhBIadAAA8BIiTBIhRBIgZBIfjAABoAABeAACwAABUAABQAADyAACCAAE0AACAAADKBMsNBLJLBIsJAABOBKEPBJjXBJQfBIxVAADKBIzlAADOBI1ZAACqBI3rAACcBI5bAACWBI7hAACmBJHRBI-TAADgBJApAACgBJCjAACOBJEdAADUBJGtAAFMAADaBJPnBJKpAACgBJMTAADgBJOjAACOAABoAAAUBJSVAADKBJWZBJVrAACIAAAmBJYjAACOBJiRBJbTAADgBJdlAAAGBJhrBJgdAAB4AADiAAAmAAAgBKDbBJmZAACGBKCjBJppAACKBJ5rBJsVAAB0BJudAAB2BJ4TBJxhAACEBJzlAABeBJ1tAAB6BJ3RAAEAAAFoAACSBKBRBJ8VAAAaBJ-lAAAGBKATAAEAAACSAAIYAAAcAAD8BKeZBKHbAACGBKdXBKcfBKLrAACIBKNVAAByBKZhBKQlAAAsBKSdAAAyBKUtAAA0BKWTAAFQBKYjAACEAADaBKbdAAAyAAD-AAAiAAD8BKyRBKxfBKsXBKrrBKkVAAAaBKmhAACaBKobAAFKBKqpAACMAAGUAAFiBKwbBKvTAAEAAACSAAD8AABsBLIXBLHfBLGrBK3hAACaBK5pAACMBLFbBLETBK9VAABQBK_dAAB2BLBlAACUBLDtAAB6AAFoAACQAAGUAAFiAABsAABiBLLJAABOBMrPBLwZBLXXBLQfAACqBLSVAADKBLUdAAAyBLWhAACmAAEOBLvRBLaVAAAaBLcdAAAyBLefAACqBLubBLtjBLilAAAGBLsTBLltAAA0BLrhBLqrBLppAABoAAEQAAAmAAEOAACSAAAcAAAiAAG4BMeXBMdfBL0hAACmBL2pAACgBMKRBL5VAAAaBL7lAAAGBMJbBMIjBMHrBMAdAADUBMGTBMFnBMEvAAFYAAIIAAIGAAH0AAFsAADCAAFqBMcnBMbjBMOVAADKBMQlAADOBMabBMTdAADUBMZTBMYrBMXvAAFYAAIIAAFsAAAMAAFqAADCAAIGAAGqBMqRBMpbBMiVAAAaBMofBMlpAACgBMndAADUAAEQAAGqAAD8AAG4AADeBSSLBO9JBNoPBNNXBNEfBMzRAABiBM1ZAABsBM3jAACOBM5pAAC-BM7hAAC8BM9bAACWBM_rAACcBNDnBNCTAADgAABoAAASBNGRAABiBNKZBNJbAAFqAAAiBNMjAACOAAAgBNnbBNmjBNRZAAFqBNTRAAHiBNVpAAGABNlrBNYdAAC2BNafAACWBNkTBNdVAAC0BNfhAADCBNhlAADGBNjtAAGgAAFoAACSAAIYAAAcAAD8BOUVBN7bBNsjAAC0BNuZAAFqBNwRAAAaBNydAAC2BN6XBN5fBN2pAAB-BN4TAAI0AAC4AAAgAAAcBN9RAAAaBOBZBOAdAAAyAAD6BOTXBOSdBOFjAAC0BORfBOQnBOJhAABuBOLpAAA8BONTAAI0BOPrAAC6AABoAAASAAAgAAD6AAAeBOwbBOXZAAFqBObRBOajAAHiAAD2BOddAAC2BOvXBOufBOtjBOilAADGBOsTBOrnBOmtAAGgBOqrBOpvAAFYAAF0AAD4AADMAACyAAD2AADSAADKBO8XBO7dBO0ZAAAyBO6RBO5fBO4jAAHiAAD2AAAiAAJGAAD6AADKBRJPBQcXBQDfBPWZBPDVAAByBPFlAACoBPVRBPItAAA0BPKrAACcBPMdAAAyBPObAACWBPUhBPRjAACOBPTTAADgAADaAADyAABUBPoRBPhpBPaVAAAaBPclAAAGBPghBPfdAAA8AACwAADyBPlhBPkdAACiAACwBPnVAAAaAADyBPspBPrVAAB-AABUBPwhBPvdAACiAACwBQCdBPzjAACOBP1rAACcBQBnBQAVBP_lBP-vBP7TAADgBP9bAACWAABoAAFaAACsAABUAAASAACwBQPRBQKZBQHVAAAaBQJrAAHEAAAmBQMVAAAaBQOTAADgAAGuBQZZBQSdAAAyBQYVBQVjAACOBQXTAADgAADWAABUBQbjAACOAAAgBRIbBQffAACWBQ1VBQ0jBQjpAAA4BQlZAAAuBQzlBQoRAAAGBQyrBQxdBQshAAAsBQwtBQvTAADaAACSAAEaAACwAAAmAAEeAAAcBRHpBRGRBQ5lAAAGBRFhBQ8dAAA8BRETBRDZBRCjBRBrAABoAAAmAAAcAACwAACSAADyAABUAAE0AAD8BRtRBRMVAAAaBRsXBRnfBRQlAAAGBRUdBRThAACiAADyBRWtAAFMBRmbBRlTBRknBRjrBRihBRhpBRgZBRfjAABoAAD2AACwAADwAADyAAD4AADMAACyAAD6BRrdBRqZAAAyAABsAADUAADKBR3ZBR2VBR1XBRyfAAByBR0dAAAyAADUAABiAABUBSRXBSQVBSPfBR8pAAB-BSOdBR_hAABuBSNnBSMTBSLvBSKlBSJbBSIjBSHrAAFYAAFiAAFcAAGUAACsAAFmAACQAAFkAACwAABsAABUAABiBT6XBS1JBS0PBSXVAAIQBStfBSaZAABsBScRAABiBSsrBSrbBSqjBShpAAC-BSjhAAC8BSpTBSonBSnvAAFYAAGiAAGkAABQAAB0AAISAAGmBSvRAABiBSzZBSydAAAyAAGeAAGoAADeBTXZBS-VBS5fAAByBS9PBS8dAAAyAAGeAADeBTWPBTBdAAAyBTVfBTElAACoBTGtAAA0BTUjBTTbBTSrBTRRBTQhBTPpBTOTAABoAABQAADwAADyAABUAAB4AAB2AABeAAGeAADeBT5PBTwVBTbRAAAaBTvfBTepAAB-BTghAABuBTubBTtjBTsrBTrdBTqlBTpTBTotAADaAAEaAAAMAACsAACwAAFsAADCAAFqAAGqBT4RBT3dBT2fBT1hAACiAADyAAGqAACwAABUAADeBUgPBUbJBUaVBUFZBUAfAABsBUEbBUDjAAAuAAAcAAAiBUHRAAAaBUZbBUYjBUXrBUMpAAA4BUWdBUVlBUQhAAAsBUUTBUTtAADaAAIUAACSAAIWAAIaAAIYAAAcAAAeAAESBUfVBUeRAAAaAAG4AAESAADeBfvHBX4NBWtJBUmPAABgBVmLBVDbBUqfAABSBUwRBUtZAAFqBUvTAAAMAAAqBVCjBUzdAAB2BU1hAADCBVBTBU4tAAB6BU6VAABQBU8ZAAFqBU-lAABeBVApAAGAAAFoAAAAAADYBVbRBVaZBVHfAAGsBVJVAABUBVLjAAHiBVNdAACwBVPlAACsBVRrAAFsBVZpBVUTAAAMBVYhBVXtAAEaAADaAAAWAAEyAAAYBVlZBVefAAGsBVkjBVhVAAB0BVjdAACwAAGGAADYAAAYBWKXBV_fBVqpAAGwBVsRAAJEBVuhAAI8BVwZAAGsBV-TBV9bBV8jBV1lAAAIBV3VAAAEBV5dAABGBV7tAABIAAFoAADYAAAYAAAABWBRAAJEBWJpBWEhAAI8BWITBWHbAAI6AACWAAAAAAFABWsRBWVfBWOZAAGsBWUTBWRdAABGBWTVAABUAAJCAAAqBWrhBWqpBWZdAADwBWbVAABUBWpZBWelAACsBWgtAAEaBWoTBWnbBWmjBWlrAABoAACcAACOAACWAADgAAJCAAFAAAJAAAHIBX3LBWwPAABgBXWfBXLXBW0bAABSBW2rAABYBXKZBXHRBW6dAABGBW8lAAAIBW-VAAAEBXGpBXBTAAIcBXDjAABmBXFtAABIAADaAAEyBXJjAABmAADYAAAYBXNbAABSBXVRBXUZBXRrAABYBXTTAAIcAAIOAAAYAABiBXgXBXfZBXcRBXbbAAIMAAGKBXejAABmAADYAABsBX2ZBX1RBX0bBXzrBXmVAAGmBXodAAB2BXqtAAB6BXyhBXxjBXwTBXvpAABoAAC-AAIOAAEmAAC8AAEoAAGKAABiAABsAABaBdCLBanJBY2PBYdZBYURBX_XAABiBYBfAABsBYDdAAFWBYFVAAFSBYHbAAFqBYJTAAAMBYLjAAHiBYThBYOrAAFsBYQnAAFkBYSvAAFmAAFYAAAWBYWdAAFWBYYbAAFqBYcTBYbVAAEkAAGGAAAABY1TBY0bBYhfAACWBYjRAAAMBYldAAF6BYnXAADgBYzjBYqVAAEkBYstAAGCBYulAAF2BYwpAAGABYyhAADCAAFoAADYAAAYAAAqBZ0ZBZlRBZMfBY7lAAAoBZLXBY-bAAFqBZAVAAAEBZCdAABGBZErAAFsBZGjAAHiBZITAAAMBZKtAABIAADaAADOBZQXBZPdAAG2AADUBZSbAAFqBZkVBZVTAAAMBZXjAAHiBZZvAAEiBZjhBZilBZdrAAFsBZhpBZgnAAAQAAFYAAEyAADOAAAWAADKBZnbAAFqBZvVBZuTBZrfAAIEBZtdAAH0AADUAAAABZzfBZydAABGAAGGAAGMBZ4RBZ3TAAAMAAAqBaOVBZ7XAAAEBaNTBaMbBaLdBaKtBaJjBaCfAABCBaEnAAF4BaIlBaHrAADaAAAkAADOAADYAAFuAADQAAAYAAAABambBalTBaknBajXBaifBahjBaWlAAAIBaYdAABGBaatAABIBacpAAGABagrBafhAADCAAFoAAAkAADYAADSAADKAADMAAAAAAAYBbzPBbMTBbDbBasdAAF6BauVAAEkBawlAAF2BaytAAGCBbCpBbBRBbAhBa_rBa4XAADgBa6fAACWBa-ZBa9jAABoAAE2AACwAAFyAADyAABUAADwBbFVAAEkBbLdBbIXAADgBbKfAABGAAGIAAGEBbmdBblVBbQbAAF6BbklBbjZBbUXAAAEBbWfAABGBbitBbZvAAFUBbbjAAIsBbhRBbghBbfpAAFoAAFGAAAWAAAAAAHoAAAYAAHmAAHOBbybBbxVBbwlBbrfAACWBbtXAAAEBbvtAAGCAAIKAAHmAAHOAAGEBcVXBb2VAAAEBcURBb9dBb6fAABGBb8ZAAG2AABsBcTfBcAlAAAIBcSTBcRbBcQnBcFtAABIBcPhBcOpBcNZBcMjBcLrAABoAAFyAAE2AACwAADwAADyAADMAAGEAAHOAADUAABUBcffBceRBcdlBcaZAAAoBccdAABGAACwAADOAABiBdBVBdAZBc_lBc-dBc9RBcstBcnvAAEiBcrhBcqpAAFoAAC-AAC8Bc8hBc7pBc6TBc5bBcynAAAQBc0vAAEiBc4jBc3rAABoAAEoAAEmAAGKAAIKAAC-AAC8AABiAADUAADOAABsAADKBfuJBeXPBdoVBdRZBdIdAAFWBdKRAAFSBdMfAABsBdOXAAAEBdQhAAEGAAFCBdndBdmtBdVfAABGBdXRAAFSBdlTBdkbBdbhAAEGBdjlBdenAAAQBdijBdhrAADaAAAkAADYAAEsAAAYAAAAAAFEAAGQBeAZBdrfAABsBdvXBduRAABiAAFwBdxdAAFWBd_bBd-hBd9rBd8RBd7TBd6jBd5pAABoAAE-AAB0AABQAAFwAAB4AAE8AAB2BeWRBeVdBeUtBeFfAABGBeHXAABiBeTbBeSTBeLnAAFkBeRrBeQhBePpAAEEAAE-AAE8AAAkAAAqAAAYAAFEAAGQAAFwBe_XBeaVAAAEBe-RBendBeefAABGBegZAAG2BembBelTBeknAAF4AADMAAAqAAAYBeplAAAIBe9bBe8rBe7hBe6nBextBewTAAF8AABQBe5ZBe4jBe3pBe2TAABoAABQAAEqAABeAAFEAADMAAEsAAB4AAB2AAFwBfLfBfKVBfHZBfGlBfFRAAAoAAHIAADOBfJtAABIAAFEAADKBftVBfsdBfrlBfatBfZTBfYbBfTnAAAQBfXrBfWjAADaAACOAACcAACWAADgBfqRBfpbBfohBfnrBfmTBflpBfkZBfjjAABoAACOAAFEAAEqAADgAAB8AAEwAAB6AAFIAADOAADUAADKAABaBkjLBiwJBhTNBggRBgTZBf6PBf3XAABiBf5bAAFqAAD8Bf8bAAFqBf-rAAFsBgSpBgBjAAHiBgRXBgQfBgPhBgGVAABUBgIlAACsBgKdAACwBgMtAAEaBgOTAAAMAADaAAEuAAAiAAAcAAEyBgbXBgafBgXPAABiBgZbAAHMAAAYAAA2BgfbBgeTAAAMAAAqAAAYBg2ZBg1XBgufBglPAABsBgnbAAFqBgtpBgqVAAE0BgsdAACwAAGGAAFGBgwdAACwBg0VBgzjAAB0AADYAAGWAAAKBhSXBhRfBhQbBg7PAACWBhPrBg-VAACABhOjBhBlAABeBhDdAAB2BhFhAADCBhNTBhItAAB6BhMvBhLnAAFYAADAAADkAAAAAADYAAAkAAAYAAA2AAAKBhvPBhgZBhdXBhYRAABiBhafAABsBhcTAADgAAAABhfbAAFqAAD8BhoRBhjXAABiBhnbBhmfAACWAAA2AAAYBhuXBhtfBhsjAACOAADYAAA2AAAKBiPRBh2bBhzTAAAMBh1ZAAFqAAAqBiOXBiNZBh6rAAFsBiMpBiLdBh-TAAAMBiAjAAHiBiKVBiJhBiIfBiHlBiGtAAFoAAICAAH2AAAiAAAWAACyAAD4AAEyAAAYAAD8BibZBiSbAAFqBiaVBiZXBiYTBiXdAAH0AAD6AAAAAAAKAAGOBivXBiubBitTBisjBirrBiqVBipfBimnBilvAAFYAADkBiohAADCAADAAAA2AAGOAAAkAADYAAAAAAAYAAAKBjwNBjvPBjWXBjNfBi2rAACcBi4bAACWBjMZBi7VAADKBi9jAACOBjLRBjAdAADQBjKnBjJpBjElAADOBjGtAAFuBjITAADgAADaAAEyAAASAADYAAAYBjVZBjSRBjRrAAHEAAAmBjUjAACOAADYAAA2BjubBjZfAACWBjtZBjsRBjdVAAISBjrrBjqhBjhdAAB2BjjtAAB6BjpTBjojBjnpAABoAABAAAAcAACSAABkAAAmAAAKAAA2AAD8AADIBkiPBkNXBj0TAADgBkMZBkLRBj4bAAHKBkKpBkJhBj8rAAHEBkIdBkHfBkAjAACOBkGVBkFlBkEtAAFoAAHoAAHmAAE2AAAiAAFyAAAWAAFGAAAAAAAqBkhbBkQfAACWBkgVBkfTBkepBkdZBkchBkbRBkarBkZjAABoAAAcAAAmAAAKAABkAAA2AABAAACSAAE6AAD8AADIBm7JBlwNBlvPBlGXBkxZBkqRAABiBksfAABsBkuVAADKBkwdAACwAAGWBkzRAABiBlFfBk2pAAC-Bk4hAAC8BlEnBlDvBlCTBlBbBlAjBk_rAAFYAAAkAADYAAAYAAAAAADkAADAAAA2BleZBldRBlKfAABsBlchBlbpBlOVAABUBlQdAACwBlabBlTlAACsBlZTBlYjBlXrAABoAAAmAAAcAACSAAAiAABAAABkAAAKBluRBltfBlshBljVAABUBllpAAC-BlrbBlqTBlpdAADUAAGcAAAqAAAYAABkAAA2AAAKAADeBm6PBmVXBl8ZBl1fAABsBl5VBl4dAAIAAAGeBl7RAABiAAFwBl-RAABiBmUVBmTfBmSrBmRbBmQjBmPTBmGhAAC8BmIpAAC-BmOvBmNtBmMnAAFYAADAAAEqAADkAAAAAADYAAAYAAAkAAA2AAFwBmpZBmYfAABsBmoVBmnbBmmhBmlrBmkRBmjpBmijBmhTAABoAACSAAAcAABAAAAKAAAmAABkAAAiAAESBm5RBm4fBm3VBm2bBm1rBm0hBmzTBmydAABqAAGQAAAqAABkAAAkAAAYAAESAAA2AAAKAADeAABaB4ABBxnHBuULBpHJBnCPAADIBoANBnnVBnUbBnHXAAE6BnJdAAB2BnLRAABUBnNZAAFqBnPjAAB0BnRpAAGABnTTAABQAAHABnmdBnXXAAE6BnZjAAB0BnbZAACwBndRAABUBnfhAADyBnhpAADwBnjrAAB4BnlTAABQAABoAACuBn_bBnqfAABKBn-jBntdAAB2BnvRAAHiBnxZAAFqBn9rBn8TBn1hAADCBn3pAAGABn5tAAB6Bn7lAABeAAFoAAACAAECAAHaAAEIBoifBoDbAABKBohVBoGZAAA2BoMRBoJXAAAKBoLjAAHiAAEUBognBobXBoQhAABkBoadBoTjAADEBoVpAABABoXTAAI4BoZrAABMAABoAACuBofdBoejAADEAAEUAACuAAI2AAEIBpGbBoxXBomZAAFqBooRAAAKBowVBotnBosjAADEAAIoBovTAAI4AAIqAADSBpFjBo0ZAAFqBo2RAAHiBpEVBpDdBo6nAADEBpClBpBtBpATBo_rAADaAAEWAAIqAAFuAADOAADQAADKAAEUAAEYBsBNBqMPBptVBpMXAADKBpWbBpPZAADoBpRdAAB2BpTTAABQBpVRAAGOAAHABpYRAAGOBpsdBpbrAAB4BpdjAAB0BpffAADUBphnAADMBpjTAABQBprvBpmZAADkBpohAAGYBpqpAAGaAABoAAFYAACuBqLbBp0XBpxZAADoBpzTAADgAAACBp2fAACWBqKrBp5ZAADoBqJTBqIjBp9RAADmBp_dAAB2BqBpAAHYBqDtAAB6BqFhAAHWBqHlAABeAAFoAAHaAAACAAH8AAEIBrOVBq7dBqkXBqhfBqSbAAB2BqUZAAA2BqWrAAB4BqYRAAAKBqaTAABQBqchAABkBqejAAB0BqgpAABAAABoBqjZAAGcAABsBq6RBq3ZBqobAAB2BqqfAAA2BqsrAAB4Bq2hBqvvAADkBqxjAAB0BqzTAABQBq1nAADAAAFYAAC8Bq5fAAGWAABsAABiBrFXBrAfBq_bAACAAACuBrCRAAAKBrETAABQAAHSBrLZBrKRBrJbAAISAACuAABiBrNTAABQAAHQBsAbBrtXBrofBrTdAAB2BrVZAAA2BrXRAAAKBrnrBralAACUBrmTBrljBrknBrfpAABABrhhAABkBrjtAAB6AAFoAAFkAAAOAAACAAECBrqdAAB2BrsRAAAKAABqBrvdAAB2Br_ZBryfAAA2Br-RBr9rBr8jBr7pBr6TBr5hAABoAAC8AAACAAC-AAHaAAECAABiAAIAAAEIBtLPBskbBsFZAADoBsNRBsITAADuBsKfAACWBsMXAAAKAAIeBsjTBsQpAAHYBsShAAHWBsiVBshlBsgdBsXXAADgBsZfAACWBsftBsejBsdrAADaAAIiAAIgAAEaAACwAACsAABUAAG0BtARBs_ZBsoXAAAKBs-pBsrfAAA2Bs9VBs6hBsvvAADkBsxTAADuBs5dBs0jAADmBs4lBs3tAAFoAAGSAAAOAACuBs8TAADuAAGyAAEIAAI-AAIwBtKZBtJVBtIdBtFXAAGcBtHfAAA2AAIyAACuAABUAAIwBtvRBtOXAAAKBtWfBtVVBtSZAAA2BtUdAAGWAACwAADKBtuVBttZBtspBtrhBtqdBtdvAADkBtplBtobBthnAADABtnTBtmjBtlrAABoAAEWAAEUAAIqAAEYAADOAADUAAC8AAC-AABsAADKBt5ZBt4VBtzfAAA2Bt3XBt2dAAGcAADUAABiAABUBuTVBuSdBuRXBuQnBuPfBuAhAABkBuCpAABABuObBuNlBuMTBuLjBuKrBuJtAADaAAEaAAIiAAIgAAGyAACsAAIwAABsAAFkAABiAACwAABUBxmNBvbJBuYPAADIBu6VBubXAAE6BuxdBueRAABUBugZAACwBuipAADwBukhAADyBuwbBuvjBuurButTBuslBurtAADaAAHCAAHGAADgAAHEAACOAAHKBu5fBu0RAABUBu2ZAAA2Bu4pAABAAAG8AAG-BvaXBvRfBu-pAABABvAZAAA2BvCRAAAKBvEhAABkBvQbBvPTBvOjBvNrBvMnBvLvAAFYAAHqAAHsAAHwAAHaAAACAAEIBvZdBvYbBvVRAAAKBvXZAACwAAHyAACWAAG-AAHuBwjPBwCVBvfRAAGOBv7dBviXAADKBvkfAADUBv6bBvnnAADMBv5jBv4rBvxvBvwTBvvlBvutAADaAAHeAAHcAAAMBv3TBv2lBv1tAADaAAHeAAHcAAAMAAHgAAHiAAHMBwBZBv-XAADKBwAfAAA2AAHkAAG6BwiRBwZZBwGXAAAKBwIfAAA2BwYbBwXpBwWhBwNnAADABwPvAADkBwVjBwUrBwTTAABoAAACAAH8AAHaAAEMAAH6AAEIBwhbBwcXAAAKBwgdBwffAADUAAH-AAG6AAEIAAH4BxFXBwmRAAAKBxEVBwtZBwqfAAA2BwsdAAGcAAG-BxDdBxCfBwxhAABkBxBjBxAbBw1pAABABw_TBw-rBw9lBw8nBw7vAAFYAAFmAAFkAAHcAAFsAAAMAAFqAADCAABsAAG6AAH4BxlRBxkVBxNfBxKZAAA2BxMdAAGWAAG6BxjZBxidBxhhBxSvAADkBxgbBxflBxepBxdTBxYnAADABxcjBxbrAABoAACcAACOAADgAAC-AAHGAACWAAC8AAG-AABsAAHuAABiAABcB2BNBz8LBzDbBySJByJXByGfBxvPAACWBxxVAACABxzlAACUBx1dAAB2ByFjBx4RAAHMBx6ZAAFqByErBx9tAAB6ByDvByCTByBnAAFYAAAQAAACAAEiAAECAAAOByIdAAB2AABGByRVByMRAABUByOdAAB2ByQZAAFqAAG2AAAEByiPBybXByWfAACWByYVAADKByadAAB2AABGByhVByefAACWBygdAAB2AABGAAAEBykdAAB2ByuVBytfByoXAACABysRByrZAAISAAFWAABiAABGBzCRBzBXBzAfBy_rBy0lAACUBy-jBy3tAAB6By9vBy8TBy7nAAFYAAAQAAACAAFUAAAOAAECAABGAAAEAAFSBz7VBzeJBzdXBzIPAADKBzcfBzLrAACCBzbdBzOjAAB0BzQTAABQBzSpAADwBzURAABUBzWZAACwBzanBzZhAADyAABoAAASAACuAAAiAAD8BziPBzhXAADKAAD8Bz6dBz5XBz4fBznrAAB4BzpTAABQBzrjAAB0Bz3RBz2tBz1ZBz0lBzzhBzypAAFoAAGUAADcAAAOAAFiAAGSAACQAAAiAAD8AACuAAEIB2APB09JB0iXB0BVAADKB0XfB0EdAADUB0GlAADOB0WbB0JRAABiB0LZAABsB0VvB0UjB0TrB0STB0RnAAFYAAAQAAACAAECAAAOAAEiAACuB0hdB0aRAABiB0cZAACwB0gjB0flAADOAAAoAAAgAABGB08VB0lRAABUB03dB0oZAACwB0qfAADUB02lB01bB00jB0zrB0ytB0xTAADaAACSAABIAAAmAAAcAAAeAAAIB07ZB06fAABsAABGAAG2AAAEB1bVB1AXAADKB1aRB1ZbB1UZB1FnAADMB1TjB1IfAADSB1SdB1RlB1QtB1PrB1OTAADaAACSAAAmAABIAAAIAABGAAASB1YdB1XfAADUAAGqAAG6AAD8AAG4B1_XB1kdB1jRB1gZAADQB1ifAADUAAGqAAH4B1-ZB19bB18RB17fB16jB11nB1stAAFuB10vB1vlAADOB1zTB1yrAAFYAAECAAACAAFUB15hB14lAADOAAAQAAEMAAHaAABGAAH4AACuAAG6AAAEAADeB3_LB3AJB2_PB2oXB2ffB2IRAABiB2KZAABsB2MbAACWB2OjAACOB2eVB2dnB2cdB2bvB2UTAADgB2WhAAC8B2YpAAC-B2arAACcAABoAAFaAACuAAASAAEIB2nbB2iRAABiB2kZAAFqB2mjAACOAAAgAAAiB2-bB2rfAACWB29jB28rB2vZAAFqB2xRAAHiB27dB26lB25VB24tB23TAADaAACSAABIAAAEAAAIAABGAAAmAAAcAAD8AABgB3-PB3nXB3cfB3FbAACWB3bdB3aVB3JjAACOB3ZRB3MrAACcB3YtB3XZB3WlB3RTAADgB3VhB3UpAAFoAAI-AAGyAAAOAAIiAAGSAAIgAAEIAACuB3mbB3hRB3gZAAHKAAGsB3lZB3kTAADgAAG0AAGsAAAiB3rfB3qbAACWAAD8B39bB38RB37VB36lB35dB34tB33TB32rB31jAADaAAAcAAAmAACSAABIAABGAAAIAAAEAAJEAAAiAABgAABcB_aHB85NB6qLB5hVB4SJB4HRAABUB4NZB4KdAACwB4MbAAFqAACuB4RbB4QdAAB2AAAyAAAYB46PB4fbB4WXAADKB4YdAAB2B4eZB4bRAAISB4djAAB0AADYAAAyB45ZB4iXAADKB42RB4lrAAGmB41pB40dB4pjAAB0B4zhB4sfAADSB4unAADMB4wTAABQB4yvAAF0AAFYAAEuAACuAAEyB44jAAB0AADYAAAYB5cZB5FbB4-RAAISB5EXB5BfAACAB5DjAAB0AADYAABiB5HjAAB0B5bRB5KrAAGmB5apB5ZhB5YdB5XfB5QTAABQB5WXB5VlB5UtAAFoAAGSAAAOAAEmAAEoAACuAAEuAAEyAADYB5gbB5fdAAB2AAAyAAAYB6pbB5qJB5pRB5mZAAFqB5odAAB2AAAyAAAaB6OPB6FrB5ufAACWB52XB51RB5yZAAHEB50TAADgAAACAAAaB54tAAB6B6EhB6DRB6CZB6BpB6AjB5_TAABoAAACAAHaAAA-AAA0AAAaAABuB6NZB6KXB6JRAAHKAAAaB6MfAACWAAH8AAAkB6oXB6hrB6SdAAB2B6gRB6fZB6ejB6XlAABeB6dhB6cpB6bTAABoAAACAAA8AAAsAAHaAAAyAAAaB6nZB6mRB6ldAAB2AAECAAAaAAAkAAIQAAEIB84JB73PB7OVB6vRAABUB67ZB6ydAACwB66pB61hAADyB63fAABsB65XAADKAACiAAA8B7NlB7MdB6_pAADwB7BhAADyB7LTB7KtB7JbB7IjB7HrAADaAAAkAADYAAAYAAA0AAAAAAAyAAAGB7oZB7nRB7kpB7TdAACwB7jhB7WlAACsB7YXAABiB7ibB7bfAABsB7hjB7grB7fTAABoAAACAAECAAAOAACuAABuB7mdAACwAAA8AAAaB72RB71bB7slAACsB70hB7vXAABiB7zfB7ydAADUAAAyAAByAAAsAAAYAAAaB8VVB76RAABUB8UXB8BpB7-dAADwB8AfAAE0AAG-B8TdB8EhAADyB8GZAACwB8SbB8RTB8QjB8PrB8OlB8NtAADaAAA0AAAGAAAkAADYAAAAAAAYAAA8AAHIB83XB82bB81RB8idB8hhB8cpAADwB8eZAACwB8gTAADsAAACAABuB80hB8zpB8mlAACsB8yZB8xjB8wfB8rtAAEaB8vTB8urAABoAAECAAACAAG-AAAOAAAyAAA8AABuAAAaAAEIAAHuAABaB_ZLB_YJB-dPB9wZB9bRB9AbAAFqB9CXAABiB9apB9FfAABsB9ThB9IjAADCB9SVB9RdB9MTAAAMB9QlB9PtAAFoAAGSAAAOAACuAAEIB9ZVB9YdB9XTAAAMAAAWAACiAABuAAFGB9dbAAFqB9vVB9upB9hfAABsB9lXB9kjAACOAADYB9phB9ojAADCAADYB9tdB9sTAAH0AAAAAACiAAFGAAAaB-IRB-HbB90XAABiB92fAACWB-GVB-DhB96pAAGAB-CdB99jAADCB-BlB-ATAAAMAAAqAAAOAAAyB-FTAAAMAAAWAAByAAAYB-cbB-bTB-ajB-NXAACOB-PfAACWB-ZVB-YlB-XtB-WdB-VrAADaAAAkAAAyAAA0AAAGAAAaAADYAAAAAAAYB-7ZB-gbAAFqB-6VB-5pB-sjB-lRAAHiB-nhAADCB-rTB-qdAAH0AACuAAAAB-4lB-3dB-wTAAH0B-2hB-1RB-0tAAFoAAGSAAAAAAAWAACuAAAOAAFGAAEIB_FRB_EbB_DfB_AjAAHiB_CXAAHMAAEUAACqAAAYB_XVB_WbB_VfB_UTB_TjB_SdB_RlB_QtB_PrAADaAAAkAAA0AAAGAAAyAADYAAAAAACqAAAYAAAaAABOAABcCBELCAjNCAOVB_7ZB_uJB_hRAABUB_tXB_qfB_lPAABsB_nbAACAB_ppAAE0AAFGB_sdAACwAABGAAAKB_6PB_xXAADKB_1fB_0bAACWAAD8B_5bB_4RAAISAAAKAAAiAADICANfCAEXB__PAADKCADJCACbAACAAAAYAADICAMRCAHJAABUCALPCAKbAACWAAAYAADIAAAKAAA2CAiXCAhbCAYJCAXRCAUfAAHMCAWZAAFqAAA2AAAaCAgPCAbfAACWCAfZCAeRAAHKAAAaAAA2AADIAAEIAAAECBDJCBCPCAzZCAuXCApRAABiCArfAABsCAtbAAFqAAAiCAwfAABsCAybAAFqAAAiCA7RCA2XAABiCA6fCA5bAACWAAAYAAA2CBBXCBAfCA_bAACWAAAYAAA2AAAKAABgAABOCBiNCBhJCBgPCBVZCBOXCBLVAADKCBNRAABiAAAaCBUVCBRfAABsCBTRAABUAAAKAAAECBbXCBYRAABiCBaVAADKAAAaCBfRCBeVAABUAAAEAAAKAADeAABaAABc"⟩

def fixedEdgeWeights : List (List Nat) := [[17, 34, 36, 40, 258, 260, 264, 272, 514, 516, 520, 528], [18, 34, 258, 514], [20, 36, 260, 516], [65], [66], [68]]


end FiniteTopology.R865TenTargetReplay.SplitMixed025_108
