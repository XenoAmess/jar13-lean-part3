module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_113
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [960, 960, 1008, 1008, 960, 448, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 84, 88, 100, 104, 129, 130, 148, 152, 164, 168, 257, 258, 276, 280, 292, 296, 513, 514, 532, 536]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨195, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨390, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨12480, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨325, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨12614, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨20800, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨20485, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨811013, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨24960, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1597440, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2646016, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨3900, ⟨[(2,4,6), (3,4,6), (2,5,6), (3,5,6), (2,4,7), (3,4,7), (2,5,7), (3,5,7)], [84]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1310930, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1310725, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1572882, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨1311296, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1310922, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨3408098, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨3409984, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1311808, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1311040, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨786624, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨69637, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨36869, ⟨[(2,4), (3,4), (0,6), (2,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨135181, ⟨[(2,4), (3,4), (0,6), (2,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨1585157, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨798720, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1343714, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1345600, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨860165, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨69858, ⟨[(2,5), (3,5), (1,6), (3,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨21568, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨20682, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨21056, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨71744, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1646592, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1331200, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨2359301, ⟨[(2,4), (3,4), (0,6), (2,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨3670050, ⟨[(2,4), (3,4), (1,6), (3,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨3672192, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1573504, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1574016, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1572874, ⟨[(2,4), (3,4), (1,6), (3,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨1573248, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨59520, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨57378, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨25728, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨24586, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [66]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨25216, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨24594, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨20690, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1335488, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨786435, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨2621446, ⟨[(2,4), (3,4), (1,6), (2,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨3407905, ⟨[(2,4), (3,4), (0,6), (3,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1310729, ⟨[(2,4), (3,4), (0,6), (3,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨2123904, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨2121953, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨24777, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨2119744, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨2117665, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨20489, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨73734, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨40966, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨139278, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1323014, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1607808, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1605857, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1573065, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨53281, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨1380352, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨75904, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨73953, ⟨[(2,5), (3,5), (0,6), (3,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨2379776, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨3670241, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨2359305, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1310737, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨20497, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨24785, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨1573073, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨2384064, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1593536, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1347584, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨249600, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,8), (3,4,8), (2,5,8), (3,5,8)], [148]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1445896, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1593347, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1450184, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1351872, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1384640, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1312840, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2232518, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨37062, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨69830, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨2099334, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨1158, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨646, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨2190, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨2125, ⟨[(2,4), (3,4), (0,6), (2,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨581, ⟨[(2,4), (3,4), (0,6), (2,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨1093, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨2236613, ⟨[(2,4), (3,4), (0,6), (2,6), (0,7), (1,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨41157, ⟨[(2,4), (3,4), (0,6), (2,6), (0,7), (1,7), (1,8), (3,8)], [65]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨73925, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨2099269, ⟨[(2,4), (3,4), (0,6), (2,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨139469, ⟨[(2,4), (3,4), (0,6), (2,6), (0,7), (1,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨69952, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨245820, ⟨[(2,4,6), (3,4,6), (2,5,6), (3,5,6), (2,4,8), (3,4,8), (2,5,8), (3,5,8)], [84]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨37184, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨865, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨136000, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨337, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨329, ⟨[(2,4), (3,4), (0,6), (3,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨1573187, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨811025, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨811017, ⟨[(2,4), (3,4), (0,6), (3,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨843809, ⟨[(2,4), (3,4), (0,6), (3,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨807296, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨808064, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨807552, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨841856, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨139298, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3219490, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨40994, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨14434, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨137280, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨38976, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3159138, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨3281984, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨70720, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1086528, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨12898, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨135744, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1118784, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨37440, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2109794, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨2232640, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3285010, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨13394, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨3160146, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨73746, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1061458, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨139282, ⟨[(2,5), (3,5), (1,6), (2,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨14418, ⟨[(2,5), (3,5), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨12626, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1089554, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨139274, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨14410, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1061962, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1122314, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨12874, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨12618, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨2111558, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨2236422, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨13382, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨12870, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨2145, ⟨[(0,6), (3,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨141379, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨73762, ⟨[(2,5), (3,5), (1,6), (3,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨75843, ⟨[(2,5), (3,5), (0,6), (1,6), (0,7), (3,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨43075, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨788558, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨786758, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨787526, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨135374, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨3286083, ⟨[(2,4), (3,4), (0,6), (1,6), (0,7), (2,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨1090627, ⟨[(2,4), (3,4), (0,6), (1,6), (0,7), (2,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨856070, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨921614, ⟨[(2,4), (3,4), (1,6), (2,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨823302, ⟨[(2,4), (3,4), (1,6), (2,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨3215393, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨69649, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨135201, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨3280913, ⟨[(2,4), (3,4), (0,6), (2,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨36897, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨1085457, ⟨[(2,4), (3,4), (0,6), (2,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨2210, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨39043, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨3217539, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (3,7), (0,8), (2,8)], [65]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨137347, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨3147922, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨69665, ⟨[(2,5), (3,5), (0,6), (3,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨71811, ⟨[(2,5), (3,5), (0,6), (1,6), (1,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨1118217, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨135177, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨2186, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨3146914, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1170, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1086595, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (2,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨70787, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨3282051, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (2,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨1049738, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨14497, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨14481, ⟨[(2,5), (3,5), (0,6), (2,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨135185, ⟨[(2,5), (3,5), (0,6), (2,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨141440, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨14473, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨74112, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨860480, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3286144, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨21123, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨139904, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2129, ⟨[(2,5), (3,5), (0,6), (2,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨786770, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨13445, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨12933, ⟨[(2,4), (3,4), (0,6), (2,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1575048, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨788621, ⟨[(2,4), (3,4), (0,6), (2,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨787589, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨787077, ⟨[(2,4), (3,4), (0,6), (2,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1118851, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨135811, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨1572870, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨925709, ⟨[(2,4), (3,4), (0,6), (2,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨827397, ⟨[(2,4), (3,4), (0,6), (2,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨41344, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1446400, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1613824, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1712640, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1323026, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1323018, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1323554, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨786762, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨787298, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨856448, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨24773, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨823680, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨922496, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1573061, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨812096, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1642499, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨2232707, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (2,7), (0,8), (3,8)], [65]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1609731, ⟨[(2,4), (3,4), (0,6), (1,6), (0,8), (3,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1708547, ⟨[(2,4), (3,4), (0,6), (1,6), (0,8), (3,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1311107, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1605666, ⟨[(2,4), (3,4), (1,6), (3,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨394, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1585472, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1311363, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (3,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1311875, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1343521, ⟨[(2,4), (3,4), (0,6), (3,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1345667, ⟨[(2,4), (3,4), (0,6), (1,6), (1,7), (3,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1586240, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1585728, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1712136, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1587272, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1642688, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1335299, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1351683, ⟨[(2,4), (3,4), (0,6), (1,6), (1,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1450499, ⟨[(2,4), (3,4), (0,6), (1,6), (1,8), (3,8), (0,9), (2,9)], [65]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1311265, ⟨[(2,4), (3,4), (0,6), (3,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1609920, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1708232, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1384451, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨20867, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨827712, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨926528, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨20678, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨786833, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨786825, ⟨[(2,4), (3,4), (0,6), (3,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨787361, ⟨[(2,4), (3,4), (0,6), (3,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1323392, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨24899, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨811584, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨845888, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨25667, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨25155, ⟨[(2,4), (3,4), (0,6), (1,6), (0,7), (3,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨787014, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,9), (1,9)], [66]⟩⟩]

def witnesses020 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨12677, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1324160, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨1325192, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨1573955, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1573443, ⟨[(2,4), (3,4), (0,6), (1,6), (0,7), (3,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1310918, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1585697, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (1,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1585169, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1585161, ⟨[(2,4), (3,4), (0,6), (3,6), (0,8), (1,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨806930, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨806922, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨839714, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨12681, ⟨[(2,4), (3,4), (0,6), (3,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1607747, ⟨[(2,4), (3,4), (0,6), (1,6), (0,7), (3,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1323648, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "A2AZAWVBAGwNACFDAAGbAABoAAIPAAAAABOpAAVlAAMnAABsAAOdAABKAAQfAACqAAShAACSAAURAAAqAAAQAAvdAAYnAACwAAshAAbRAAAKAArfAAeLAACQAAgFAAAMAAiJAACgAAkTAABEAAmHAACAAAoXAABGAAqVAABAAAAYAAG2AAuRAAAKAAGSAA1fAAynAAHYAA0RAADcAAAQAA5hAA4RAADYAAAQABNRAA-jAA9TAADgAABiABMXABBnAADmABDFAAAGABLTABGJAADiABILAADeABKHAADkAADaAABiAABaAAAQABqdABnnABSFAAAMABURAAAKABYXABXfAAEAAAG2ABmjABlhABcLAAFeABeJAACgABgHAACAABiTAABEABkVAABAAAAYAACUAAGOABpRAAAKAABYACEnACDRABuFAAAGAB0jABxXAAD-ABzTAADgAABiACCXAB3fAADcAB5hAABGAB7JAADiACBTAB-LAADeACAHAADkAADaAABiAAGOAAAQAAASAELbACIPAAAEADSpACXlACMnAAA2ACOFAAAcACQHAAB0ACWXACTfAAA6ACVRAAAqAAACAADGAC3FACanAAA0ACcRAAAGACoXACffAAAwAChhAAAuACjjAAD-ACldAAAMACnHAADIAAHgAC2HACrfAAAwACthAAAuACvjAAAyACxdAAAMACzVAADMAC1TAADKAACsAAF6AC9nAC6HAAIwAC8RAAHiAAACADRRADOXADBfAADcADDhAABGADFjAAD-ADHdAAAKADJJAADiADLLAAE-ADNHAADkAADaADQHAADkAADGAAACADyFADpnADWdAAAMADYRAAAGADcXADbHAADIAAHgADoHADfjAAAyADhfAAAwADjhAAAuADlVAADMADnTAADKAACsAAF6ADtXADsHAADIAABWADxHADwRAAAGAABYAABWAEKnAEJRAD2dAAAKAEGXAD5jAAD-AD7fAADcAD9hAABGAD_JAADiAEFVAECLAAE-AEEHAADkAADaAADCAEIHAADkAADGAAACAAGwAFppAFOPAEVlAEQnAAAsAESfAACqAEUFAAAcAACEAEzfAEYnAAH-AEaFAAAwAEydAEtjAEshAEfLAACQAEhJAACgAEjRAAAKAElHAACAAEnTAABEAEpVAABAAErXAABGAAAYAACCAExhAEwLAACQAAD2AACCAAAUAFNFAE2dAAAMAE4hAAAuAE8jAE7HAAAyAABgAFMLAE_nAAHQAFLHAFKJAFDRAAAGAFFXAADIAFHTAADKAFJVAADMAACsAABkAABgAABcAACEAFaFAFRdAAAMAFTfAAAwAFVhAAAuAFZXAFYHAADIAABgAABaAFodAFnfAFelAABKAFijAFhRAAAKAAACAFmhAFlHAACAAACGAACCAACEAAAUAGJFAFsdAAAMAGIHAFvfAAAwAGFPAGEnAFzjAAAyAGDJAF2RAAAGAGCLAF5XAADIAF7hAAAuAF9lAAAsAF_TAADKAGBVAADMAACsAABcAABkAAASAGHXAADIAABaAABgAGnPAGmdAGlfAGgjAGfhAGQRAAAKAGSLAACQAGUXAABGAGenAGXTAABEAGZHAACAAGbJAACgAGdVAABAAAAYAAGwAACCAGknAGjLAACQAAD2AAGwAACEAAAUAGvdAGqHAACAAGuXAGtjAAD-AACGAADGAAAUAPgpAJXlAIGDAG1bAABoAHdPAG4nAABsAG6HAAB0AG8FAAAcAHILAG_fAACqAHBhAACSAHDdAABKAHFjAAFeAHHrAAByAAAWAHKJAACeAHMTAAHkAHOdAABKAHQfAACqAHShAACSAHcjAHbrAHWRAAHWAHYVAAGEAHaXAAFsAAAYAAAWAADaAHfdAABKAHhnAABsAHjfAACqAHlhAACSAH1jAHoHAAB0AH0RAHzrAHsJAACeAHuLAAByAHwFAAAcAHyTAAG4AABiAAAWAAAQAIFXAIERAIDTAICrAH7FAAAcAH9HAAB0AH_LAAByAIBJAACeAADaAAAWAABiAAAQAABaAJMbAItPAIKnAAA2AIMHAAB0AIOFAAAcAIQdAABKAIcLAITfAACqAIVhAACSAIXjAAFeAIZTAAH8AIbrAAByAABwAIeJAACeAIghAACSAIqjAIjTAAGaAIlRAAISAInVAAIiAIpXAAGOAAAYAIsfAACqAADaAIvFAAAcAIxHAAB0AI3LAI0nAAA2AI2rAAByAABwAI5JAACeAJLXAI8nAAA2AJKRAJJVAJAdAABKAJITAJDfAACqAJFhAACSAJHjAAG4AADaAADEAADCAAACAADGAJOHAAB0AJSPAJRdAABKAABgAJUFAAAcAJWdAABKAAAUALhDAJabAABoAK4PAKDnAJeHAABWAJgFAAGwAJifAAHYAJkhAAHUAJyjAJnJAAAeAJpTAABSAJrLAAFeAJtRAABYAJvVAABUAJxXAAFsAAAYAJ0dAACwAJ2JAAAeAKCLAJ5rAABOAJ7RAABYAJ9TAABSAJ_VAABUAKBXAAFmAACsAADaAKbdAKWhAKHHAACAAKJFAAAMAKLLAAFwAKNJAACgAKPTAAGYAKRXAAFyAKTRAAIEAKVVAAGCAAAYAKYHAACAAKaRAAIEAAGUAKhhAKeXAAFyAKgVAAGCAAHSAKlfAKkVAAGAAAHSAKpjAKoXAAFsAAIYAK3RAK2VAKtFAAACAKvHAAGGAKxJAAF-AK1LAK0XAAFmAAIYAADaAAHSAAGUALgnAK7dAACwAK9fAAHYAK_hAAHUALPjALORALNrALEJAAAeALGFAABwALIHAABWALKLAABOALMTAAHaAABiAACmAAAQALfXALeRALdTALcrALVFAABwALXHAABWALZJAAAeALbLAABOAADaAACmAABiAAAQAABaAAAsANRbAM0PAMLnALmdAAASALoHAAIwALqhAABIALsfAAG6AL8jALvTAABSALxJAAGMALzFAAA0AL1XAAGOAL3VAABUAL5LAAFeAL7RAABYAAAYAL-FAAA0AMAJAAIuAMKLAMDTAABSAMFXAAGIAMHRAABYAMJVAABUAACsAADaAMhFAMOdAAAMAMQRAAIgAMUjAMTHAAAyAAHEAMWhAAAuAMYfAAAwAMaTAAGiAMeXAMdHAAGQAAHEAMgVAAGgAACsAMzRAMkdAAAQAMmHAAI4AMyXAMphAACUAMrjAAGOAMtfAAG2AMvJAAGKAMxLAAGIAADaAAFIAAFKANQnAM3HAAIwAM5FAAA0AM7JAAIuAM_LAM-TAAIsAADEANPXANORANNVANEdAAASANMTANHfAAG6ANJhAABIANLjAAG8AADaAADEAADCAAACAADGAAAsAOxPAOCnANrHANWfAAF0ANYhAAF2ANajAAF4ANcdAACAANqLANpFANoJANhXAAGkANjRAABYANlTAABSANnVAABUAACsAABkAAAUAABcAOBfANuJAAFkANwLAAFiANyFAAAwAOAjAN_dAN-hAN3XAACKAN5RAABYAN7TAABSAN9VAABUAAAYAACCAAAUAACGAAE0AOaFAOFdAAAMAOHfAAAwAOZHAOKhAAAuAOMjAAAyAOYLAOXJAOWRAOVTAOUVAOTXAAAYAAIYAAHSAAIWAAGUAABkAABcAABgAOwdAOdHAACAAOvjAOgJAACgAOiLAAFeAOuRAOtfAOshAOrTAOqVAOpXAACsAAFIAAFMAAIeAACCAACEAAFKAACGAAAUAPJdAO0FAAAMAO2HAACAAPIjAPHRAO6LAAFeAPGXAO9JAACgAPFfAPEhAPDVAPCTAACsAADEAADCAACCAACEAADGAAACAACGAPfFAPMfAAAwAPeHAPPhAAAuAPRjAAAyAPdRAPcLAPbXAPaJAPZTAPYVAAAYAABeAABiAABkAABaAABcAAAQAABgAAAUARwDAPjbAABoAQ5PAP-lAPnnAABsAP9dAPqFAAAMAPsHAACAAP8jAPvLAAFeAPxJAACgAPzTAAGYAP1XAAFsAP3RAAIEAP7VAP6hAAGCAABIAAAYAAHwAAASAQmXAQNFAQCHAADGAQEdAAAMAQMnAQHhAAAuAQJjAAFsAQLVAADCAAAoAAASAQPjAAFsAQhnAQSHAAF6AQULAAFmAQWhAAFyAQadAQZRAAIEAAAqAQgVAQdJAAF-AQffAAFoAADaAAAoAQldAQkHAACAAAHwAAASAQsdAQpFAAAMAQrHAACAAAC4AQ4nAQxFAQwVAADCAAAoAQ3HAQ0jAAF4AQ2fAAF0AAA6AAC4AAASARVlAQ8nAABsARUdARTfARAHAACAARSjARDLAACQARRhARGFAAAMARIJAACgARQXARPRAROTARNVAACsAABUAABSAABYAAGkAABIAAHwAAG6AAASARvnARudARtfARaHAACAARshARdLAACQARfFAAAMARrjARiJAACgARqXARpRARoTARnVAACsAAAoAAAgAAAqAAC4AACyAAC2AAC0AABqAAAsATubASzPASOlAR1nAAA2ASNFAR4dAAAMASMHAR7jAAAyAR9fAAAwAR_hAAAuASBrAABMASLLASEXAAGIASGRAAIgASITAAGiASKVAAGgAACsAABOAABWAAGwASUFASRdAAAMASTRAAIgAAAqASynASpXASadASZRAAAQAAAqAScjAAGOASehAACUASgHAAGQASiLAAGIASkJAAGKASoRASnfAAG2AADaAAAqAStdASsHAACAAAC4ASxHASwRAAI4AAAqAAC4AAGwATRlAS2nAAA2ATQFATPHAS6rAABMATOLAS9fAAAwATNJATAjAAAyATCdAAAMATEhAAAuATMXATLRATKTATJVAAAYAABUAABSAABYAABQAAAeAABOAABWAAGwATtnATsHATrFAToLATXdAAAMATZfAAAwATbjAAAyATdhAAAuATnXATmJATlRATkTATjVAAAYAAAoAAAgAAAqAAAaAAA6ATqfAAAwAAA4AAIqAAAiAAAsAVYPAVRnAUilAUJdAT0FAAAMAT2HAACAAUIfAT5LAACQAUHhAUGjAT9RAADuAT_JAACgAUBTAADyAUDVAADwAUFXAAD0AAAYAACGAACCAACEAUhFAUgHAUNfAAAwAUfJAUeLAURjAAAyAUThAAAuAUVRAAIMAUXrAABMAUZTAAGqAUbVAAGoAUdXAAGmAACsAABcAABkAABgAAAUAU6HAUlfAAF0AU5JAU4LAU3FAUqjAAAyAUsdAAAMAUuhAAAuAU2XAU1RAU0TAUzVAAAYAAAoAAAgAAAqAAA6AACEAAD6AAEmAVQfAVPhAVOjAVNdAVALAACQAVCFAAAMAVEJAACgAVMXAVLRAVKTAVJVAACsAAAoAAAgAAAqAAC4AABgAAEoAAEuAAE0AVXFAVWHAVVdAAAMAAASAABWAAGwAWOlAVzHAVcdAACAAVyFAVffAAAwAVxnAVijAAAyAVwJAVvLAVmhAAAuAVuXAVtRAVsTAVrVAAAYAABeAABiAAAQAABaAABcAABkAAASAAAUAWNnAV4FAV3dAAAMAABgAWMdAWLjAWKhAV9LAAFeAV_JAACgAWJfAWIXAWHVAWGRAWFTAACsAADEAAACAADCAADGAACEAACCAACGAAAUAABWAWUnAWTHAWSdAACAAABqAAAiAAAsAmFNAdclAY_pAXkbAW_DAWcPAAAEAWenAAA2AWgHAAHAAWiTAAAgAWkJAAG-AWmfAACqAWohAACSAWqdAABKAWsFAACIAW2LAWvXAAD8AWxRAAAqAWzVAAAoAW1jAAD2AACsAW-jAW5RAAAqAW7VAAAoAW9XAAD-AAAYAADaAXBPAAAEAXDnAAA2AXRXAXGfAAA6AXITAAAgAXKRAAAqAXMVAAAoAXQFAXPHAAC4AAHgAAACAXTTAAAgAXVRAAAqAXjFAXYVAAAoAXiHAXbdAABKAXdfAACqAXfhAACSAXhjAACuAACsAAF6AAACAYODAYJPAXonAAAsAXqdAABKAX0XAXtfAAA6AXvHAAAiAXxhAABGAXzrAAAmAAAWAX2VAAAoAX4TAAAgAX6RAAAqAX8FAAIqAX-HAAAiAYGLAYBfAAA4AYDhAAA-AYFrAAAkAAAWAYIJAAAaAAAYAYLdAABKAYNRAAAqAAAQAYwPAYRnAAAsAYTdAABKAYVfAACqAYdjAYYhAACSAYcFAYbHAACuAABgAAAUAYfhAACSAYvFAYuLAYtHAYsJAYlXAAC4AYnRAAAqAYpTAAAgAYrVAAAoAACsAABkAABgAABcAAAUAYydAABKAY0fAACqAY-XAY3jAAD-AY5hAABGAY9FAY8HAAC4AABgAAAUAABaAazDAZgbAZDPAAAEAZFnAAA2AZZXAZYRAZJdAAAKAZLjAAD-AZNfAADcAZPhAABGAZRFAAAIAZTHAAEqAZVJAAEiAZXLAAD8AADaAABYAZfRAZeTAZdHAAEwAAGkAABSAABYAZ8PAZjnAAAsAZ7dAZmFAAIKAZoRAAAKAZsXAZrhAABGAABIAZuTAABEAZwVAABAAZyHAABCAZ6jAZ1JAABmAZ5LAZ4hAAA-AABIAAAYAAG8AAASAaunAaXdAaARAAAKAaCFAABuAaGXAaFfAAEAAAG2AaITAABEAaWhAaLVAABAAaVjAaUfAaPHAAI0AaRJAAIyAaTLAAI2AAAYAAG2AAGOAACUAatRAaaFAAFKAasTAadjAADgAarXAagfAADcAaihAABGAaqVAalHAAHEAanJAAGeAapLAAHGAADaAABeAAGOAABiAAAQAaydAaxRAAAKAABYAAASAbdbAa2PAAAEAa4nAAA2AbQXAbPRAbOVAbNTAa-dAAAKAbAfAADcAbCjAADgAbEhAABGAbMFAbLLAbKHAbJJAAAYAAAeAABWAAHeAAGwAABSAABUAABYAbcHAbbrAbaRAbZTAbWdAAAKAbYfAADcAACKAABSAABYAABQAABWAcHPAbgnAAAsAcGdAcFfAcEhAb3jAbmRAAAKAboXAABGAbqTAABEAbsVAABAAburAACYAb2FAb1HAb0JAbzLAADaAABOAAAeAABWAABwAcDHAb6rAACYAcCFAcBJAb-RAAAKAcATAABEAAG8AAAeAABwAABWAABIAAG6AAASAc7dAcwnAcfjAcMRAAAKAcehAcPXAABGAcRVAABAAcdFAccHAcbfAcWTAABEAcaJAcZLAADaAAFmAAF-AAG2AAF6AAACAAGSAcvXAcihAABGAckfAAEAAcuFActHAcsJAcrLAcqRAAAKAAGSAAD2AAEcAAEoAACCAAGOAc0XAczfAAEAAAG6Ac6HAc5fAc4rAACYAABQAACKAABWAdbnAdQXAc_fAAEAAdBjAAD-AdPFAdOHAdNJAdMLAdLRAdKTAdJVAAAYAABeAABiAAAQAABcAABkAABgAAAUAdaHAdZfAdYhAdXjAdWRAADYAAAQAAGOAACUAABaAABgAAASAjKDAfFbAdgPAAAEAespAd_nAdkHAABWAdmFAAGwAdoJAAAeAdsLAdrrAABOAABMAduTAAHuAd-rAdxdAAASAdzRAAHiAd1VAAHsAd9XAd4fAAEAAd6hAABGAd8jAAD-AADaAAAYAABMAeVFAeSHAeDRAAAIAeFTAAEwAeHjAACGAeJVAAEsAeLXAAEqAeNfAACEAePhAACCAeRdAAAUAACsAeURAAAIAAIOAeZHAeYTAAEwAAGqAedJAecTAAEeAAGqAerRAeqTAehLAAEKAejjAADgAelfAADcAenhAADYAepdAAAKAADaAAGqAAIMAfEFAfDHAewRAAAIAeyTAAEwAfCLAe1XAAD8AfBnAe4dAAAUAe6jAACGAe8fAACEAe-hAACCAfAVAAE6AACsAABSAAH8AAB0AAAcAgjPAgIpAfbnAfKFAAGwAfMHAABWAfarAfPXAABQAfRVAABUAfTRAABYAfVTAABSAfXLAABOAfZJAAAeAAAYAABMAfvFAfedAAIKAfuHAfhXAADGAfjVAADCAflRAAACAfnTAADEAfpfAAC8AfrhAAC-AftjAAFOAACsAADqAgHdAfyVAABAAf4XAf1HAABCAf3rAAB8AABMAf6RAAAKAf8TAABEAf-HAABCAgGrAgBJAABmAgFLAgEhAAA-AAA8AAAYAABMAAAOAgiFAgLdAAIKAghnAgQXAgPHAADGAAB0AgSRAAACAgUTAADEAggLAgXhAAA-AgfHAgaVAADCAgcjAAFOAgefAAC8AACsAAB0AAH8AAASAAAcAiTnAhapAhBdAgoRAAAKAgqTAABEAgwXAgtrAAB8AgvfAAEAAAG2AhAhAgzVAABAAg1FAAGwAg_jAg-rAg5LAABOAg7HAABWAg9JAAAeAAAYAABMAAGOAACUAhFfAhETAAEQAABiAhZRAhYXAhJjAAD-AhLhAABGAhNFAAGwAhXTAhWrAhRHAABWAhTJAAAeAhVLAABOAADaAABMAABiAABaAAAQAh4dAhdRAAAKAhfTAABEAhnXAhirAAB8AhmLAhlhAABGAAGSAAByAh3hAhqVAABAAh2jAh1FAh0LAhzHAhyJAhxfAADaAAG2AACeAAB0AAH8AAAcAAGOAACUAiSRAiRTAh8jAADgAiQXAh_fAADcAiBhAABGAiFrAiEFAABwAAAcAiPFAiOHAiNLAiMVAiLJAAAYAACeAABeAAByAAB0AAAcAAGOAABiAAAQAjFpAiudAiXRAAAKAiZTAABEAitFAieXAidfAAEAAAG2AishAihVAABAAirjAiqHAipJAioLAinfAADaAAG2AAIQAAIMAAIOAAGOAACUAAGqAjERAjDFAjCTAizfAADcAi1jAADgAjBXAi4hAABGAjAHAi_JAi-LAi9VAAAYAABeAADsAADoAADqAABaAABiAAAOAAAQAjJdAjIRAAAKAABYAAASAk6pAjnbAjOPAAAEAjmnAjRTAAHuAjTRAAHiAjVVAAHsAjlFAjaXAjZHAAHyAAHgAjkHAjddAAASAjffAAG6AjhhAABIAjjjAAHwAACsAAF6AAACAABsAkFPAkEnAjrfAAH-AjtdAACoAjvhAAH0AjzjAjyHAAIAAABgAkDFAkCHAkBLAkAJAj5XAAGkAj7RAABYAj9TAABSAj_VAABUAACsAABkAABcAABgAAAUAABsAkfdAkcFAkJRAAAKAkbhAkMXAABGAkaHAkPTAABEAkZjAkSVAABAAkYLAkXJAkWfAADaAAG2AAF-AAFmAAGOAAF6AAGSAkeRAAAKAAACAk5FAkkfAkjRAADcAAAQAk4HAk3LAk2RAkrjAkqTAADgAABiAk1JAk0XAkzTAkwhAABGAkyVAAAYAABeAABiAABaAABkAAAQAABcAABgAAAUAlebAk9PAAAEAldnAlcRAlbTAlUXAlTVAlEdAAAKAlGfAADcAlIjAADgAlKhAABGAlSFAlRHAlQLAlPJAAAYAACeAAHoAAB0AAAcAAHmAlaVAlXdAAAKAlZfAADcAAHqAAHmAAHkAAHcAABsAmEnAl7PAl6fAl5hAl4dAl1jAlmRAAAKAloTAABEAlqXAABGAlsVAABAAl0FAlzHAlyLAlxJAADaAACeAAH8AAB0AAAcAl3TAABEAAH6AAH2AAICAAH4AmDdAmCfAmBhAmATAABEAAHkAAICAAH4AAH2AABsAvJlAo-bAn5DAmupAmLnAAA2AmTPAmOFAACIAmQHAAHAAmSRAAISAAAGAmVFAACIAmXHAAHAAmZJAAG-AmfLAmeRAmdTAAHCAADKAAAGAmtRAmsXAmjdAABKAmrTAmmfAACqAmohAACSAmqjAAG4AADaAADKAADIAAAGAnePAnFFAmydAAAUAm0RAAACAm4XAm3HAADGAADkAnEJAm7jAAEgAm9hAACCAm_fAACEAnBVAADCAnDTAADEAACsAADiAnJdAnIRAAAQAAAGAndRAnaXAnNhAACUAnPjAAGOAnRHAAF6AnTfAAG2AnVLAAFmAnZJAnYVAAF-AADMAADaAncHAAHgAADIAAAGAngnAAA2An4FAn3HAnkfAACEAn2JAnnjAACGAnpdAAAUAn1LAnshAACCAn0XAnzRAnyTAnxVAAAYAABUAABSAABYAACKAACMAACkAACOAAHQAo9PAocpAn9nAAA2An_RAAISAoBTAAI8AoJXAoIFAoFdAABKAoHHAAIkAADkAAAGAobFAoMdAABKAoaJAoZLAoYHAoRVAAIiAoTfAACqAoVhAACSAoXjAACuAACsAADkAADeAADiAAAGAoenAAA2Ao8RAo1XAoidAAAQAo0FAolhAACUAozTAoojAAGOAoqfAAG2AoyLAoxHAowJAovVAAAYAAImAAAeAABWAAHeAAIoAAGwAo7FAo4dAAAQAo6fAAG2AAI6AAGwAADmAAAAAtYDArnPAp6nApdFApEpAAGwApGRAAACApIdAABuApMXApLHAADGAADkApcJApPVAADCApRTAADEApbLApaHApVfAAFYApXhAAFUApZjAAFWAACsAADkAADeAADiAphpApgRAABYAAAGAp5RApkdAADuAp2XApnHAAF6Ap1TAp0VAprJAAF-AptLAAFmApvfAAHMApxhAAHIApzjAAHOAADaAADMAADKAp4HAAHgAADIAAAGAq0pAqXFAqCXAp_HAADGAqBRAAACAADkAqERAAACAqWJAqHVAADCAqJdAABKAqLTAADEAqVLAqUHAqPfAACqAqRhAACSAqTjAACuAACsAADkAADeAADiAqvXAqaHAAF6AquRAqddAABKAqtVAqsrAqhJAAFuAqjLAAFmAqrTAqmfAACqAqohAACSAqqjAAG4AADaAADKAAAWAADMAAAGAqzHAqyRAAHgAAAGAADIArQFAq7XAq4HAADGAq6RAAACAADkAq9RAAACArPJArOdArBTAADEArNLArEVAADCArMHArLfArKhArJjAADaAAG8AABIAAG6AADkAADeAAASAADiAriXArhRArUHAAF6ArgdArfTAreVArdfArchArbjAACsAAHwAABIAAG6AADMAADKAAASAAAGArmRArlHAAHgAADIAAAGAsDpArqdAABKAsCFArtnAAGwAsBRAr-XAr9TAr8HArzjAACuAr1hAACSAr7LAr6JAr5VAAAYAABeAACiAACWAAB6AABiAsAhAACSAACUAAAQAAHKAs1nAscFAsHdAABuAsbRAsYXAsLrAABwAsXHAsOjAAFWAsWTAsVVAsULAsTJAAAYAACiAAB4AABeAABiAAB6AsarAABwAAB2AAAQAs0dAszRAssXAspjAsofAsnhAsmTAslVAACsAADMAADKAADSAADQAsrrAACYAADOAsyjAsxhAswHAAI0AADIAACUAAGOAAAGAAHKAtXdAtWFAtHXAtGRAtFTAs8rAACYAtELAtDVAtCHAtBJAAAYAACkAACOAABUAACaAABSAABYAtVRAtUjAtTLAtSHAtRJAtQfAtPhAADaAABIAACKAACkAACOAAE-AAGOAABYAAHQAAASAvIPAtzpAtcdAABKAtyFAtffAACqAtxHAtwXAtjnAAGkAtvLAtuJAttTAtojAACuAtsRAtrVAAAYAAIaAAIUAAIcAABkAABcAAFGAABgAAAUAulnAuSdAuHfAt4RAADuAuGFAt7XAAD0AuFJAuELAuDHAuCjAuBhAADaAAFEAAFAAADkAAE-AADiAAAGAuRFAuQJAuPLAuOHAuNVAADwAAFSAAE0AAD6AAEmAACEAukFAujJAuiRAuXfAAHMAuhLAugHAufVAueXAudTAAAYAAIcAAFGAAFSAABgAABcAAIUAABkAAAUAvHFAvGdAvFfAu2jAu1hAu0RAuzJAuyHAuvLAADaAuxrAACYAABOAABWAAAeAADmAABIAvEHAvDJAvCLAvBTAvAVAu_XAu-RAAAYAADmAAFAAAImAAG8AAD2AAAeAABWAAG6AAASAAGwAAAAAzRpAxGbAwjDAwGPAvnFAvQnAAGwAvkHAvTXAADGAvVjAACGAvXRAAACAvjJAvadAAAUAvchAACCAvefAACEAvgVAADCAviTAADEAACsAADiAvmRAAACAADkAvvHAvqnAABWAvsXAAF6AvuRAAHgAAAGAwFXAv0nAvzrAABQAABMAwERAwDrAv4dAAAQAv6JAAFuAv8LAAFmAv-hAACUAwAjAAGOAwCfAAG2AADaAABMAAAGAADIAwinAwJFAAGwAwLHAABWAwNJAAAeAwRLAwQrAABOAABMAwhRAwgXAwfrAwWdAAASAweTAwZfAAG6AwbhAABIAwdjAAG8AADaAADKAABMAADIAAAGAAAsAxFPAxEnAwtXAwoRAABYAwqdAAASAwsHAAGkAADkAwvRAABYAwxTAABSAxDFAw0dAAASAxCHAxBJAxALAw5VAABUAw7fAAG6Aw9hAABIAw_jAAHwAACsAADeAADiAADkAAAGAABsAAAAAymDAyHPAxUnAxLFAAGwAxRXAxOHAABWAxQrAABQAABMAxTHAABWAADIAxsFAxXRAAACAxrHAxaXAADGAxcVAADCAxqdAxpJAxgTAADEAxoLAxnfAxmhAxljAADaAAIIAAGUAAIGAADeAADiAAHSAADkAxwHAxvRAAHgAAAGAyGdAyFRAyEXAyDrAyCVAx3JAAFuAx5LAAFmAyBTAyAfAx_hAx-jAACsAAGyAAA8AAG0AADKAADMAABMAADIAAAGAAAOAylnAyKFAAGwAykdAyjRAyeXAydrAyQLAABOAychAybTAyUHAABWAyaVAyZfAyYjAACsAADWAADQAADMAADKAACWAABMAyirAyhLAABOAAE-AABMAAAGAAHKAAAsAzQPAzPnAzCFAyvXAysHAAGkAyuRAABYAADkAzBJAzALAy9HAy6dAy5fAy4hAy3jAADaAAFAAAFEAAFGAy8RAABYAAIUAy_RAABYAADkAAE-AAGcAzKXAzFHAAGkAzJdAzIRAABYAAAGAAAUAzOHAzNRAABYAAAGAADIAABsAAAAA0rDAz6bAzdPAzcFAzbHAzYXAADGAzaRAAACAAAqAAB0AAAcAz5nAz4FAz3HAz0LAzjfAACEAzljAACGAzzJAzodAAAUAzqhAACCAzyXAzxRAzwTAzvVAAAYAAAoAAAgAAAqAAA6AACeAz2fAACEAAHoAAB0AAAcAAAsA0IPA0HFA0AXAz_HAADGAAB0A0EnA0DRAAACAAAqA0GRAAACAAAqAAAcA0qnA0pFA0odA0bXA0aRA0PrAABwA0ZHA0YLA0XTA0WVA0VJAAAYAACeAAAoAAAgAAByAAB0AAAqA0nHA0mLA0lJA0kfA0jhA0ijAADaAAGOAACUAAA6AACeAAE-AAB0AABqAAAcAAAsA1_PA1WbA1VnA1GXA1FRA0ydAAAQA1EFA1DTA02hAACUA04jAAGOA1CHA07fAAG2A1BLA1AJA0_VAAAYAAAoAACeAAHoAAB0AAAgAAAcAAAqA1URA1TFA1SHA1RLA1MdAAAQA1QJA1PfAAG2AAA6AACeAAE-AAB0AAAcAAAqAABsA1-nA19FA18fA17HA16JA1rLA1qdA1phA1gjAADaA1oTA1nVA1mXA1lRAAAYAAAqAAFAAAAoAAAgAAICAAH2A15TA14hA13XA12dA11VA10RA1zjAACsAAD2AAAqAAAoAAH2AAE-AAFCAAAgAACeAAB0AAH4AAAcAABsAAAABVsBBF9NA86lA4zpA3aDA2HPAAAAA2xbA2KnAABsA2MFAAAcA2OfAAH4A2QHAAB0A2SJAACeA2iLA2VTAAAgA2XhAAFCA2ZXAAE-A2bdAAH2A2dVAAAoA2fRAAAqA2hjAAD2AACsA2kdAAH2A2mhAAICA2wjA2pTAAAgA2rVAAAoA2tXAAFAA2vRAAAqAAAYAADaA2znAABsA3DXA22RAAAqA24FAAAcA26HAAB0A28LAAE-A3CdA2_JAACeA3BfAAA6AAG2AAAQA3FRAAAqA3ZdA3IFAAAcA3KTAAAgA3YhA3XjA3OHAAB0A3WfA3RLAAHoA3TJAACeA3VVAAAoAAAYAAG2AAGOAACUAAAQA4MbA3_PA3enAAAsA3gFAAAcA3idAABqA3wXA3lHAAB0A3nLAAE-A3pJAACeA3rfAAA6A3thAACUA3vjAAGOAADaA3yRAAAqA3-rA31HAAB0A33LAAByA35TAAAgA37VAAAoA39JAACeAAAYAABwA4BFAAAcA4JXA4GnA4FRAAAqAAACA4IRAAAqAAACA4LHAAB0AADGA4qPA4PnAAAsA4RFAAAcA4THAAB0A4XLA4WfAAHoAACEA4pfA4ojA4bJAACeA4ndA4mhA4fXAAA6A4hRAAAqA4jTAAAgA4lVAAAoAAAYAACCAAAUAACGAACEA4sFAAAcA4uHAAB0A4yXA4xRAAAqAAACAADGA6_bA5gDA43PAAAAA45nAABsA5HFA5AXA49HAADIA4_RAAAGAABYA5GHA5DdAAAUA5FRAAAGAABYAAGkA5bXA5KJAAGcA5MLAAE-A5QHA5PRAADkAABYA5UdA5TRAAIUAABYA5WfAAFGA5YhAAFEA5ajAAFAAADaA5fHA5eRAADkAABYAAGkA6APA5jnAAAsA5_FA5mdAAHKA5oRAAAGA5uXA5rrAABMA5tLAAE-AABOA5wrAABMA5-LA5zhAACWA51TAADKA59HA54VAADMA56fAADQA58jAADWAACsAABWAABOAAGwA60nA6dFA6aHA6FdAAAOA6HRAAAGA6JXAADIA6LrAABMA6NVAADMA6ZJA6YLA6RTAADKA6TfAAG0A6VhAAA8A6XjAAGyAACsAAFmAAFuA6cRAAAGAAHgA6zRA6gHAADkA6yXA6xVA6kdAAHSA6mJAADiA6wTA6pLAADeA6rfAAIGA6thAAGUA6vjAAIIAADaAADEAADCAADGAAACA6-FA65XA64HAADIAABWA69HA68rAABMAABQAABWAAGwA7jDA7CPAAAAA7EnAABsA7cXA7bRA7aTA7JFAAAGA7ZdA7MHAADkA7OJAADiA7QLAADeA7YVA7XfA7WhA7VjAACsAAHwAABIAAG6AABUAAASAABSAABYA7iRA7hdA7gHAADkAAGkAAASAABYA8BPA7mnAAAsA8AFA7_HA7-JA77LA7sRAAAGA7uXAADIA7wrAABMA76dA7zTAADKA75fA74hA73jAADaAAG8AABIAAG6AAASA79rAABMAABOAAAeAABWAAGwA8hFA8aHA8FXAADIA8XnA8IRAAAGA8KrAABMA8WdA8VJA8ULA8ThA8SjA8RfAADaAAG2AAGOAACUAAFmAAFuAAAQA8ZrAABMAABQA8gnA8fXA8eRAAAGAAHgAAF6AABWA85nA8mHA8lRAADkAAACA84XA83jA82RA8rJAADiA81dA80hA8zfA8yVA8xTAACsAADEAADCAACEAACCAAAUAAACAACGAADGAAGwBDGbA-tDA8-PAAAAA-UpA9jnA9CFAAGwA9EdAAASA9GfAAG6A9WjA9JHAABWA9LJAAAeA9NLAAD2A9PTAAG8A9RVAAImA9TXAAFAA9VRAADmAAAYA9YhAABIA9aRAADmA9cJAAAeA9eHAABWA9iLA9hrAABOAACYAADaA93dA9mFAAAUA9oJAABkA9qRAAIUA92fA9tLAABcA9vHAABgA9xVAAFSA9zXAAFGA91TAAIcAAAYAAHMA-DfA96FAACEA98JAAEmA9-LAAD6A-AHAAE0A-CVAAFSAADwA-TRA-GFAAAGA-SXA-JJAADiA-LLAAE-A-NHAADkA-PjAAFAA-RhAAFEAADaAAD0AADuA-sdA-XFAAAUA-rfA-aHAABgA-cXAAFGA-qnA-fLAABcA-hJAABkA-jTAAIcA-pjA-mRAAIUA-oVAAIaAAAYAACuAAGkAACqAABKBAfPBAEpA_TnA-ydAAASA-0FAAHQA_EXA-3RAABYA-5jAAGOA-7LAAE-A-9HAACOA-_JAACkA_BfAACKA_DhAABIAADaA_GRAABYA_ITAABSA_SrA_LLAACaA_NVAABUA_PHAACOA_RJAACkAAAYAACYA_tFA_WdAAHKA_YRAAAGA_gXA_bjAAGOA_dhAACUA_fHAADIAAI0A_kjA_jrAADOAACYA_mfAADQA_ohAADSA_qTAADKA_sVAADMAACsBADdA_wRAAAQA_0XA_zrAAB2AABwBACrA_3HAAB6BABjA_6TAABiA_8VAABeA_-LAAB4BAAJAACiAAAYAAFWAABwAABuBAedBAHFAAHKBAdnBAKRAAAQBAOXBANhAACUAACSBAQTAABiBASHAAB6BAcjBAbhBAWLAACWBAYJAACiBAaVAABeAAAYAACSAACuAAGwAABKBCNnBBUpBA5FBAoXBAlRAAAGBAnHAADIAAHgBAqRAAAGBA4HBAtdAAASBAvTAADKBAxVAADMBAzfAAG6BA1hAABIBA3jAAHwAACsAAF6BBPXBBORBA9JAADiBA_dAAASBBNTBBCLAADeBBMVBBFHAADkBBHfAAG6BBJhAABIBBLjAAG8AADaAADCAADEAAACBBTHBBSRAADkAAACAADGBByFBBbXBBYHAADIBBaRAAAGAAHgBBxHBBeRAAAGBBwdBBhVAADMBBjrAAAWBBvJBBuLBBnTAADKBBtfBBshBBrjAADaAAG4AACSAACqAAFmAAFuAABKAAF6BCIXBCHRBB2JAADiBCGVBCFdBCETBB7LAADeBB9HAADkBCDfBCChBCBjAACsAACuAACSAACqAADEAABKAADCAAACBCMHBCLRAADkAAACAADGBCrFBCopBCRRAAAGBCndBCWXBCVHAADIAAHgBCmHBCZTAADKBCbVAADMBClJBCkLBCjfBCihBChjAADaAAHOAAHIAAHMAAFmAAF-AAF6AADuBCqRAAAGAABYBDFpBDERBDDdBDAXBCxJAADiBC_VBC-TBC1LAADeBC3HAADkBC9fBC8hBC7jAACsAAFWAAFUAAFYAADEAADCBDCHAADkAADGAABuAAACAAGwBEMDBDJPAAAABDrpBDqnBDNRAADmBDVXBDQFAAGwBDUdBDTfAAI6AAG2AAAQBDpdBDYFAAGwBDohBDbTAAIoBDnjBDmfBDfLAAHeBDhHAABWBDjJAAAeBDlVAAImAAAYAAG2AAGOAACUAAAQAAA2BELnBEKRBEJTBECXBDxFAAAGBEBdBD0JAADiBD2LAADeBD4HAADkBEAVBD_fBD-hBD9jAACsAACuAACSAACqAAIiAABKBEEFAAAGBEIdBEHHAADkAAIkAABKAAI8AAISAAA2BFYpBEpPBEonBERFAAHQBETHAACOBEnfBEWJAACkBEmjBEldBEaLAACMBEkhBEdXAACKBEfRAABYBEhTAABSBEjVAABUAAAYAACCAAAUAACGAACEAAA2BFDFBFAdBEtRAAAGBExXBEwHAADIAAHgBE_hBE-jBE9HBE8fBE7LBE4JAADaBE6VAADMAAF-AAFmAAG2AAF6AAGOAACUBFCRAAAGAAAQBFXdBFWRBFTXBFIJAADiBFSjBFRhBFQfBFPVBFOTAACsAADEAADCAACEAACCAAEgBFVHAADkAADGAAACAAAUBF8nBF1PBF0FBFzHBFyJBFtLBFgRAAAGBFiXAADIBFsdBFlTAADKBFrfBFqhBFpjAADaAAG4AACSAACqAABKBFvRAAAGBFxTAADKAAHCAAG-AAHAAACIBF7FBF6HBF5RAAAGAAISAAHAAACIAAA2BOnlBI6DBHLpBGobBGDnAABsBGNPBGGdAAH2BGIfAAH4BGKhAAICBGMTAAHkAABEBGPfAAH4BGRhAAICBGTdAAH2BGXjBGWTAAH6AABEBGnRBGmTBGlXBGkVBGdFAAAcBGfHAAB0BGhLAAH8BGjJAACeAADaAABAAABGAABEAAAKBHKPBGrnAABsBGtRAAHcBGvTAAHkBG3XBGyVAAHmBG2dBG1fAAHqAADcAAAKBG5VAAHmBHJdBHIfBHHjBHGhBG_FAAAcBHBHAAB0BHDLAAHoBHFJAACeAAAYAABGAADgAADcAAAKAAAEBIfbBICPBHpdBHQFAAAUBHmfBHTHAABgBHVLAABcBHXRAAAQBHjjBHaJAABkBHcXAABaBHeTAABiBHihBHhVAABeAAAYAABGBHlTAABiAADgBHoRAAAQAADcBHtFBHsRAAACAAAKBIBRBHwhAAGSBIAXBHzHAAF6BH_TBH2jAAGOBH-VBH5LAAFmBH7JAAF-BH9fAAG2AADaAABAAABEAABGAAAKBIEnAABsBIefBIddBIchBIZjBIKFAAAUBIMHAABgBIOLAABcBIQJAABkBIYXBIXRBIWTBIVVAACsAABUAABSAABYAAGkBIbHAABgAAIAAAH0AACoAAH-BI5PBIinAABsBI4TBI3RBI2VBInFAAACBIzXBIqHAAF6BIydBIxfBIwhBIvjAACsAAHwAABIAAG6AAASBI1HAAHgAAHyAAHsAAHiAAHuAAAEBNAbBLjPBJ0nBJDpBJAdAAASBJCRAABYAAAKBJbdBJGRAAAQBJIFAAAOBJKTAABiBJafBJZjBJOXAABaBJYhBJRHAADqBJTJAADoBJVLAADsBJXVAABeAAAYAABGAADgAADcBJzRBJyTBJfFAAGqBJvXBJihAACUBJuVBJljAAGOBJnHAAIOBJpJAAIMBJrLAAIQBJtfAAG2AADaAABABJxfAAG2AAEAAABEAAAKBKupBKRdBJ4RAAAQBJ6TAABiBKQjBJ9XAAGOBKPfBKOhBKLrBKCFAAAcBKEHAAB0BKGLAAByBKIVAABeBKKJAACeAAAYBKNFAAAcAABwAABGAADcAADgBKtRBKsTBKlXBKWhAACUBKkVBKZjAAGOBKbFAAAcBKdLAAH8BKfHAAB0BKhJAACeBKjfAAG2AADaAABABKrrBKoLAAByBKqhAAGSAABGAAB8AABEAAAKBLIdBLFfBKyRAAAQBK0XAABaBLEjBLDhBLCFBK5TAABiBK7rAABMBLBHBLAJBK_LAADaAABOAAAeAABWAAGwAABGAAD-BLHTAABiAAEQBLiRBLhTBLcXBLNhAACUBLbVBLaFBLRjAAGOBLTrAABMBLZLBLYHBLXJAAAYAAAeAABWAABOAAGwAABABLgrBLffAAG2AAEAAAB8AABEAAAKBL_pBLmFAAAcBL-dBLpnAAASBL7XBL6RBL5TBLuLAAH8BL4hBLxHAAB0BL3VBL2jBL1fAACsAAC8AAFOAADCAAA-AADEAAACBL9HAAB0AADGAAIKBMtnBMaFBMDdAAAOBMZVBMUXBMTRBMSTBMRHBMKrAABMBMQJBMNLAAAYBMPhAAA8AAA-AABmAABCAABEAAAKBMYHBMXrAABMAAB8AABCAABABMsdBMdHAADqBMrXBMqVBMpRBMoTBMnfBMmhBMljAACsAAFOAAC-AAC8AADEAAACAADCAADGAAIKBM_FBM-HBMxrAABMBM9XBM8VBM7RBM6TBM5LBM4JAAAYAAAeAABOAABSAABYAABUAABQAABWAAGwBOmPBNbpBNEFAAAcBNGHAAB0BNaRBNZTBNKLAAH8BNYXBNNnAABSBNXdBNWjBNVfBNUhBNTVAACsAAE6AACCAACEAACGAAAUAAD8AAEwAAAIBOJnBN0FBNxHBNuJBNhRAAIMBNjTAAGqBNtLBNsjBNrfBNqhBNpdAADaAAAKAADYAADcAADgAAEKBNwTAAGqAAEeBNzTAAGqAAEwBN4HBN3RAAIOAAAIBOIRBOHTBOGjBOFVBOEXBODfBOChBOBdAACsAAAUAACCAACEAAEqAAEsAACGAAEwAAAIBOlHBOkFBOjJBOgLBOfTBOQrAABMBOedBOdRBOcVBOVXAAAYBObfBOahBOZjAADaAAD-AABGAAEAAAHsAAHiAAASAAHuBOirAABMAABOAAAeAAGwAABWAAAEBTFpBRSDBQpbBQAPBPNdBOunAAASBO6XBOxHAABgBOzfAABaBO1hAACUBO3jAAGOBO5RAAAQAADYBPMfBPLjBO-FAAAUBPAHAABgBPCJAABkBPELAABcBPGRAAAQBPITAABiBPKVAABeAAAYAAD-AAEABPZnBPWXBPRHAABWBPTfAACKBPVrAABQAACYBPYfAAG6AAEABPrjBPcXAAGOBPqhBPpfBPgFAACCBPiHAAEoBPkJAAEcBPmLAAD2BPoRAAGSAAAKAAEAAABGBP_RBPuhAAGSBP-XBP9VBPyFAAACBP0HAAF6BP2fAAG2BP8TBP5JAAF-BP7LAAFmAADaAABEAABAAABGAAAKBQonBQDdAAASBQFfAAG6BQHhAABIBQVjBQKHAABWBQUrBQNFAABwBQPJAAAeBQTRBQSTAAG8AABEAAAKAACYBQnRBQmXBQlTBQkVBQjrBQcFAABwBQeHAABWBQgJAAAeBQiLAABOAADaAACYAABAAABEAABGAAAKAAAsBRRPBRQnBQ5XBQuHAABWBQwrAABQBQyRAABYBQ0TAABSBQ4dBQ3fAACKAADcAAAKBQ7RAABYBQ9VAABUBQ_TAABSBRPdBROfBRNjBRMhBRFFAAGwBRHLAAHeBRJHAABWBRLJAAAeAAAYAABGAADgAADcAAAKAAA2AAAEBSmbBSLPBRanBRXdAAASBRZRAABYAAAKBRydBRdRAAAQBRxFBRgTAABiBRwjBRjXAAGOBRvfBRuhBRnVAABeBRtHBRsJBRrLAADaAAHGAAGeAAHEAABGAADcAADgAAFKBSKRBSJFBSGXBSFTBR4hAACUBSEVBR7jAAGOBR9fAAG2BSDHBSCJBSBLAAAYAAI2AAIyAAI0AABAAABEBSIfAAG2AAEAAABuAAAKBSlnBSOdAAASBSkFBSjRBSgXBSfTBSeVBSdHBSWjAAG8BScJBSZLAAAYBSbhAABIAAA-AABmAABCAABAAABEBSihAABIAABGAAAKAAIKAAAsBTEPBTDnBSwXBSrRAABYBStTAABSBSvHAAGkAAEwBSyRAABYBTCdBTBjBTAfBS_hBS-FBS9HBS8JBS7LAADaAAD8AAEiAAEqAAAIAABGAADcAAD-AAAKAAA2AAAEBUhbBT4DBTXPBTWdBTVfBTMXAABaBTUjBTThBTQFAAAUBTSHAABgAAC4AABGAAD-AACqAABKBT3nBT2dBT1fBTujBTthBTeFAAAUBTgLAABcBTiHAABgBTkJAABkBTsXBTrRBTqTBTpVAACsAAAoAAAgAAAqAAC4AACSBT0hBTxFAAAUBTzHAABgAACuAACSAACqAABKAAAsBT-PBT9dBT8RAAAQAAAqAABKBUgnBUfdBUWXBUVVBUUTBUTRBUSFBURHBUKLBUJJAAAYAAAaBUQfBUPhBUOrAAAWAAAkAAA-AAA4AAAiAAIqAAAqAAAgAAAoBUefBUdHBUchBUbrAAAWAAAmAABGAAAiAAA6AABKAAAsBVHDBVGPBVFnBU4XBU3TBU2RBUpFAAACBU1VBUsHAAF6BU0dBUzfBUyhBUxjAACsAACuAACSAACqAABKAAAoAAAqAAAgBVEfBVDTBVCRBVBVBU-FAAACBVAHAAHgAAC4AAAoAAAqAAAgAAA6AAA2AAAEBVrPBVqnBVpHBVoTBVnJBVmfBVlhBVkdBVjFBVaLBVTjAADaBVZRBVYVBVXXAAAYAAD-AAAoAAAqBViXBVhRBVgVBVfjAACsAAD2AAAoAAAqAAD8AACIAABKAACSAACqAAG-AAAgAAHAAAA2AAAEBlSNBcjpBaUDBYXbBWuPBV5lBV0nAAAsBV2HAAAiBV4dAABqAACABWVHBV8nAABWBWSFBV_dAAAUBWBjAACGBWDhAACCBWRLBWQJBWHfAACEBWJXAADGBWLVAADCBWNRAAACBWPTAADEAACsAACgAAFeBWUdAABgAAAMBWtdBWYFAAAUBWsfBWbnAAASBWrjBWeJAABkBWgLAABcBWqhBWjXAABaBWlRAAAQBWnTAABiBWpVAABeAAAYAAAuAAAyAAAwAACABW2nBWxFAAGwBWzHAABWBW1dAAASAAAMBXmlBXPHBW6fAAE0BW8hAAEuBW-jAAEoBXAdAABgBXOLBXNFBXMJBXFXAAC4BXHRAAAqBXJTAAAgBXLVAAAoAACsAACgAAAMAACQBXlfBXSJAAEmBXULAAD6BXWFAACEBXkjBXjdBXihBXbXAAA6BXdRAAAqBXfTAAAgBXhVAAAoAAAYAAAuAAAMAAAyAAF0BYAdBXpFAAAUBXrHAABgBX_fBXuJAABkBXwLAABcBX-jBX9hBX8RBX7rBX6TBX5VBX4XAACsAAGmAAGoAAGqAABMAAIMAAAuAAAyAAAwBYWFBYVHBYEfAACEBYULBYHhAACCBYJjAACGBYTRBYSJBYRTBYQVBYPXAAAYAAD0AADwAADyAACgAADuAACQAACAAAAMBZTPBY2lBYbnAAAsBYdHAAAiBYfFAAIqBYjLBYifAAA4AAAwBY1dBY0fBYzjBYyhBYpXAAA6BYrJAAAaBYtRAAAqBYvTAAAgBYxVAAAoAAAYAAAuAAAyAAAwAAAMBZSnBY5FAAGwBY7HAABWBZRrBY-LAABOBZQfBZBJAAAeBZPjBZOdBZNhBZGXAABQBZIRAABYBZKTAABSBZMVAABUAAAYAAAuAAAMAAAyAAAwAABMAAA2BZ5lBZ0FBZXnAAGwBZhXBZedBZbHAAC4BZdRAAAqAAI4BZgHAAC4AACABZxdBZwjBZvhBZuHBZtLBZsJBZpRAAAqBZrfAADaAAG2AAGKAAGIAAGQAACUAAGOBZzRAAAqAAAQBZ4dBZ3RAAAqAAIgAAAMBaTnBZ8FAAGwBaSdBZ_HAABWBaRjBaQfBaPhBaOrBaFLAABOBaNXBaMRBaLTBaKVAACsAAGgAAGiAAIgAAGIAABMAAAuAAAwAAAyAAAMAAA2BcibBbNPBaylBaZnAAAsBabdAABqBadfAAC0BaxHBaghAAC2BawLBavFBakjAACyBauJBanXAAC4BapRAAAqBarTAAAgBatVAAAoAACsAACgAAAMAACQAACABbMnBa1dAAASBa3fAAG6BbLHBa6jAAHwBbKLBa9hAABIBbJFBbIJBbBXAAGkBbDRAABYBbFTAABSBbHVAABUAACsAACgAAAMAACQAACAAABsBcJlBbiXBbddBbSnAAASBbaFBbVHAAC4BbZjBbYfAAA6AAF0AAF4BbcVAAAoAADCBbhFBbgHAAC4AACAAAAMBb8FBb7jBbqnBbndAAASBbpHAAHwAACABb6HBb5LBb4hBb1dBbwVAAAoBb0JBbzfAADaAAFoAAF-Bb3RAAAqAAIEAAFyAAFmAAF6AAFsBcIHBcHdBcAnAAASBcGhBcFjBcEVAAAoAADCAAFsAAAuAAAMAADGBchnBcMdAAASBcgFBcfHBcQjAAHwBceLBcdJBccTBcbXBcaRBcXVAAAYBcZhAABIAAGCAAIEAAFsAAGYAACgAAFeAACAAAAMAABsAABoBitlBgkDBe1bBdWPBc_dBcqFAAAUBc-fBctHAABgBc9hBc8jBcxRAAAQBczLAABcBc1XAABaBc3JAABkBc5TAABiBc7VAABeAAAYAAAyAAAuAAAwBdVFBdUHBdDjAACGBdFRAAACBdTLBdIXAADGBdSJBdLfAACEBdNhAACCBdPVAADCBdRTAADEAACsAACgAAFeAACAAAAMBeGnBdvFBdadAAAUBduHBddjAACGBdtJBdsLBdhRAAFKBdjfAACEBdlhAACCBdnTAAIeBdpVAAFMBdrXAAFIAACsAAFeAACgAACABeFdBeEfBdzHAABgBeDhBeCjBd3LAABcBd5JAABkBd7RAAGUBd9TAAIWBd_VAAHSBeBXAAIYAAAYAAAyAAAuAAAwAAAMBeeHBeJfAAE0BedJBecLBebFBeOjAACGBeQdAAAUBeShAACCBeaXBeZRBeYTBeXVAAAYAABUAABSAABYAACKAAAwAAFiAAFkBe0fBezhBeyjBexdBekLAABcBemFAAAUBeoJAABkBewXBevRBeuTBetVAACsAABUAABSAABYAAGkAACAAAF4AAF2AAF0BfTPBe4nAAAsBfSHBfRFBfQJBfNLBe-XAADGBfARAAACBfCVAADCBfMdBfFTAADEBfLfBfKhBfJjAADaAAG8AABIAAG6AAASBfPTAADEAAIsAAIuAAA0AAIwBf9nBfoFBfXRAAFKBfndBfmHBfbXAAFIBflhBfkjBfjfBfiJBfhLAADaAAGIAAGKAAG2AAGOAACUAAI4AAAQBf8dBf7RBf4jBf3hBf2fBf1TBfyXBfxVAACsAAGgBf0HAAHEAAGQAAGiAAAwAAAuBf6HAAHEAAAyAAIgAAAMBgjdBgiHBghhBggfBgRjBgQFBgPJBgGLAADaBgOTBgNXBgMRBgLVAACsAABUAABYAAGIAABSAAIuAAA0BgfTBgeJBgdFBgcXBgbVBgaLBgZRAAAYAABYAAFeAABUAAGOAAA0AAGMAABSAAG6AABIAAIwAAASBisbBhPPBgonAAAsBhOdBhNfBhMhBg9jBguXAABaBgwRAAAQBgyTAABiBg0rAACmBg8FBg7HBg6JBg5LAADaAABOAAAeAABWAABwBg_RAAAQBhBrAACmBhLJBhKFBhJHBhILBhHTAABiAAHaAABOAABWAABwAAAeAAHUAAHYAACwBiFnBhudBhphBhmfBhjjBhWRAAGUBhYVAAHSBhiFBhhHBhgJBhdLAADaBhfXAAIYAAFmAAF-AAGGAAACBhlXAAIYAAFsBhoVAAHSAAGABhtXBhsVAAHSAAGCAAFyBh0hBhzHBhyRAAGUAAIEAACABiEHBiDFBiCLBiBJBiATBh_XBh-RBh9VAAAYAAGCAAIEAAFyAAGYAACgAAFwAAAMAACABirHBiqFBipfBiohBibjBiadBiZJBiOLAADaBiYrBiXRBiWTBiVVBiUXAACsAAFmAABUAABSAABYAABOAAAeAACwBinJBimTBilLBikRBijVBiiXAAAYAAFsAABUAABYAAFeAABSAAAeAAHUAAHYAAGwAABWAABoBj_DBi6bBi5HBi2PBi1FBi0dAAAUAABKAAAcBi4dAABgAABKAAB0BjaPBjZFBjYHBjTLBjSJBjBXAADGBjRnBjERAAACBjGVAADCBjQdBjJTAADEBjPfBjOhBjNjAADaAAG4AACSAACqAABKAAA2AACeBjXnBjWrAABwAAByAAA2AAB0AAAcBj-nBj9HBj8FBj7dBjwLBjvJBjuhBjljBjkfAADaAACqBjtTBjsRBjrVBjqXAAAYAAGOAAIiAAISAAGaAACSAACeBj6fBj5hBj4jBj3TBj2rAABwAAByAAH8AAFeAACSAACqAABKAAAcAAB0AAA2BlRbBkqPBkpdBkonBknfBkmhBkXjBkIXAABaBkKRAAAQBkMTAABiBkOrAAAWBkWFBkVHBkULBkTJAADaAACeAAByAAB0AAAcBklHBkaRAAAQBkcrAAAWBkkJBkjLBkiFBkhTAABiAAG4AAAcAAByAACeAAB0AACSAACqAABsAABKBlQnBlPHBlOFBlDLBlCJBlBTBlAdBk_fBk-hBk1jAADaBk3rAAAWBk9RBk8VBk7XAAAYAAFsAAGEAAHWAACSAACqAABKAAHkAACeBlNfBlMhBlLdBlKjBlJrAAAWAAByAAFeAABKAACSAACqAAAcAAB0AABsAABoBp-DBn5bBmcpBl9FBlgPBlZdAAAUBlfHBlcXAADGBlejAACGAAD-AACABlidAAAUBlkfAACEBlqjBlnnAAGwBlpLAAD2AACQBlshAACCBl8RBl7LBl6XBlxnAAGwBl5TBl4HBl3JBl2VAAAYAABAAACgAACAAABEAABGAACQAAAKBmbdBmAHAABgBmafBmFPBmEXAABaAADIBmHnAAASBmZjBmKJAABkBmYRBmNLAABcBmXXBmWhBmVlBmUTBmTVAACsAADMAADKAAAsAAAuAADIAAAGAAAyAAAwAAAMBm4PBmtFBmgdAAAUBmifAACEBmslBmpjBmmhAACCBmoHAACGAACABmrRAAACAAAKAABKBm3dBm2fBm1hBmyXAABaBm0HAABgAADIAAAuAAAwAAAMBnylBnVfBm8FAACEBnUdBnThBnQjBnBLAABcBnPnBnEHAABgBnGJAABkBnORBnNXBnMTBnLVAACsAADMAADKAADIAAAGAAHQBnSHAABgAAAyAAAuAAAMBnxnBnwFBnZdAAAUBnfjBnchAACCBneLAAD2AACQBnhhAACCBnvLBnuJBntRBnsHBnrTBnqVBnpXAAAYAABGAABAAABEAACAAAAKAACgAACQAAAwAAH-Bn4nBn3fBn2FAACEAAAcAACqAAAsBp9PBo0pBoVFBn-nAAGwBoARAAACBoUdBoFXBoEHAADGAADkBoTjBoSfBoRhBoQJBoLVAADCBoPLBoOHAADaAADkAAE-AADiAABGAADcAAD-AAAKBofnBocXBoZHAABWBobRAABYAAAGBoeHAABWAADIBozdBoyRBovXBokHAAF6BoujBotfBoshBorVBoqTAACsAADKAADMAAAuAAAwAAAyBoxHAAHgAADIAAAGAAAMBpwlBpRFBpMnBo5RAAACBo9XBo8HAADGAADkBpLfBpKhBpJjBpIdBpHJBpGLBpFHAADaAADkAAE-AADiAAAKAAD-AABGAADcBpQHBpPRAAACAAHiAAIwBpvnBpuRBpjXBpWHAAF6BpifBphhBpgjBpfdBpeVBpdTAACsAADKAADMAAAMAAAyAAAuAAAwBptfBpshBprjBpqdBppHAAHgAADIAAAMAAD-AAAuAAAwAAAGAAA0Bp8nBp7FBp6HBp1XAADGBp5fBp4RAAACAAAqAAA6AAB0AAAcAAA2AAAEBr-bBr9PBq4pBqddBqEnAAASBqGRAAAQBqcFBqXjBqKXAAGOBqWfBqVhBqUJBqPTAABiBqTLBqSHAADaAADkAADeAADiAABGAADcBqbXBqaTAABiAADgAAD-AAAGBqhnBqgRAABYAAAKBq3FBq2RBqzXBqmjAAGOBqohAACUBqyLBqxJBqwHBqvTBquVAAAYAABAAABEAACAAACgAAFeBq1fAAG2AAEAAAAKAAAMBrylBrZdBrUfBrRhBq-RAAAQBrOjBrBXAABaBrNnBrMFBrFTAABiBrLJBrKLBrJHAADaAADkAADeAADiAAAGAADmBrQTAABiAADgBrTRAAAQAADYBrYnBrXRAAAQAADcAAHYBrxnBrehBrdRAAGSAAAKBrwRBrhfAAG2BrvLBruFBrtJBrsTBrrHBrqXBrpVAAAYAABAAABGAACAAABEAACgAAAMAACQAAAKAACwBr8nBr7dBr6fBr5hBr4RAAAQAAAqAACSAACqAABKAABsAAAAAABo"⟩

def fixedEdgeWeights : List (List Nat) := [[65], [66], [129], [130], [258], [257]]


end FiniteTopology.R865TenTargetReplay.SplitMixed025_113
