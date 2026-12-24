module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_092
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 3, 3, 63, 63, 63, 63]

def facets : List Nat := [68, 72, 81, 82, 97, 98, 132, 136, 145, 146, 161, 162, 260, 264, 273, 274, 289, 290, 516, 520, 529, 530, 545, 546]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨325, ⟨[(6,0), (6,2), (7,0), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨390, ⟨[(6,0), (6,3), (7,0), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨402, ⟨[(6,0), (6,3), (7,0), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1105, ⟨[(6,0), (6,2), (7,0), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1170, ⟨[(6,0), (6,3), (7,0), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨21568, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨581, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨20800, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨21056, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨24960, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨25216, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨69952, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨69637, ⟨[(6,0), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨646, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨74880, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨74372, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨75916, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨195, ⟨[(6,2), (6,3), (7,2), (7,3)], [68]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨36869, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨71756, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨37184, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨22600, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨38976, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨24582, ⟨[(6,0), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨40966, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨70019, ⟨[(6,2), (6,3), (7,0), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨37956, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨37440, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨12480, ⟨[(7,2), (7,3), (8,2), (8,3)], [132]⟩⟩,
  .edge ⟨1347584, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨136268, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1380352, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨135496, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1445896, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨2233412, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2099269, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80, 96]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨2232325, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨137280, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2236422, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨394, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨70212, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1646592, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1613824, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1712136, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1311107, ⟨[(6,2), (6,3), (7,0), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨4456768, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1311875, ⟨[(6,2), (6,3), (7,0), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨1335299, ⟨[(6,2), (6,3), (8,0), (8,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨1311363, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨1311296, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨24594, ⟨[(6,0), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨4456453, ⟨[(6,0), (6,2), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨4718789, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2621637, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨2125, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨135181, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8913101, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨24586, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨249600, ⟨[(7,4,0), (7,4,1), (7,5,0), (7,5,1), (8,4,0), (8,4,1), (8,5,0), (8,5,1)], [145]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨4476928, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨798720, ⟨[(8,2), (8,3), (9,2), (9,3)], [260]⟩⟩,
  .edge ⟨73925, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1310725, ⟨[(6,0), (6,2), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨786624, ⟨[(7,2), (7,3), (9,2), (9,3)], [132]⟩⟩,
  .edge ⟨1597440, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1572882, ⟨[(6,0), (6,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨41157, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨139469, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1572874, ⟨[(4,0), (4,1), (6,1), (6,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨806930, ⟨[(6,0), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2379776, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨806922, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1158, ⟨[(6,0), (6,3), (7,0), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2190, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨12677, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨13445, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨12933, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨14477, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨41344, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨139656, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2359301, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8650765, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨786821, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨15974400, ⟨[(8,4,0), (8,4,1), (8,5,0), (8,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [273]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1573248, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨3900, ⟨[(6,4,0), (6,4,1), (6,5,0), (6,5,1), (7,4,0), (7,4,1), (7,5,0), (7,5,1)], [81]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨839714, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨57378, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1574016, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1311040, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨811328, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1345600, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨845888, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨811584, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1331200, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1311808, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨812096, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1573504, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1575048, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2359616, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2099334, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2194, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2210, ⟨[(6,1), (6,3), (7,1), (7,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨137347, ⟨[(6,2), (6,3), (7,1), (7,3), (8,1), (8,2)], [68]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨8652931, ⟨[(6,2), (6,3), (7,1), (7,3), (9,1), (9,2)], [68]⟩⟩,
  .edge ⟨135185, ⟨[(5,0), (5,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨135201, ⟨[(6,1), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8785920, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨786435, ⟨[(6,2), (6,3), (9,2), (9,3)], [68]⟩⟩,
  .edge ⟨12291, ⟨[(6,2), (6,3), (8,2), (8,3)], [68]⟩⟩,
  .edge ⟨2111621, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2375890, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1585157, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1310922, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1343714, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1310930, ⟨[(6,0), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨59520, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1335488, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨53474, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨20690, ⟨[(6,0), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1572870, ⟨[(6,0), (6,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨20682, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1593536, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨2117858, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2119744, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨860165, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨827397, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨925709, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨807296, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨12614, ⟨[(6,0), (6,3), (7,0), (7,2), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1605666, ⟨[(4,0), (4,1), (6,1), (6,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1607808, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8651080, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨53281, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨20497, ⟨[(6,0), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨73734, ⟨[(6,0), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨139278, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨21123, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨2117665, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2119811, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (8,0), (8,2)], [68]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨21635, ⟨[(6,2), (6,3), (7,0), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨2123904, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨25728, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨807552, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨841856, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨808064, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1323014, ⟨[(6,0), (6,3), (8,2), (8,3), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1605857, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1573073, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1343521, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1310737, ⟨[(6,0), (6,2), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨9461985, ⟨[(6,1), (6,2), (7,2), (7,3), (8,0), (8,3), (9,0), (9,1)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨139489, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨24785, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨9463936, ⟨[(7,1), (7,3), (8,0), (8,3), (9,0), (9,1)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨141440, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1585472, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨843809, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨811025, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨3215393, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨3672192, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4743168, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨4458627, ⟨[(5,0), (5,1), (6,2), (6,3), (7,1), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨69649, ⟨[(6,0), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨36897, ⟨[(6,1), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1085457, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨786758, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1323648, ⟨[(4,0), (4,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4718598, ⟨[(6,0), (6,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨4470912, ⟨[(5,0), (5,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1593347, ⟨[(6,2), (6,3), (8,0), (8,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨20489, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨139298, ⟨[(6,1), (6,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1586240, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1585728, ⟨[(4,0), (4,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨135394, ⟨[(6,1), (6,3), (7,2), (7,3), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨3215586, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨69842, ⟨[(6,0), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨3684416, ⟨[(4,0), (4,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨139282, ⟨[(5,0), (5,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨4718976, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4458560, ⟨[(5,0), (5,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1324160, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8925465, ⟨[(4,0), (4,1), (6,0), (6,2), (8,2), (8,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨4730897, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2634001, ⟨[(4,0), (4,1), (6,0), (6,2), (8,2), (8,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨37137, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8926016, ⟨[(4,0), (4,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4731200, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2634048, ⟨[(4,0), (4,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8913792, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2621824, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨24899, ⟨[(6,2), (6,3), (7,0), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨1708232, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [132]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1642688, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨1609920, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨3809280, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1587272, ⟨[(4,0), (4,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨13382, ⟨[(6,0), (6,3), (7,0), (7,2), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨12870, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2111558, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨14418, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,2), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨37062, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8664204, ⟨[(4,0), (4,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4469888, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1573187, ⟨[(6,2), (6,3), (7,0), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨856070, ⟨[(6,0), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨921618, ⟨[(5,0), (5,1), (6,0), (6,3), (8,1), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨823302, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1325200, ⟨[(5,0), (5,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1445904, ⟨[(5,0), (5,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨4329670, ⟨[(5,0), (5,1), (6,0), (6,3), (7,2), (7,3), (8,1), (8,2)], [65, 66, 80, 96]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨8913414, ⟨[(4,0), (4,1), (6,0), (6,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2621446, ⟨[(4,0), (4,1), (6,0), (6,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨37251, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,3), (8,1), (8,2)], [68]⟩⟩,
  .edge ⟨4456646, ⟨[(6,0), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8650958, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨15732480, ⟨[(7,4,0), (7,4,1), (7,5,0), (7,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [145]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1585161, ⟨[(4,0), (4,1), (6,1), (6,2), (8,2), (8,3), (9,0), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨787526, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨787014, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8652864, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨788558, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨12681, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8912910, ⟨[(4,0), (4,1), (6,0), (6,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨329, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨787589, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨787077, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨788621, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨12618, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,2), (8,2), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2359305, ⟨[(6,1), (6,2), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8650761, ⟨[(6,1), (6,2), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨73746, ⟨[(6,0), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨41283, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (8,1), (8,3)], [68]⟩⟩,
  .edge ⟨140099, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (8,1), (8,3)], [68]⟩⟩,
  .edge ⟨1642499, ⟨[(6,2), (6,3), (8,0), (8,2), (9,0), (9,3)], [68]⟩⟩]

def witnesses020 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨4481216, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨2384064, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨8675528, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨2646016, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨8937480, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨20867, ⟨[(6,2), (6,3), (7,0), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨2359683, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,3), (9,1), (9,2)], [68]⟩⟩,
  .edge ⟨865, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨74051, ⟨[(6,2), (6,3), (7,0), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨25667, ⟨[(6,2), (6,3), (7,0), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨25155, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨59459, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨1323392, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨860480, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨823680, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8663432, ⟨[(4,0), (4,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4469120, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2371968, ⟨[(4,0), (4,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩]

def witnesses021 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨74112, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨3219490, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1050209, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1573955, ⟨[(6,2), (6,3), (7,0), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨609, ⟨[(6,1), (6,2), (7,1), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1573443, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨2145, ⟨[(6,1), (6,2), (7,1), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨3672131, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨4456465, ⟨[(6,0), (6,2), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨827665, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨926528, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨827712, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8945861, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨1093, ⟨[(6,0), (6,2), (7,0), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨34885, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8933576, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨4739264, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨2642112, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [132]⟩⟩]

def witnesses022 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1384640, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨1351872, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨1450184, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨1312840, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4718915, ⟨[(6,2), (6,3), (7,0), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨2621763, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (9,1), (9,3)], [68]⟩⟩,
  .edge ⟨8913731, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (9,1), (9,3)], [68]⟩⟩,
  .edge ⟨73937, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨786770, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨856082, ⟨[(6,0), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨41234, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨4468754, ⟨[(6,0), (6,3), (8,2), (8,3), (9,0), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨2371590, ⟨[(4,0), (4,1), (6,0), (6,3), (8,2), (8,3), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8663558, ⟨[(4,0), (4,1), (6,0), (6,3), (8,2), (8,3), (9,1), (9,2)], [65, 66, 80, 96]⟩⟩,
  .edge ⟨8663936, ⟨[(4,0), (4,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨922496, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨856448, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "A58ZAX3NAG-BACPPAAGbAAA4AAIDAAAiABWFAAlnAAMlAAB-AAOfAAAkAAUdAARRAAAAAATJAAEMAAI0AAWRAAAAAAkJAAZjAADSAAbhAAAYAAjLAAeTAAAMAAgVAAAGAAiXAAIIAAB0AACuAABkAA7dAAslAAppAAB8AArHAAFWAACIAAufAAAkAA4jAAxHAABuAAzJAADSAA3pAA2RAAAAAAI0AABUAA6JAAEMAAFmABVpAA-lAAB8ABAfAAAkABEjABDHAABuAAByABUJABTLABIhAAAYABKTAAAMABSHABNXAABsABPRAAAAABRVAAAGAAB0AAByAACuAABkAACAABynABxdABalAAB-ABcpAAD0ABeRAAAOABgJAAEMABwfABjLAAEKABvjABmXAAAsABuhABpTAAAQABrHAAFWABtVAAAKAACqAAEOAAFYAAAwAAAuACOdACNpAB2lAAC8ACMfAB5LAAEKAB7JAAEMACLjAB-RAAAOACAXAAAsACCTAAAQACKhACFHAAFWACJvACIVAAAKAACqAAGoAAEOAAFYAAAwAADwAAAuADpFADUbACTDAADaAC5nACWlAAB4ACYRAAAAACapAADgACqXACfdACeHAAAqAABOAChfAAAkACjjAABKACpJACmhAAAYACoHAABsAABOAAAEAC4JACtdAAEMACvVAAAGACxTAAAMACzjAADSAC1hAAAYAC3fAAAkAAB0AAAEAC7RAAAAADTpAC-lAAB8ADEXADBfAAAkADDHAABsAABOADSJADHfAAAkADJTAAAMADLVAAAGADNjAADSADPhAAAYADRdAAEMAAB0AAAEAACoADWRAAAAADodADllADapAAB8ADknADdDAADYADhXADgHAAAqAABOADjJAAEMAAAEAACoADnfAAAkAACcAAASAFhDADsbAADaAEmdADvRAAAOAEJpADylAAC8AD0nAAFUAD4LAD3fAAEKAACcAD6JAAEMAD-XAD9fAAAsAACcAEATAAAQAEIhAEDHAAFWAEHjAEGVAAAKAACqAACeAAAeAElnAEMlAADYAEWXAEPLAAIIAERHAAAqAETJAAEMAEVfAAAsAACcAEkhAEZJAAEMAEdLAEcfAAEKAACcAEfTAAAQAEhHAAFWAEjVAAAKAACqAAH8AACoAFEnAFDRAEqpAAGaAEslAADYAFAXAEvfAAAoAE_TAEyLAAHmAE0hAAAWAE-VAE3jAABKAE5rAAIqAE7tAAIoAE9vAAIsAACmAAAcAAAUAFCfAAAoAADoAAASAFgpAFfRAFIlAACyAFKfAAAoAFeXAFNLAAIIAFPhAAAWAFdVAFcTAFTHAAHCAFVJAAAGAFbrAFatAFZvAAGyAAHgAAFCAAHeAAAUAAAcAADoAAASAACAAG5bAGUnAGTRAFmlAAB4AFodAAAOAFqpAAE4AF-JAFtfAAAoAFvjAADSAFxrAAFyAF9TAF0LAAHmAF8XAF3hAAAWAF5tAAFwAF7vAAF2AACmAADIAAAaAGSXAGBfAAAoAGDLAAIIAGRVAGGjAABKAGQTAGJhAAAWAGLrAAF6AGNtAAF4AGPvAAF2AACmAAAaAAAIAADKAAACAG4RAG3pAGYlAACyAGuXAGbdAAAOAGdfAAAoAGfLAAIIAGtVAGiHAAHCAGkJAAAGAGsTAGrrAGqtAGpvAAGyAAHAAAFQAAGqAAAaAACQAG2JAGxfAAAoAGzdAAAOAG1HAAHCAACSAADKAADwAAACAG9dAG8RAAAOAAACAAAuANolAJjPAHCbAAA4AImDAHFnAAB-AH1pAHIdAAC8AHKRAACyAHUXAHNfAAAsAHPHAADiAHRJAADKAHTtAAFqAAFCAHkFAHXVAACQAHZTAAAaAHbfAAA6AHhjAHeHAABCAHgtAAGmAAFCAHjhAAA-AAB0AHmJAADmAHoHAADiAHqfAAA6AH0vAHtjAADWAHvTAABiAHxVAAC-AHzhAAA-AAB0AAHgAIldAH4RAAAOAIGXAIBFAH8HAAAqAH-rAACMAIAfAAAsAABUAIDJAADKAIFfAAAsAABUAIUFAIJVAAAKAILTAAAQAINrAACMAITjAIQtAAB2AISfAAGUAABUAAGIAIWJAADuAIYrAACMAIkjAIjfAIcTAAAQAIeLAADsAIgVAAAKAIiHAADyAACqAABUAAGIAACAAIonAAB-AJEpAIrdAAC8AJDFAIufAAA6AIyjAIxHAABCAAByAI0RAACyAJCJAJBHAI4XAAImAJALAI7TAABiAI9VAAC-AI_hAAA-AAB0AACuAAByAABkAAAuAJidAJhFAJIRAAAOAJgfAJLXAAAsAJZjAJOVAAAKAJQTAAAQAJYhAJTrAACMAJVtAAB2AJXvAADWAAGyAABSAJbTAAAQAJfJAJerAACMAAGIAACCAABUAADwAACAALXbAJmnAAB4AKeDAKHpAJqRAACyAJsFAAEkAJudAAC8AJ2XAJxfAAAsAJzjAABKAJ1tAAFqAAFoAJ-jAJ5JAAFmAJ7TAABiAJ9vAADWAAF8AKATAABiAKChAAA-AKEVAAC-AKGfAAA6AAB0AKdRAKKFAAECAKMdAAAOAKaXAKPfAAAoAKRjAABKAKTtAABaAKVhAAAWAKXvAAG6AKZrAADGAACmAKcfAAAoAAEGAACoAK8pAKhRAACyAKrXAKqFAKldAAC8AKnfAAAsAKpHAAImAABOAAACAK7FAKudAAC8AK6JAKxTAABiAKzjAAGkAK1VAAC-AK3fAAA6AK5hAAA-AAB0AAAEAAACALWRALRXALQFALBdAAAOALDfAAAoALPHALGjAABAALIhAAAWALKtAABaALMvAAEIALOrAADGAACmAACIAADwALVFALUfAAAoAAEGAADwAACoAMhdALaRAAAOAMEDAMBnALepAAC8ALsFALlXALiHAAAqALkfAAAsAACcALnTAAAQALpVAAAKALrhAAGcAAAcALwXALvfAAAsAACcAMAhALzJAACKAL_fAL2TAAAQAL-jAL5VAAAKAL7HAACOAL9LAACsAACqAAE2AACcAAH8AMDpAAC8AACoAMGpAAC8AMgnAMNXAMMFAMLfAAAsAACcAAACAMfFAMeJAMdjAMSVAAAKAMchAMVTAAAQAMXrAACMAMZtAAB2AMbvAADWAAGyAAAcAAE2AAAEAAACAACoANFDANAnAM_RAMmFAAFMAMopAACyAM6XAMrfAAAoAMthAAAWAMvjAABKAMxtAABaAM5TAM4VAM1vAAG6AM3rAADGAACmAAAcAAAUAM8hAAAWAM-fAAAoAADoAAASANEpANDRAACyAAASAACAANnRANIpAACyANmnANhXANgFANNfAAAoANPjAABKANRhAAAWANfJANeLANdVANWtAABaANcHANZvAAEIANbTAACqAAAUAAByAAAcAACuAABkAAAuANlFANkfAAAoAADoAAAuAACAAAASARQPANrbAAA4AQXDAO0nAONFANwpAADwANyRAAACAN4dAN1HAADyAN3rAAGqAAHMAN-XAN7fAAAsAN9JAADKAAEsAOATAAAaAOCVAACQAOEtAAFQAOMJAOHrAAGqAOLvAOKHAAHAAAHMAAGyAAEsAOzpAOQdAAD0AOSRAACoAOcXAOVHAACIAOXfAAAsAOZJAACCAObrAAFAAACgAOeHAACIAOgJAACCAOyrAOjfAAGGAOxtAOwvAOnhAAGEAOpTAADCAOrVAACwAOvLAOujAAFeAAB0AACqAACiAABmAACgAAB8APmFAPFdAO4RAAACAPAXAO7HAAAqAO9fAAAsAO_JAADKAAIOAPCfAAGUAPEJAADuAAIOAPHfAAGUAPlJAPkpAPLRAAACAPNXAADKAPPVAAAIAPRhAAFiAPZHAPYLAPVjAAFeAPXTAAAaAAB0AAE6APjrAPivAPhLAPejAAFeAPgTAAAaAAB0AAE6AAHOAAHMAABUAAE8AQAdAPpHAADyAPrJAADuAP_fAP-pAP9rAPwLAADsAPyRAAAOAP0XAAAsAP2TAAAQAP8tAP7vAP6VAAAKAACqAACiAABmAACgAAB8AAD8AQWpAQVJAQKHAQFRAAAEAQHXAADKAQJhAAFiAAD6AQUrAQTvAQSfAQPXAAAsAQRhAAFiAAD6AAD8AACiAACgAAE8AAB8ARPnAQ2dAQbpAAD0AQ1FAQeRAAAOAQ0JAQhrAAIeAQzHAQkXAAAqAQmTAAAQAQoVAAAKAQuLAQrtAAIcAQtvAAIaAAGyAQwtAAIcAQyvAAIaAAGyAAHMAAEsAAB8AROpARNFAQ6fAAGGARMHAQ9RAACoARLJARAjAAGCARCXAADEARKLARFTAADCARHVAACwARJhAAGEAAB0AACuAABkAAByAAAuAABeAADYAVwDAS_bASIFARxnARWpAADwARYdAAAuARaRAAECARcfAAAwARijARfrAABMARhHAAEQAAHMARwJARlhAAEOARnrAAGqARtvARqTAAGOARsHAAHAAAHMARvtAAFQAACmAAEsARzRAAECAR1dAAAuASHpAR6jAR5rAABMAAF-AR8TAAGOASGrAR_XAAGQASBhAAEOASDVAAGMASFfAAAwAAB0AAF-AACoASmnASlpASMdAACAASORAAE4ASQHAACIASkrASTJAACCASVfAABUASXjAAGIASjtASivASbhAABSASdTAAFcASfVAAFaAShXAAFkAAB0AACiAABmAACgAAB8AS-RASpHAAHKAS9pASsdAAAOAS8XASvJAAGSASxfAAAoAS7rAS6tAS5vAS4TAS3VAAGyAAHEAAHGAACiAABmAACgAAHIAAB8AACkAUxnAT8FAThdATERAAAOATaHATHpAACIATJXAAAqATLVAAAKATNTAAAQATZhATQtAAFQATYJATXfATUrAAGqATWvAAHAAAGyAACcAAEsAAAcATgfATdTAAAQATfrAAGqAAHMAACcAT7RATkfAAAoATmpAADwAT6XAT3HATqhAAAWAT2VATtjAAA8AT1JAT0TATxvAAGoATzLAACqAAEqAAAUAAEsAAAcAT5rAAGqAAHMAADoAAASAUYdAT_RAAAOAUDHAUCpAACIAAB8AUHXAUGfAAAsAACcAUXhAUWpAUVfAUMTAAAQAUUjAUTrAUSvAURtAACmAABmAACiAACgAACeAACcAAB8AAAgAUwRAUvpAUcHAACIAUsXAUffAAAoAUrrAUqvAUjhAAAWAUpTAUoVAUntAAGyAABmAAAcAAAUAACiAACgAUufAAAoAADoAAB8AAASAVLdAU0RAAAOAVKFAVJpAVIfAU5XAAAsAU7TAAAQAU9VAAAKAVHhAVGjAVFrAVEtAVDvAACmAAF8AAFoAAF-AAE2AAAcAACcAACoAACkAVvpAVuRAVrFAVQfAAAoAVqXAVfHAVUhAAAWAVeVAVXjAAA8AVdJAVcTAVbLAACqAAE6AAAUAAE8AAAcAVprAVoVAVnvAVmTAVltAAGyAAFCAAAUAAHOAAEcAAHMAADoAVtfAAAoAAD8AAASAACAAXqFAWxRAWWbAWVnAV2pAAE4AWMXAV5dAAAOAV7fAAAoAWJHAV-jAABAAWAhAAAWAWIJAWHTAWGLAWFVAACqAABcAAEqAABgAAEsAWLrAAF6AAHMAWOdAAAOAWUJAWRfAAAoAWTtAAF4AAFEAADKAADYAWYdAAAOAWwpAWrXAWcfAAAoAWqHAWfjAABAAWpJAWihAAAWAWoLAWnVAWmTAACqAAAUAAAcAACuAABkAAByAWvJAWufAAAoAADoAABkAABeAXLbAXKnAXJpAW4XAW3HAAGKAABOAW6dAACAAXIJAXHHAW-VAAFaAXATAAFcAXCjAABWAXEfAABUAXGhAABSAAB0AABOAAAEAABYAADYAXpdAXopAXRXAXQHAAAqAABOAXnJAXmHAXVVAAAKAXlhAXYTAAAQAXknAXjjAXifAXhrAXgtAXfvAACmAADQAAFEAAHkAACcAAE2AADYAAAcAABOAAAEAABYAAASAX2nAXxbAXwpAXvRAAE4AAACAAB8AX1dAX0RAAAOAAACAAAuAADYApRBAeUlAbNPAY0bAX9DAADaAX_nAAB4AYVFAYCpAAB8AYUHAYFRAACUAYHdAAFWAYJjAABuAYLhAAAYAYNrAACgAYPtAABmAYRvAACiAYTfAAAkAACmAACIAYzpAYYdAAC8AYaRAAHwAYcJAAEsAYeVAAFsAYkHAYhjAABCAYjrAAHMAAGqAYmfAAA6AYyvAYpjAADWAYrTAAFOAYthAAA-AYxXAYwtAAFSAAFQAAB0AAHAAADwAaEDAY3nAADYAZhpAY6dAAC8AY8FAAB8AY-JAAEsAZARAABYAZSLAZDfAAA6AZFXAADMAZHjAADUAZRrAZKhAAA-AZMHAAHMAZOTAABgAZQVAABcAAB0AAHeAZYHAZVjAABCAZXrAAHMAAHeAZgvAZbXAADQAZdTAABgAZfVAABcAACqAAHgAaDdAZwFAZlrAACMAZnRAAACAZvjAZqJAADSAZsHAABuAZufAAAkAABUAAGIAZyJAAEMAZ0rAACMAaCjAZ3RAAHiAZ5XAADOAZ7LAADUAZ9HAAFWAZ_TAAESAaBVAAEYAACqAAGIAACAAbAnAanFAaIpAAB8AaSdAaLRAACkAaNJAAEMAaPrAACMAaRfAAAkAAI0AaURAACkAamJAaXjAADSAalHAaahAAAYAacrAACgAakLAaffAAAkAahtAABmAajvAACiAACmAAFYAAByAABkAa_dAaqpAAC8AasRAAEAAauJAAEMAa-fAaxLAAEKAa9jAa8hAa1HAAFWAa3TAAEeAa5VAAEiAa7XAAEgAACqAAEOAAFYAAAwAAAuAbGpAbDFAAB8AbFdAAC8AAAuAbMFAbLdAbKJAAEMAACCAACAAADwAcPbAbQDAADaAbSnAAB4Ab2pAbVFAAB8AbXJAAEsAb1RAb0rAbbdAACMAbdHAAHMAbzXAbyVAbxvAbsLAbjfAAA6AblhAAA-AbnjAADUAbrTAbqtAAGyAAFQAAAaAbwTAbvtAAGyAAFQAAAaAAHAAAAIAACSAAGqAAACAcOFAcNJAcMHAb7rAACgAcLRAb-fAAAkAcAjAABuAcKXAcDdAAEMAcFhAAAYAcHtAABmAcJvAACiAACmAAEGAACoAACIAACCAADwAdTdAcSpAAC8Ac0nAcVDAADYAcfFAcYJAAEMAcejAcbrAABIAcdhAAAYAAHQAAFmAchJAAEMAczRAcyjAcxhAcmLAADUAcwXAcvVAcqHAAFWAcuTActfAAB0AAAwAAAaAAAIAADKAAEOAAFmAAACAdODAc3rAACMAdNRAdMjAdLfAc8JAADSAc-FAAAkAdALAADUAdKhAdDHAAFWAdJXAdITAdHVAAB0AACwAADCAADEAABSAABUAAGIAACoAdSFAdRJAAEMAACCAADwAd1DAdWnAADYAd0pAdZfAAA6AdzRAdcFAAB8AdeJAAEsAdghAAA-AdyXAdxTAdwVAdnHAdmrAAHMAAHeAdvvAdqjAADWAdurAdttAAGyAAFCAAHeAAHgAAAcAAAUAADoAAASAACAAeTFAd4pAAB8AeSnAeRJAd8jAADSAd-fAAAkAeQRAePXAeChAAAYAeOHAeNLAeMVAeHrAACgAeJtAABmAeLvAACiAACmAAAcAACuAAByAADoAAASAABkAACAAAAuAlkPAgtbAeYDAADaAfunAfBpAecRAACoAeedAACAAegFAADgAeoXAejHAADEAelfAABUAenrAAFAAADGAfAtAerJAAFwAetHAAG0Ae_vAewVAACwAe8LAezfAABUAe7rAe2hAABSAe4jAADUAe6TAADCAAB0AADGAe-TAADCAACqAAEIAABaAftRAfEdAAASAfGFAACUAfaJAfJfAACcAfZXAfMjAADSAfOhAAFGAfQrAAFyAfStAAFoAfYvAfVHAAFuAfXTAAF8AABiAACmAAC2AfqXAfdjAAE2AfffAACcAfhhAAH8AfpTAfkrAAF-AfmtAAFoAfovAAF8AACmAABiAfsfAACcAAC2AACyAgSFAfxRAACUAgRpAgAXAf3dAf2rAADcAADGAf5hAAAYAf7jAAE2Af9fAAAkAf_rAADcAADGAgQJAgDhAAAYAgFdAAEMAgHfAAAkAgJjAADSAgPtAgMTAACYAgOVAACWAAB0AABaAAIwAACyAgsRAgrpAgWdAAASAgYHAAG-AgqXAgbfAACcAgdhAAH8AgfjAAE2AgpTAgoVAgnrAgmtAglvAAGyAAHAAAFQAAGqAAG2AAG4AAG8AADwAAFMAi5DAh8nAhfpAgyRAACoAg0FAADwAhAXAg3JAACCAg5dAAFUAg7LAADMAg9HAACIAg_rAAFAAADGAhCJAACCAhEdAAFUAhetAhVLAhIfAAEEAhKhAAHWAhMHAACIAhUvAhPTAADCAhRVAACwAhTjAADUAAB0AAEIAhXHAACIAhdvAhaTAADCAhcVAACwAACqAAEIAABaAh7RAhiFAAACAhkJAAAEAhmdAAHiAh4XAhpLAADMAh3TAhsfAAGsAhuhAAAyAhwjAADOAhyrAAF-Ah0tAAFoAh2vAAF8AACmAABiAh6fAAGsAAC2AACyAiYRAh_dAAHiAiXpAiCFAAACAiEJAAAEAiUXAiHLAADMAiJHAABOAiTTAiSVAiRrAiQtAiPvAAGyAAHgAAFCAAHeAADAAAC6AiWfAAGsAAC4AACAAi4dAi3pAicJAAEMAikFAihXAigrAADIAADGAijfAAAkAAISAioLAinfAAEKAAISAisXAirrAAEWAADGAi2tAivHAAFWAi1vAiyTAAESAi0VAAEYAACqAAEIAABaAACyAAC0AkjnAjupAi9RAACoAjXJAjAfAAFKAjWFAjDjAADSAjFdAAEMAjHhAAAYAjLXAjKHAADEAAByAjVLAjUtAjTHAjQTAADCAjSVAACwAAB0AAByAABaAACuAAAwAjbFAjafAAAkAAI0AjtdAjsfAjfLAAEKAjhXAAEGAjrjAjqhAjptAjovAjnrAACmAADGAAG6AABaAAEOAAFYAAAwAAAuAkiRAkNFAkEJAjzfAAAkAj1jAADSAj3dAAEMAkDXAkCLAj7hAAAYAkBTAkAHAj_VAACqAAC-AAByAABiAACuAAC2AkMjAkLdAkILAADUAkKhAAAYAAHQAABkAAFmAkhdAkQJAAEMAkgjAkTLAADUAkfhAkcXAkbTAkaVAkZfAAB0AAAwAAC-AABiAkeHAAFWAAImAAEOAAFmAAAuAACyAlLFAk0dAkxpAkoJAAEMAkwRAkvjAksLAADUAkuhAAAYAAHQAAFmAAIwAkzJAAEMAACCAlKpAlJRAlIJAk5fAAAkAk7jAADSAlHLAk-hAAAYAlGXAlFHAlETAlDVAACqAADAAAC6AAByAAC4AACuAABkAAC0AACAAljdAlipAlhRAlQJAAEMAlgjAlTLAADUAlfhAlWHAAFWAleXAldTAlcVAlbfAAB0AAAwAAG2AAG4AAG8AAEOAAFmAAFMAADwAAAuAnAbAlnDAADaAm_nAmcpAlrFAADgAl7JAludAACAAl6RAlxfAABUAlzHAAG0Al5XAl2hAABSAl4tAAFwAAGuAACSAAACAl9HAAG0AmbRAmaXAmBdAACAAmZVAmYrAmRLAmGfAABUAmIhAABSAmKjAADUAmQTAmPtAmOvAAGyAAGwAAGuAAAaAmXTAmWtAmVvAAGyAAGwAAGuAAAaAADeAAAIAACSAAACAm-JAm9RAmyFAmhfAAAkAmxHAmkdAAEMAmmjAABuAmwXAmphAAAYAmvLAmuTAmtVAACqAAC-AABiAADkAAC2AADiAm8HAm1dAAEMAm3fAAF0Am7XAm6tAAFwAAGuAAC2AADiAACyAADmAAB-AoOdAnppAnGDAnFnAAFUAAB-AnUFAnJJAAEMAnTRAnSjAnNLAADUAnRXAnQhAAAYAAHQAADKAAFmAAAEAnoRAnXJAAEMAnnXAnmnAnlhAnkjAndLAADUAnjVAniTAnhfAAB0AAAwAAAaAAAIAAFmAAEOAAB-AADKAAACAoNnAoEDAoDRAoCfAnvFAAAkAnxJAAEMAnzLAAEKAn_XAn-hAn3HAAFWAn9TAn8VAn7jAAB0AAIkAAC-AABiAAIgAoBHAAFWAAImAAIiAACyAoIFAoHJAAEMAADmAoMRAoLJAAEMAADmAAACAAB-ApQnAo3DAo2pAoTFAADwAo1RAoWJAACCAowXAoZhAAHWAovTAouVAodHAACIAonLAogfAAEEAomrAoltAokvAAGyAAHcAAHYAAHaAotrAostAorvAAGyAAHcAAHYAAHaAAAcAAAUAoyhAAHWAo0HAACIAAAgAAASAADqApPFApOpApNJApMRAo9fAAAkApLXApAjAADSApChAAAYApKVApJLApIHApHTAACqAAAUAAByAACuAAAcAADoAAASAABkAADqAAAuAAB-AzdlAvePArFbApWnAAB4AqSDAp1FApaRAAACApcdAAAuApoXApfpAAEkAphjAAE2ApjVAACQAplTAAAaApnLAADMAAHmApqVAACQApsTAAAaAp0LApvjAAFYApxhAAEOApzfAAAwAAB0AAHmAqRRAp4JAAAEAp6dAAASAqQVAp9pAAFsAqNXAqAtAAFSAqCjAAE2AqEhAAAcAqMTAqHvAAI8AqJfAACcAqLrAAH6AACmAAAMAqPHAABOAABsAAAGAAAAAqspAqVRAAHwAqrFAqYdAAC8AqaTAAFOAqcVAAFsAqqLAqhjAqgJAAGkAAAGAqpJAqkXAAGiAqmfAAA6AqohAAA-AAB0AAAGAAHmAAAAArERArDFArCVAqxdAAASArBHAq0hAAAcAq2vAAGWAq4tAAGYAq6fAACcArALAq9jAACeAq_rAAH6AACmAAEEAACIAAICAADwAAGaAtnDAsEnArnFArKpAADwArMRAAACArWdArPTAAAaArVLArSJAACKArUVAACQAAAGAAHmArYTAAAaArmLArbXAADMArdVAACQArlJArghAAGcArijAAGeArkfAAGgAAB0AAAGAAHmAsDRArqpAACoArsdAAEAAruJAAAEAsCTAr_XAr-VArzjAAI-Ar1fAAH0Ar3hAAJAAr5rAAF-Ar7tAAFoAr9vAAF8AACmAAAGAsBfAAH0AAIYAAAMAAAAAs0FAsdpAsIdAAC8AsKRAAACAsOXAsNHAACSAAHCAsQTAAAaAscLAsTVAACQAsbHAsWjAABCAsYfAAA6AsahAAA-AAB0AAHCAAHmAszdAsgRAAACAskXAsjHAACSAAHCAsmTAAAaAsyLAspVAACQAsrrAACMAsxjAsutAAB2AswvAADWAAGyAAGIAAHmAACAAtOpAs3dAAC8AtJXAs6JAADKAtIRAtHVAs-HAABOAtGTAtFvAtErAtDtAAGyAAFCAAHeAAHgAAAMAAAGAAAAAtNHAtMRAABOAAAAAABsAtmdAthXAtgRAtTJAAAEAtfVAteTAtbjAtafAtZhAAB0AABSAABUAtdHAABOAABWAAAMAAAGAAAAAtlRAtkHAABOAABsAAAAAACAAuhnAuARAtrdAAEAAttpAACoAt_FAt-TAt9JAtyfAAH0At8LAt1jAAI-At7HAt6VAt5XAACqAAHuAAHqAAByAACuAABkAAHsAAAuAugdAuDpAAC8AufFAuGTAAEeAueLAuXJAuWfAuVjAuMVAAEiAuOXAAEgAuQrAACMAuStAAB2AuUvAADWAAGyAAHUAAHSAudfAucjAubVAAEiAAAGAAFmAAHSAAHmAAAAAAGAAu5pAukdAAC8Au4FAu3RAu2JAupjAAGkAu1LAu0HAutfAAA6AuzTAuyVAuxXAACqAAHuAAHqAAHsAAByAAFYAABkAAGAAAAuAvddAvcFAvbRAvaJAvLLAvArAACMAvKjAvJTAvIVAvHXAvGHAACqAACIAAIKAAICAAIGAAGIAvZTAvYjAvXfAvQrAACMAvWXAvVhAvUVAAB0AAICAABSAAIIAABUAAFYAAIEAACCAAGaAADwAACAAzcDAw5bAvinAAB4AwAFAvlpAAEkAv_JAvodAAAuAv-RAvrfAAAwAvtjAAFmAv9XAv8TAvxhAAEOAv7LAv6VAv1rAAI4Av3tAAI2Av5vAAI6AACmAACwAAEmAADCAAEGAACoAAEoAwmpAwlRAwQJAwFdAABkAwHjAAFmAwJfAAA6AwPXAwMhAAA-AwOtAAI2AABoAAIYAwSdAAC8AwkVAwhXAwgTAwdvAwYjAADWAwcrAwbtAAGyAABoAABqAwffAAA6AAIUAAAMAwjfAAA6AAIYAAAGAAAAAw4RAw3JAw0XAwrdAABkAwzTAwufAAI0AwwjAAFmAwytAAI2AABoAAAMAw2fAAI0AAEGAAEoAAAAAyFnAxgFAxDdAw-pAAC8AxAJAACKAxChAAGcAAIuAxFpAADwAxfRAxeJAxbXAxKhAAGcAxaTAxNvAAGoAxZVAxYLAxRfAAGgAxTjAAGeAxVrAAGqAxXtAAFQAACmAAEuAAAcAAAUAxdjAAGeAAE2AAEyAAASAx2dAx1hAxkpAAA-AxmJAACKAxoHAACOAx0RAxzXAxyVAxxjAxwTAxvfAAB0AACEAAAMAACGAAAGAABsAAAAAAB6AyEhAx5pAAA-Ax_XAx-RAx9JAAIyAAEyAAAAAyDRAyCJAAIyAAEyAAAAAAB6AyppAyIdAAC8AygFAyfRAyeJAyNjAAGkAydXAycTAybVAyaLAyTHAACqAyZrAyYtAyXvAAGyAAHgAAFCAAHeAAEwAAEcAAAUAAE2AAEyAAASAyoRAylXAykhAAA-AAB6AynfAAA6AACEAAAAAzbdAzGFAzFRAy8XAy7VAy2jAy1TAy0fAyzhAAB0AABSAABUAADCAy6LAy5rAACMAAGIAAEwAACwAzEjAzDfAzCVAzBrAACMAAFAAACwAABUAAE2AACoAzaRAzVXAzUhAzTfAzSTAzRVAzOjAAB0AzQrAACMAABqAACwAAAMAABUAABSAzZfAzYrAACMAABGAABUAAAAAACAAAAiA3nPA1kRA0ZDAziFAAACAz-bAz9pAzmnAACoAz6XAzpJAAAEAzrdAAASAztHAABOAz5VAz4rAzxLAADMAz3TAz2tAz1vAAGyAACiAABmAAAMAACgAAAGAz8HAABOAABsAAB8A0CnA0BpAACoAAB8A0YpA0VXA0GJAAAEA0UdA0JHAABOA0TVA0SrA0RtA0QvA0PTAAGyAAAMAACiAABmAACgAAAGAAE8A0XHAABOAABsAAB8A0_bA0-nA0dpAACoA01XA0gdAAASA00FA0zTA0khAAAeA0yJA0vHA0ojAACeA0qfAACcA0uLA0tVAACqAAC-AAEqA0xrAAF-AAHMAAEsAABiAAB8A09FA04dAAASA08TA07fAACcAAC2AABiAAB8AADYA1jnA1CpAACoA1iFA1hJA1gdA1ZXA1YTA1JrAAF-A1XHA1OLA1NVAACqAAC-A1WVA1VfA1UhA1TjAAB0AAFYAAH-AAEqAAC-AAHMAABiA1fLA1eHA1dtAAFoAAFqAAImAAIIAABeAAEsAAB8AADYA2kDA2jFA2CbA2BpA1qnAADwA1uXA1tHAACSAAHCA2AHA1xdAAAuA1zhAAEOA11jAAEQA1_tA14TAAAaA1-LA17VAACQA19fAAAwAAB0AAHmAABaAAHCAACyA2GnA2FpAADwAACyA2ipA2hdA2MXA2LHAACSAAHCA2gtA2fHA2QTAAAaA2eLA2TVAACQA2dfA2chA2bjA2arA2ZvAACmAAG6AADGAAIQAAHyAAISAAHmAAHCAABaAAC0AACyAAAAA3mnA3DbA3CpA2tXA2qdAACAA2sHAADEAAHCA3BFA2wdAACAA3AHA2zTAADCA2_LA2-tA23VAACwA25jAABWA27fAABUA29hAABSAAB0AABaAAHmAAHCAAAAAACyA3lFA3kpA3jdA3iHA3JXAADEA3htA3gLA3ZJA3OTAADCA3YfA3XhA3WjA3VrA3UvAACmAAG6AADGAAHUAAHoAAHSA3ffA3ehA3dVAACwAAAGAAHQAAHSAAIIAABaAAHCAAGAAACyAAAAAADYA57DA44bA4TFA4SnA3tpAADwA4FHA3wdAAAuA4EJA3zjAAEQA4DRA32fAAAwA4CXA4BTA36hAAEOA38vAAGoA4ALA3_VAACqAAC-AAEqAABiAAC2AACyAAEsA4RRA4QJA4JdAAAuA4LfAAAwA4PXA4OrAAGqAAHMAAC2AAEsAACyAAB-A43nA42pA4XHAACIA41rA4aJAACCA40tA4ddAACAA4zvA4qLA4hfAABUA4pRA4oVA4nXA4mTAAGyAAAMAABsAAAGAAAAA4yRA4xXA4wTA4vVAAGyAAAGAAAMAABsAAAAAACiAABmAACgAAB8AAB-A56nA5fFA48pAADwA5edA5dRA5UXA5TJA5STA5PHA5OVA5FLAACqA5NfA5IvAAGoA5MhA5LjAAB0AAEwAAIgAAEqAAC-A5RrAAGqAAHMAABiAAEsA5cHA5bLA5aJA5ZvAAHAAAG6AAEsAAIIAAImAACyAADqA55pA5iHAACIA54RA53XA50dA5zhA5yrA5xvA5qJAACCA5wtA5vVA5uTAAGyAAAMAAAGAABmAACiAACgAAB6A52JAACCAAEyAABsAAAAAAB8AAB-AAAiBcCNBKpBBAelA8VPA6CDAAAiA7GbA6FnAAB-A6hFA6IpAAB8A6gHA6LRAAAAA6NXAABsA6RdA6QJAAEyAACCA6ThAAB6A6VrAACgA6XvAACiA6fJA6atAABmA6cVAAAGA6eTAAAMAAGyAACCAACIA7FpA6kdAADqA6mRAACyA6wXA6pHAAImA6rLAAIIA6tJAAEsA6vvAAG6AAHAA6yJAAEsA60TAABiA64HA63rAAHMAAGqA66VAAC-A7ELA69fAAEqA7DvA7AhAAIgA7CjAAEwAAB0AAGoAACqAADwA7sFA7JnAAB-A7LpAAB8A7rHA7OrAACgA7qJA7RtAABmA7pdA7UvAACiA7eLA7XRAAAAA7ZXAABsA7bTAAAMA7dVAAAGAAGyA7ofA7hRAAAAA7jVAAAGA7lXAABsA7nTAAAMAAGyAABUAACAAACCAACIA7unAAB-A8UpA79HA7yRAACyA70JAAEsA78dA77fA74XAAC2A76rAAHMAAGqAAAwAAAuA8TdA8AJAAEsA8SjA8DRAACyA8RfA8GXAAC2A8ITAABiA8QhA8PvA8MLAAEqA8OVAAC-AACqAAGoAAEOAAAwAAEQAAAuAADwA-ZRA9aDA8ZnAADYA89bA8cFAAAAA8epAACyA8gdAAGAA8iHAAHCA88XA8ltAABaA8nLAAIIA8vJA8qfAAHSA8shAAHQA8uVAAAGAACwA87TA8yfAAHSA80hAAHoA82jAAHUA84rAADGA86vAAG6AACmAADCAADEA8_pAACyA9VXA9CFAAAAA9UdA9FHAAHCA9TTA9ILAAHmA9KtAABaA9SVA9RjA9QfA9PhAAB0AABSAABUAABWAACwAADCAACAA9ZdA9YHAAHCAADEAACAA9cFAAAAA9-bA97nA9gpAACyA9idAAC0A94XA9ltAABaA9nHAAHCA93TA9qLAAHmA92VA9tfAAISA9vhAAHyA9xjAAIQA9zrAADGA91vAAG6AACmAACQAAAaA96HAAHCAACSA99pAACyAADwA-ApAACyA-YnA-VXA-EHAAHCA-UdA-ThA-SjA-JtAABaA-RTA-MLAAHmA-QVA-PfAAB0AAAwAACQAAAaAAEQAAEOAAAuA-XHAAHCAACSAADwA_lDA_AbA-dnAADYA-_pA-gFAAB8A-iJAAEsA-kdAABeA-sXA-nLAAIIA-pHAAImA-rtAAFqAAFoA-uTAABiA--rA-xHAAHMA-7LA-0VAAC-A-2fAAEqA-4hAAH-A-6jAAFYAAB0A-9VAAC-AACqAAF-AACoA_CnAADYA_kpA_NXA_GFAAB8A_MdA_JTAABiA_LfAAC2AACcAAASA_jdA_QFAAB8A_STAABiA_ihA_VJAAEsA_ZHA_YrAAHMAAF-A_hjA_gfA_dLAAEqA_fVAAC-AACqAACcAACeAAAeAAASAACoBAdFBACbA__nA_qpAAB8A_uXA_tHAABsAABOA_-JA_xdAAE8A_9HA_0VAAAGA_2rAACgA_4tAABmA_6vAACiA_8TAAAMAAGyAABOAAAEBABpAAB8AACoBAEpAAB8BAcnBAJXBAIHAABsAABOBAbJBAadBAZHBAOVAAAGBAQrAACgBAYLBATTAAAMBAVtAABmBAXvAACiAAGyAADMAABOAAASAAAEAACoAAACBEePBAhDAAAiBDFbBB6nBBXpBAmdAACABA8FBApRAAAABAvXBAsfAABUBAurAABGAACMBAxhAABSBAzfAABUBA1TAAAMBA3VAACwBA7jBA6rAABqAACMAAB0BA-RAACoBBIXBBBjAAE2BBDfAABUBBFVAACwBBHrAAFAAACMBBKVAACwBBQjBBNLAAEwBBPrAAGIAACMBBSTAADCBBUfAABUBBWhAABSAAB0BB5dBBiFBBbRAAAABBfXBBefAACEAAA6BBhhAAB6AAA-BBkRAAASBBmJAAEyBB4jBBpXAAE2BBrTAAAUBBtVAAEcBBvLAAEwBB3HBByrAAHeBB0tAAFCBB2vAAHgAAGyAACqAAGkAAC8BCgFBCLdBB-hAAB6BCKpBCFXBCCRAAAABCEJAAEyAAIyBCHRAAAABCJJAAEyAAIyAAA-BCNhAAB6BCfpBCeJBCdHBCSRAAAABCUXAABsBCWVAAAGBCYjAACGBCaTAAAMBCcfAACEAAB0AACOAACKAAA-BC-dBC9pBCkRAAASBCmJAAEyBCqXBCpjAAE2AAGeBC8hBCtTAAAUBC7vBCwVAAAcBCyLAAEuBC6fBC5jBC4rBC3tAACmAAFQAAGqAAGeAAGgAAGoAAGcAADwBDEpBDDJBDChAAIuAAGcAACKAAC8BEdnBEAFBDbpBDKRAAAABDMJAAEoBDQXBDPfAAEGAAI0BDadBDTTAAAMBDZfBDYjBDXtAABoAAI2AAFmAAI0AABkBDdRAAAABDzJBDydBDhVAAAGBDlXBDkfAAIYAAA6BDnTAAAMBDrvBDqfAAIUAAA6BDxjBDurAABqBDwtAABoAAGyAADWAAC8BD_dBD-jBD9fBD4XAAIYBD8hBD7tAABoAAI2AAA-AAA6AAFmAABkBEcpBEDJAAEoBEbdBEGRAACoBEafBEZjBEKXAAEGBEMTAADCBEYhBEPLAAEmBERVAACwBEXrBEWtBEVvAACmAAI6AAI2AAI4AAEOAAFmAAAwAAAuAAEkAAB4BI4bBGXDBFenBFHpBEkdAACABEmFAADwBEoRAAGaBEqJAACCBE6LBEtTAAIEBEvjAAFYBExfAABUBE5rBE0XAAIIBE2hAABSBE4VAAICAAB0AACMBFGrBE9jAAGIBE_TAAIGBFBVAAICBFDXAAIKBFFHAACIAACqAACMBFddBFKFAAAuBFMRAAGABFOJAABkBFcjBFRLAAFYBFTHAAByBFbfBFWTAAHsBFYVAAHqBFaXAAHuAACqAAA6AAGkAAC8BGARBFhdAAGABF_pBFkFAAAABF-TBFnLAAHmBFvJBFqfAAHSBFsjAAFmBFuVAAAGAAEiBFxfAAHSBFzjAAHUBF9VBF8XBF7rBF6tBF5vAAGyAADWAAB2AACMAAEgAAEiAAEeAAC8BGWdBGVpBGEFAAAuBGGTAAHsBGIJAABkBGUfBGLLAACuBGTjBGOHAAByBGQVAAHqBGSXAAHuAACqAAI-AAH0AACoAAEABH7nBHMFBGzpBGcdAACABGiXBGfRAAAABGhHAABsAABOBGkRAAAABGyJBGnVAAAGBGpTAAAMBGtjBGsHAABWAABOBGvfAABUBGxhAABSAAB0AAAEBHLdBG6XBG3HAABsBG5RAAAAAABOBHKJBG9RAAAABG_VAAAGBHJHBHCTAAAMBHEvAAHgBHGrAAHeBHItAAFCAAGyAABOAADKAAC8BHkpBHPdAACABHjRBHgXBHfTBHULAAHmBHeVBHdrBHYjAAGIBHctBHbvAAGyAADWAAB2AACMAACQAAAaBHiHAAHCAACSAAACBH6dBH5RBH2XBH1TBHqLAAHmBH0VBHtHAAHCBHzjBHyfBHxhAAB0AAA-AAA6AABCAACQAAAaBH4HAAHCAACSAAACAAC8BIZFBH-RAAAABIYpBIXdBIWJBIDTAAAMBIHXBIGfAAIYAAH0BIJVAAAGBIVjBIUfBIThBISrBIRtBIQvAACmAAF8AAFoAAF-AAJAAAH0AAI-AAAEAAEAAACoBI3pBI2RBItdBIsTBIfLAAHmBIrXBIqVBIjJAAAGBIphBIojBInfAAB0AAGgAAGeAAGcAACQAADMAAAaBI1TBIwLAAHmBI0JBIzVAAAGAACQAACKAAAaAAACAADwBKonBJtDBJUpBI9RAAGaBI_FAADwBJBVAAICBJTdBJEHAACIBJShBJRvBJQtBJPfBJKLAAEEBJOjBJNrAACmAAH6AACeAACcAAGYAAGWAAAcAAASBJsRBJXFAAAABJrdBJqTBJpVBJcLAAHmBJmjBJfJAAAGBJlXBJkfBJjhAAB0AAA-AAA6AAGiBJoJAAAGAAGkAAFsAAFOAAC8AAHwBKLFBJwRAAAABKKJBKJdBJ0VAAAGBKIpBJ5XBJ4HAABsAABOBKHtBKGjBKFhBJ-TAAAMBKEvBKDfBKCrAACmAAH6AACcAAI8AAAcAAE2AAFSAAFsAAASAAAEBKnRBKmdBKbXBKaVBKZTBKSLAAHmBKYjBKXhBKWfAAB0AAAwAAEOAAFYAAAaAACQBKlpBKkjBKjVBKiTBKhLAAHmAADMAAAaAACQAAE2AAEkAAAuAAACAAB4BVnlBOYPBM9bBLwdBKvnAAB-BLJDBKyFAAAuBK0pAADqBK2JAABkBK4RAAASBLIfBK7XAADoBLHjBLGhBK_VAAAcBLBLAACuBLDHAAByBLFTAAAUAACqAAAYAADSAAAkBLLpAADqBLvFBLORAAASBLuJBLVXBLUhBLTHAAAgAACIAAHWBLthBLYTAAAUBLaVAAAcBLsHBLjLBLerAAHaBLgtAAHYBLivAAHcAAGyBLrfBLmrAAHaBLotAAHYBLqvAAHcAAGyAAEEAACIAAHWAACCAADwBMWpBLznAAB-BL9DBL6FBL3RAAACBL5JAADmAAEMBL8JAADmAAEMBL_RAACyBMBfAAIiBMVFBMUJBMTLBMIXBMHHAAImAAFWBMKhAAIgBMSHBMNTAABiBMPVAAC-BMRjAAIkAAB0AAFWAAEKAAEMAAAkBM6DBMtFBMaRAAACBMsJBMdXAADKBMfnAAB-BMhhAAEOBMjjAAFmBMrLBMmVAAAIBMoTAAAaBMqfAAAwAAB0AADUAAEMBM5JBMwRAAAEBMyjAAFmBM4LBM1XAADKBM3hAAHQAAAYAADUAAEMBM8nAAB-AAFUBOXDBNAnAAB-BNkpBNDJAADmBNFRAACyBNRFBNIHAADiBNQdBNPfBNMXAAC2BNOtAAGuAAFwAAF0AAEMBNjfBNUHAADiBNidBNhjBNYXAAC2BNghBNbLAADkBNdTAABiBNfVAAC-AACqAAAYAABuAAEMAAAkBOWFBOHJBOGHBNpRAAACBNrXAACSBOFdBNuVAAAIBNwrAADeBN4LBNzTAAAaBN1tAAGuBN3vAAGwAAGyBOEfBODhBOCjBN9TAAAaBN_tAAGuBOBvAAGwAAGyAADUAABSAABUAACAAAG0BOVdBOKRAAACBOUfBOTHBOOXAACSBOShBORtAAGuAAFwAABSAAG0AABUAACAAADgAADaBTQbBRFDBPcnBO1FBOedAAAuBOgpAADwBOiRAAFMBO0JBOljAAFmBOzLBOohAAEOBOyHBOrXAAG8BOtTAAG4BOvVAAG2BOxfAAAwAAB0AAFWAADUAAEMBPNdBO4pAACABO6RAAC0BO8JAABkBPMfBPLjBPALAACuBPKhBPDXAAC4BPFHAAByBPHTAAC6BPJVAADAAACqAAAYAADSAAAkBPRpBPQJAACCAAEMBPbJBPURAAIwBPWjAAFmBPaLBPZhAAHQAAAYAADUAAEMBQSpBPfRAACyBP1FBPidAAAuBP0JBPljAAFmBPzLBPohAAEOBPsXBPrHAAImAAFWBPuTAABiBPwVAAC-BPyfAAAwAAB0AADUAAEMBP_JBP4jAAFmBP6dAABkBP-LBP9hAAHQAAAYAADUBQRfBQQjBQPdBQEXAAC2BQGLAACuBQOhBQJTAABiBQLHAAByBQNVAAC-AACqAAAYAAEMAADSAAAkBRERBQrJBQoFBQXdAAAuBQZfAAAwBQnLBQmXBQdjAAFYBQfhAAEOBQhtAABaBQjvAAG6BQlrAADGAACmAAEGAAEKBQqfAAI0AAAkBRDfBQuFAAAwBRCjBRBdBRAhBQ9XBQ0LAACuBQ2tAABaBQ4HAAByBQ8TBQ7VAAB0AACwAADCBQ_HAAByAADEAAAYAAEMAADSAAFKAACoBSDnBRoRBRJdAAC0BRLpAACyBRnJBRgFBRdLBRaXBRRtAABaBRZHBRUvAAEIBRYTBRXVAACqAAEYAAESAAFWBRcrAADGAAEWBRffAAISAAEKBRkXBRjfAAISAAAkBRmrAADGAADIAAEMBSCdBRrpAACABSBFBSAJBRxXBRwfAAC4AAGsBR_LBR-HBR1TAAC6BR3VAADABR5rAAHeBR7tAAFCBR9vAAHgAAGyAABOAADMAAAEAAACAAHiBShpBSGRAACyBSgFBSfJBSedBSNXBSMfAAC2AAGsBSdLBSQTAABiBScfBSbhBSajBSZrBSYtBSXvAACmAAF8AAFoAAF-AADOAAAyAAGsAADMAAHiAAAEAAACBTPRBTOFBTDXBTCJBTBdBSotAABaBSyLBSxHBSsvAAEIBSwTBSvVAACqAACwAADCAACIBTAfBS_hBS-HBS3vAAEIBS9TBS8VBS7jAAB0AADUAACwAADCAACIAAHWAAEEAAFUAACCBTNJBTMdBTLLBTKHBTJrAADGAAFAAACIAADMAAFUAACCAADwAACoBVmDBURnBTuFBTVRAAFMBTXpAADwBTtdBTsHBTbXAAG8BTrfBTqhBTpjBTgTAAG4BTiVAAG2BTkrAAGqBTmtAAFQBTovAAHAAAGyAAE2AAH8AACcAAG-AAASBUQRBTxpAACyBUDXBT0JAAIwBUChBUBdBUAfBT_jBT6tAABaBT-TBT9VAAB0AACWAACYAADSAAAkAAEMAAAYBUNdBUMhBULjBUKfBUJrAADGAADcAAAkAAE2AAAYBUPrAADGAADcAACUBU_pBUURAACyBU-dBU9FBUqJBUbXBUafAAC2AACcBUpjBUofBUnhBUgTAABiBUmrBUltBUkvAACmAAF8AAFoAAF-AAH8AACcAAE2BU8fBUtXAAC2BU7jBU6hBU5rBU4tBUzvAACmBU3HBU2TAABiAAF8AAFuAAFoAAFyAAFGAADSAACcAACUAAASBVlRBVkdBVjFBVcXBVFtAABaBVbJBVaHBVJvAAEIBVZVBVOLBVNTAACqAADCBVYfBVRrAADGBVXhBVWjBVVTAAB0AADCAADUAABSAABUAACwAAG0AAFwBViHBVhfBVgrAADGAAFAAABUAADEAADgAACAAACoAADaBYvPBXubBWrdBWKDBVtFAAAuBWJpBVwnAACABVyJAABkBWIjBWHfBV2RAAASBV4XAADoBWGhBV7HAAByBV9LAACuBV_VAAAcBWFrBWEtBWDvAACmAACiAABmAACgAAAYAAAkAADSAAB8BWqnBWNpAACABWpfBWQRAAASBWoFBWnJBWmhBWVXAADoBWXTAAAUBWZVAAAcBWjHBWcvAAHgBWijBWfrAAHeBWhtAAFCAAGyAADWBWlrAAHeAAHMAAA-AAEsAAB8AAA6AADYBXtpBXMnBWzDBWwFAADwBWyJAACCAAEMBXLrBW2RAACoBW4jAAGIBW6fAABUBXKJBXJFBXILBW_hAABSBXHHBXCXAADEBXETAADCBXGVAACwAAB0AAFWAADUAAAkAADSAACMBXsDBXjFBXiJBXRRAAACBXTjAAFmBXVhAAEOBXhLBXYXAADKBXaVAAAIBXgHBXdTAAAaBXffAAAwAAB0AAFWAADUAAEMBXrJBXmjAAFmBXqrBXphAAHQAAAYAABIAAEMAADYAAC8BYuDBYtnBYKpBXzFAADwBX1JAACCBX3HAACIBYJrBX6RAACoBYIfBYHjBX-XAAEGBYGdBYFhBYEtBYDvAACmAACiAABmAAAYAAEMAABuAAAkAACgBYsFBYrJBYORAAACBYQrAAGqBYqdBYpHBYUXAACSBYWVAAAIBYYvAAHABYeLBYbTAAAaBYdtAAFQAAGyBYofBYnhBYmjBYjTAAAaBYltAAFQAAGyAADUAAA-AAA6AAHMAACMAAEsAAB8AAB4AADaBbJbBZ6DBY_nBY6pBY1FAADwBY3dAACABY5JAACCAAEMBY-FBY9dAAAuAAC8AAB8BZZFBZCdAAAuBZYpBZXRBZWJBZHfAAAwBZVLBZKjAAFYBZMhAAEOBZUHBZTTBZSVBZRXAACqAAEgAAEiAAEeAAFWAAEKAAEMAAEAAAC8BZ5pBZwdBZvRBZeJAABkBZujBZhHAAByBZthBZsrBZlLAAFYBZrfBZqtBZpvAACmAACiAABmAAAkAACgAAAYAADSAACkBZ4RBZ3JBZ2rBZ1fAAI0AAAkAACMAAEMAACkAAB8BbInBafpBZ-dAACABaSFBaRJBaQrBaDjAAGIBaPRBaOXBaNLBaMHBaLTBaKVAACqAAEYAAESAAFWAADUAADOAAHiAACMAAEMBaerBadRBaWjAAGIBacJBabHBaafAABUAAAkAABuAADSAAACAACMBbHdBbGFBbFJBbERBazLBauHBanvAAHgBatXBasTBarVAACqAABcAABgAADQBayjBaxrAAHeAAHMAABCBbDfBbCXBbBjBa4rAAHeBbAhBa_HBa-TBa9VAAB0AABcAABgAAHMAAA-AADUAADMAAA6AABYAAEsAAB8AAC8AADYBcBDBcAnBbrFBbOpAADwBbqdBbpRBboJBbnVBbiHBbhfBbWvAAHABbgjBbfTBbehBbbXAAB0BbdtAAFQAAFSAAA-AAFOAADWAAA6BbmjBblrAAGqAAHMAABCAAFsAAEsAAHwAAC8Bb_pBbuHAACIBb-RBb9dBb8jBb7hBb6rBb5tBb4vBb3fAACmAAAkAACiAABmAACgAAAYAABuAAFWAACUAAB8AAB4AADaBs8BBmTlBisPBeNDBcUFBcJnAADYBcPbBcMdAAAuBcORAAACAAAOBcRpAAB8BcTRAAACAAE4BdORBc1bBcYdAAASBcapAABYBcyXBcdJAAAEBcfHAABOBcxVBcihAAAcBcwTBclnAADYBcnjAAE2BcpfAACcBcrrAAHkBcttAAFEBcvvAADQAACmAAAQAAAKBc0HAABOAAAqBc3nAADYBc5pAABYBdLXBdKdBc9JAAAEBc_HAABOBdJVBdITBdHjBdGfBdFhAAB0AABSAABUAABWAAFcAAFaAACABdNHAABOAAGKBdqbBdpdBdSpAABeBdYXBdVJAABkBdXfAADoAAAoBdofBdbHAAByBdnjBdeJAABkBdmhBdhLAACuBdjVAAAcBdlTAAAUAACqAAAWAABAAAAoAAAOBdsnAADYBeMpBd3XBd2dBdxJAADKBd1fBd0tAAFEAAF4AAAoAAAOBeLdBeKfBd9HBd8rAAHMAAF6BeJjBeIhBeBJAAEsBeDTAABgBeFLAAEqBeHVAABcAACqAAAWAABAAAAoAAAOAAE4Bg_bBfOnBe1dBeSpAACABeURAAASBeYFBeXfAAD8AAAoBe0fBebXAADoBenHBeerAAHMBegVAAEcBeivAAHOBekTAAAUBemtAAFCAAGyBezhBeqVAAAcBeyjBetJAAE8BevTAAAUBexLAAE6AACqAAA8AAAWAAAoBfNRBe4FAACkBe6pAACoBe8fAACcBfMXBfLTBfKVBfBhAAAcBfDjAAE2BfFrAAF-BfHtAAFoBfJvAAF8AACmAAAKAAAQAAAsAAAOBgEFBfpdBfSRAAASBfUpAAB8BfoHBfZXBfYfAADoAAAoBfnfBfcrAACgBfevAACiBfmhBfhTAAAUBfjVAAAcBfltAABmAAGyAAAWAAAoAACIBgDRBgAHBf9XBfuhAAAgBfwpAAB8BfyfAACcBf8TBf1jAACeBf3rAACgBf5vAACiBf7tAABmAACmAAAQBf_fAACcAAAsBgCpAAB8AACIAAAOBggdBgHRAAASBgffBgepBgLXAADoBgPHBgOrAAHMAAGqBgdhBgSVAAAcBgcjBgVJAAEsBgXTAAAUBgbvBgaLAAEqAACqAAGoAAA8AAAWAADwAAAoBg-RBgpHBgkfAACcBgoTBgnrAAHMAAGqAAAQBg9pBg8XBg7VBg6TBgvhAAAcBg5tBgyJAAEsBg0fAACcBg4rBg3vAAGyAAHAAAGqAAFQAAAQAAAKAAAqAACIAAAOBh3FBhanBhDRAACkBhZHBhGpAAB8BhYdBhJXAAHIBhXJBhWfBhNrAACgBhPtAABmBhRvAACiBhTTAAHGBhVVAAHEAAGyAAAoAAGSAAAOAAHKBhcpAAB8Bh2dBh1RBh0HBhhrAACgBhzJBhyfBhxjBhmtAABmBhovAACiBhwhBhvTBhuVBhtXAAB0AAFkAAFaAAFcAABSAAGIAABUAACCAACIAAE4AACABiPnBiORBiNdBh8pAACoBiKjBiJTBiArAAF-BiIXBiHhBiGVBiFfAAB0AAAwAAGMAAEOAAGQAAGOBiMrAAF-AABMAAAuAAECBirpBiqdBipRBiofBijjBiWJAAEsBiihBihrBicvBibtAACmAAFQBigTBifHAAHMAAHAAAGOAAGqAAEOBinrBimHAAHMAAEQAABMAAAwAAECAAAuAADwBmSbBjnDBiwnAADYBjKdBizpAABeBi1FAAAuBjJfBi4HAAByBjIRBi7JAABkBjHjBjGXBi_LAACuBjFTBjEVBjDhAAB0AAGEAACwAADCAADEAAGCAACoAAGGBjmpBjNFAAB8BjlRBjQJAAEsBjkrBjTHAAHMBjjXBjiTBjhVBjcLBjbtBjavAAGyAAIaAAIcBjgtBjfvAAGyAAIaAAIcAAAKAAAQAAAqAAIeAAAOAAD0BlLnBkaFBkBdBjspAAB8BjuJAAE8Bj6HBjxrAACgBjzvAACiBj1fAAD8Bj5XBj4hAAD6AAFiAAAsBkARBj_XBj-hAAD6AAFiAADKAAAEBkZHBkYJBkFfAAD8BkHpAAB8BkJrAACgBkXLBkWRBkVXBkUTBkPtAABmBkRvAACiBkTVAACqAAAKAAAQAAAsAAAOAADsAADuAADyBk8dBk7fBkeJAAE8BkgpAABUBk6RBk5XBk4VBk3hBkwHBknrAAHMBkpvAAHOBkrLAAE6BkvjBkuTAAB0AAAaAAFeBkyLAAE6Bk2jBk1TAAB0AAAaAAFeAAFiAAAIAADKAAACAAGUBlKRBlDXBlCfBlBJAAIOAADuAAGUBlJHBlIfBlHJAAIOAADKAAAsAAAqAAACBlzFBlOpAAB8BlydBlxRBloXBlnHBlmJBlVrAACgBllfBlYtAABmBlavAACiBlkhBljTBliVBlfLAACqBlhjAAB0AAFeAACwAADCAAGEAAGGAACCAACIBlwHBlvfBluJBltrAACgAAFAAACCAAAsAACIAACoAAD0BmRpBmQRBmLdBmGXBmFTBmEVBmDtBl8JAAEsBmCrBl_vAAGyBmBHAAHMAAHAAAGqAAFQAACQAAAaBmKfBmJJAAEsAADKAAAsBmPHBmOrAAHMAAGqAADyAAACAADwAAA4BqZPBombBnddBm6DBmZRAAASBm5pBmcnAACABmiXBmfFAAAuBmhfAADoAAAoBmkFAAAuBm4fBm3jBm2hBmpJAABkBmrLAACuBmtVAAAcBm1tBmwHAAByBm0vBmzTAAAUAACqAAEIAABaAAAWAABKAAAoAACyBnAnBm9pAACABm_RAAASAACyBnCRAAASBncFBnbpBnKXBnJhBnIfAADoAAAoAAAWBnafBnZhBnYjBnXtBnQTAAAUBnSVAAAcBnWvBnVrAACmAADGAAG6AABaAABKAAAWAAAoAACyAAFMBolRBn8DBn7pBninAACoBn2XBnlFAAACBnnJAAAEBnpjAAE2Bn1VBnshAAAcBn0TBnzrBnytBnxvAAGyAADWAAB2AACMAAAQAAAKBn4FAAACBn6fAACcAAAsAAC8BoAnBn_pAACoAAC8BokpBoXFBoUXBoFhAAH8BoTJBoIfAACcBoSTBoLjAAE2BoRVBoQHBoPLAACqAACsAACOAAAKAAAQAACKBoWfAACcAAAsBofXBoeTBodVBochAAAcAAGcAAAKAAAQBojHBoifAACcAAAsAAAqAAC8AAAOBqYnBphDBpEpBorRAACoBoxXBouFAADwBowfAAEGAAAoBozFAADwBpDdBpCfBo3HAACIBpBjBpAhBo_tBo-vBo9rAACmAADGAAEIAABaAAAWAABAAAAoAAAOBpgRBpXXBpIFAAACBpWdBpLJAAAEBpVTBpUjBpTVBpSfBpRhAAB0AAA-AAA6AAC-AAGkAABiAAC8BpZFAAACBpfdBpefBpdHAABOAAImAAAsAAC8AACyBp5pBpkRAACoBp4FBp3dBpqXBppfAAEGAAAoBp2fBp1jBp0tBpzhBpyvBpxrAACmAADGAAG6AAAWAABaAABKAAAoAAAOAAECBqXRBqWFBqVdBqOXBqHjBqGTBqFhBqEVBqDfAAB0AAA6AAC-AAA-AABiBqNJBqMTBqLvAAF8AADWAABiAAFmBqUfBqTjBqStAAFoAAFqAABKAAAsAAC8AAEkAACyAAB4Bs7bBrYDBrXnBq8pBqfdAACABqhFAADwBq7RBqkfAABUBq6XBqtjBqsTBqpJAACCBqrrAAGIAACMAAAQBq5VBq4TBqxhAABSBq3rBq2tBq1vAAGyAADWAAB2AACMAAAQAAAKAAAsAAAOBrWdBq_FAAAuBrVfBrSjBrRRBrEJAABkBrGHAAByBrQXBrJLAACuBrPTBrOVBrNhAAB0AAA-AAC-AABiAAImAACyBrUHAAByAABCAAA6AAC8AAB-Bs6nBsLpBrcdAACABsKRBr9XBrwFBrvJBrurBrjjAAGIBrlfAABUBrtTBrsLBrrVBrqHAACqAADyAAAKAADsAAAQAACMAADuBr8VBr7TBr6rBr1jAAGIBr5tBr4fAABUAAGUAAB2AACMAAAQAAAKBsDFBsCJBsBfAABUAAAsAADKBsJHBsIrBsHfAABUAAAsAACMAAAqAAAOBs5dBs4RBsvXBsgFBsfJBseHBsdfBsUvAAHgBscjBsbTBsaVBsZhAAB0AAA-AAC-AABiAADWAAA6AADiAADmBsuVBstTBssfBsnjBsmhAAB0AAA-BsrHBsqtAAFCAAGmAABCAAA6AAAaAACQBs3fBs2HBs1JBs0tAAFCAAFqAADKAADiAAAsAACyAAC8AAB-AAA4BxsPBwTFBucDBtFbBtCdAAAuBtERAAACAAAOBtrnBtIRAAACBtKpAADwBtqlBtVXBtOJAADKBtUfBtTdBtSHAACSAAHCAAAOAAAoBtpdBtofBtnLBtaVAACQBtmHBtlJBteTAAAaBtgrAAGqBtitAAFQBtkvAAHAAAGyAAAGAAHCAAIIAAAoAAAOAACyBttRAAACBublBuadBuZpBuGJBtzXAADKBuFfBuELBt3VAAAIBuDjBt6TAAAaBuChBuBrBuAtBt_vAACmAAF2AAF4AAF6AAAWAABKAAIIAAAoBuYfBuXjBuWrBuLTAAAaBuVLBuOXAADIBuUhBuTtBuSvAACmAAF2AAFwAAAWAAHmAAFyAADSAAAoAAE4AAAOAAB4BwSbBvZdBu8nBuhpAACABujRAAASBu7lBu6fBunXAADoBu5LBu4hBurVAAAcButTAAAUBu3HBu2JBuxrAAHeBuztAAFCBu1vAAHgAAGyAAAGAAHCAAAWAAIIAAAoAACyBu-RAAASBvYpBvXlBvEXBvDfAADoAAAoBvWfBvHTAAAUBvVLBvUhBvLVAAAcBvTjBvSrBvRtBvQvAACmAAIsAAIoAAIqAABKAAAWAAHmAAAoAADYAAGaBwRRBv4pBvdnAACoBv3lBvuXBvhhAAH8BvtJBvqLBvpTBvoHBvnVAACqAAAKAAFWAAAQBvsfAACcAAEKAAEMBv2LBv1HBv0JBvzfAACcAAAsAAEMAAAqAAIIAADYBwQlBwPnBwMLBwLJBwIXBwHTBwAhAAAeBwGHBwDjAACeBwFVAACqAAAKAAFWAAAQBwKfAACcAAAsAAEMBwOfAACcAAEKAAFUAAC8AAAOAADaBwpbBwoRBwXdAAASBwblBwafAACcAAAkBwnpBwenAACoBwmDBwjXBwiJAAAEAAEMBwlHAABOAAAqAADYAAB8AAAABxrDBxGnBxFRBwupAACoBxElBw_XBwyJAAAEBw-fBw9TBw8VBw7jBw6hBw5dAAB0AAEMAAAYAADSAAAGAAAMAAAkBxDfBxCHAABOAABsAAAkAAB8AAAABxqlBxpRBxopBxZXBxMJAAAEBxYdBxXVBxWTBxVjBxUhBxTfAAB0AAAkAAAYAADSAAAMAAAGAAEMBxldBxkfBxjjBxeJAAAEBxihBxhHAABOAABsAAAYAABKAAAkBxnHAABOAAAqAADgAAAAAAB4AADaBz2bBz1DByoFByNnBxydAAAuBx0pAADwByMlBx3fAAAwByLLByKJBx7jAAFYByJRByIXByHTByAhAAEOByGHByDvAAGoByFVAACqAAAKAAFWAAAQAAAsAAAOAAEMAAEKAAC8ByPdAAAuBynlBympBylRBykJByVfAAAwByjLByYjAAFYByiXBybhAAEOByhTBygHByfVAACqAAAKAAFWAAAQAAAsAAEKAAEMAAAOAAD0AAB-BzanBzFdByspAACABzElBzDfBzAjByxJAABkByzLAACuBy_hBy-TBy3HAAByBy9XBy8RBy7VAAB0AAAGAAAAAABsAAAMAAAYBzCHAAByAABuAAAkAAB8BzVlBzUfBzLjBzKJAAFmAAEMBzTHBzSJBzPpAABUBzRRAAI0AAAAAADSAABuAAAkBzZpBzYHAACIAAFWAAB8Bz0lBzzfBzudBztRBzgJAABkBzsjBzrhBzkLAACuBzqTBzpVBzoXAAB0AAIIAAAGAAAMAAAYAADSAAAABzyRBzxJAAI0AAEMAAAAAAAkAAB-AAAiAAA4"⟩

def fixedEdgeWeights : List (List Nat) := [[65, 66, 80, 96], [129, 130, 144, 160], [68], [132], [257, 258, 272, 288], [260]]


end FiniteTopology.R865TenTargetReplay.SplitMixed037_092
