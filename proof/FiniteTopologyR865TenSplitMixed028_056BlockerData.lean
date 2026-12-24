module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_056
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 7, 7, 11, 15, 63, 63]

def facets : List Nat := [65, 66, 72, 129, 130, 132, 136, 264, 273, 274, 276, 289, 290, 292, 520, 529, 530, 532, 545, 546, 548]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨771, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨792, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨65816, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33304, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨98307, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨98328, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33832, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨6147, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1320, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨7720, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨72744, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66662, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131368, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨196710, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨86, ⟨[(6,1), (6,3), (7,1), (7,3)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨137574, ⟨[(4,0), (4,2), (5,0), (5,1), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨196656, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨7472, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨137520, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨6168, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨170032, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨12336, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1052720, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131632, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨6229, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨6352, ⟨[(5,0), (5,1), (7,1), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨902, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨846, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2181, ⟨[(6,0), (6,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨456, ⟨[(7,0), (7,3), (8,0), (8,3)], [129]⟩⟩,
  .edge ⟨526360, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨163880, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨10280, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050664, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨77, ⟨[(6,0), (6,3), (7,0), (7,3)], [65]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨560176, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨690224, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨163941, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨532528, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨10341, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1572912, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨526421, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050725, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨393317, ⟨[(6,0), (6,3), (7,2), (7,3), (9,0), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨3173, ⟨[(6,0), (6,3), (7,2), (7,3), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147552, ⟨[(7,2), (7,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨49536, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨33365, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨98389, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨49157, ⟨[(6,0), (6,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨11861, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨76885, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨278533, ⟨[(6,0), (6,3), (9,0), (9,3)], [65]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1067013, ⟨[(5,0), (5,2), (6,0), (6,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1310760, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨82304, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 260, 272, 288]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨1783296, ⟨[(8,4,1), (8,4,2), (8,5,1), (8,5,2), (9,4,1), (9,4,2), (9,5,1), (9,5,2)], [274]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨1486080, ⟨[(8,4,0), (8,4,2), (8,5,0), (8,5,2), (9,4,0), (9,4,2), (9,5,0), (9,5,2)], [273]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨4376, ⟨[(7,0), (7,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨541080, ⟨[(7,0), (7,1), (8,0), (8,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8488, ⟨[(7,0), (7,2), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨891648, ⟨[(8,4,0), (8,4,1), (8,5,0), (8,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [273]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1065384, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨565288, ⟨[(5,1), (5,2), (7,0), (7,2), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨282752, ⟨[(5,0), (5,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨82560, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨327704, ⟨[(7,0), (7,1), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1114160, ⟨[(7,1), (7,2), (9,1), (9,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨393256, ⟨[(7,0), (7,2), (9,0), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨151728, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨655408, ⟨[(7,1), (7,2), (9,1), (9,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨49670, ⟨[(4,0), (4,1), (6,1), (6,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨27, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨270376, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨786456, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨90288, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8752, ⟨[(7,1), (7,2), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨81926, ⟨[(6,1), (6,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨266264, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨5168, ⟨[(7,1), (7,2), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨66608, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨540701, ⟨[(6,0), (6,3), (7,0), (7,1), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨540678, ⟨[(6,1), (6,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1206, ⟨[(6,1), (6,3), (7,1), (7,2), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1197, ⟨[(6,0), (6,3), (7,0), (7,2), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨541872, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8374, ⟨[(6,1), (6,3), (7,1), (7,2), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8365, ⟨[(6,0), (6,3), (7,0), (7,2), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4230, ⟨[(6,1), (6,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147510, ⟨[(6,1), (6,3), (7,1), (7,2), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147501, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4253, ⟨[(6,0), (6,3), (7,0), (7,1), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨81949, ⟨[(6,0), (6,3), (7,0), (7,1), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨279720, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨278558, ⟨[(6,1), (6,3), (7,0), (7,1), (9,0), (9,3)], [66]⟩⟩,
  .edge ⟨1081384, ⟨[(7,0), (7,2), (9,0), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨57512, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨53400, ⟨[(7,0), (7,1), (8,1), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨557080, ⟨[(7,0), (7,1), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨49182, ⟨[(6,1), (6,3), (7,0), (7,1), (9,0), (9,3)], [66]⟩⟩,
  .edge ⟨2206, ⟨[(6,1), (6,3), (7,0), (7,1), (8,0), (8,3)], [66]⟩⟩,
  .edge ⟨3112, ⟨[(7,0), (7,2), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1504, ⟨[(4,0), (4,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨50272, ⟨[(4,0), (4,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨279904, ⟨[(4,0), (4,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨83040, ⟨[(4,1), (4,2), (7,2), (7,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33950, ⟨[(4,0), (4,2), (6,1), (6,3), (7,0), (7,1), (8,2), (8,3)], [66]⟩⟩,
  .edge ⟨394398, ⟨[(6,1), (6,3), (7,0), (7,1), (8,2), (8,3), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨656518, ⟨[(6,1), (6,3), (8,2), (8,3), (9,1), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131552, ⟨[(4,0), (4,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨152582, ⟨[(6,1), (6,3), (8,1), (8,2), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66694, ⟨[(4,1), (4,2), (6,1), (6,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨150558, ⟨[(6,1), (6,3), (7,0), (7,1), (8,0), (8,2), (9,2), (9,3)], [66]⟩⟩,
  .edge ⟨394373, ⟨[(6,0), (6,3), (8,2), (8,3), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨656541, ⟨[(6,0), (6,3), (7,0), (7,1), (8,2), (8,3), (9,1), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66717, ⟨[(4,1), (4,2), (6,0), (6,3), (7,0), (7,1), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨152605, ⟨[(6,0), (6,3), (7,0), (7,1), (8,1), (8,2), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨150533, ⟨[(6,0), (6,3), (8,0), (8,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨33925, ⟨[(4,0), (4,2), (6,0), (6,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨669, ⟨[(6,0), (6,3), (7,0), (7,1), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1065005, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2584, ⟨[(7,0), (7,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147997, ⟨[(4,1), (4,2), (6,0), (6,3), (7,0), (7,1), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨646, ⟨[(6,1), (6,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147974, ⟨[(4,1), (4,2), (6,1), (6,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨82000, ⟨[(7,1), (7,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526339, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨10464, ⟨[(5,0), (5,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050848, ⟨[(5,0), (5,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1065014, ⟨[(6,1), (6,3), (7,1), (7,2), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨720, ⟨[(7,1), (7,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨286816, ⟨[(5,0), (5,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1327200, ⟨[(5,0), (5,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2248, ⟨[(7,0), (7,3), (8,0), (8,3)], [129]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨82181, ⟨[(4,0), (4,1), (6,0), (6,3), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨278600, ⟨[(7,0), (7,3), (9,0), (9,3)], [129]⟩⟩,
  .edge ⟨540752, ⟨[(7,1), (7,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4304, ⟨[(7,1), (7,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1381, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨548992, ⟨[(5,1), (5,2), (8,2), (8,3), (9,1), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨1069184, ⟨[(5,1), (5,2), (8,1), (8,3), (9,2), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨286848, ⟨[(5,0), (5,2), (8,2), (8,3), (9,0), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨270437, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨389, ⟨[(6,0), (6,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨157824, ⟨[(5,0), (5,2), (8,0), (8,3), (9,2), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨280704, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨83072, ⟨[(4,1), (4,2), (8,2), (8,3), (9,1), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨149672, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨149683, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050675, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨10291, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨3123, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1248, ⟨[(7,2), (7,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨84099, ⟨[(6,0), (6,1), (8,0), (8,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨84120, ⟨[(7,0), (7,1), (8,0), (8,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1065056, ⟨[(7,2), (7,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8416, ⟨[(7,2), (7,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨49235, ⟨[(6,0), (6,1), (7,1), (7,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨278611, ⟨[(6,0), (6,1), (7,1), (7,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨1310771, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨393267, ⟨[(6,0), (6,1), (7,1), (7,2), (9,0), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨57523, ⟨[(6,0), (6,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1081395, ⟨[(6,0), (6,1), (7,1), (7,2), (9,0), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨163891, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33843, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨279731, ⟨[(6,0), (6,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨53379, ⟨[(6,0), (6,1), (8,1), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨786435, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨557059, ⟨[(6,0), (6,1), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨49224, ⟨[(7,0), (7,3), (9,0), (9,3)], [129]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨12390, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨12331, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨5163, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨270469, ⟨[(5,0), (5,2), (6,0), (6,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨82248, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129]⟩⟩,
  .edge ⟨1081445, ⟨[(6,0), (6,3), (7,2), (7,3), (9,0), (9,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1310821, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2259, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨151723, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨655403, ⟨[(6,0), (6,1), (7,0), (7,2), (9,1), (9,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1572907, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨548909, ⟨[(5,1), (5,2), (6,0), (6,3), (7,0), (7,2), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨548960, ⟨[(5,1), (5,2), (7,2), (7,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨279192, ⟨[(7,0), (7,1), (8,1), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨327683, ⟨[(6,0), (6,1), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33283, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨266243, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨279171, ⟨[(6,0), (6,1), (8,1), (8,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨282630, ⟨[(5,0), (5,1), (6,1), (6,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨49792, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨65870, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨86144, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨196651, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131627, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨50304, ⟨[(4,0), (4,2), (8,2), (8,3), (9,0), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨147840, ⟨[(4,0), (4,2), (8,0), (8,3), (9,2), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨1069131, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨81995, ⟨[(6,0), (6,1), (7,0), (7,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147784, ⟨[(4,0), (4,2), (7,0), (7,3), (9,2), (9,3)], [129]⟩⟩,
  .edge ⟨5222, ⟨[(6,1), (6,3), (7,2), (7,3), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4355, ⟨[(6,0), (6,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4430, ⟨[(6,1), (6,3), (7,0), (7,3), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1066270, ⟨[(4,0), (4,2), (6,1), (6,3), (7,0), (7,1), (9,2), (9,3)], [66]⟩⟩,
  .edge ⟨1066245, ⟨[(4,0), (4,2), (6,0), (6,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨540747, ⟨[(6,0), (6,1), (7,0), (7,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨100560, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨526544, ⟨[(5,0), (5,1), (7,1), (7,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨65926, ⟨[(4,0), (4,1), (6,1), (6,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526470, ⟨[(5,0), (5,1), (6,1), (6,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨82989, ⟨[(4,1), (4,2), (6,0), (6,3), (7,0), (7,2), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨98382, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨148043, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1579, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8747, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131510, ⟨[(4,0), (4,2), (6,1), (6,3), (7,1), (7,2), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050806, ⟨[(5,0), (5,2), (6,1), (6,3), (7,1), (7,2), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8806, ⟨[(6,1), (6,3), (7,2), (7,3), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1638, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨148096, ⟨[(4,1), (4,2), (8,1), (8,3), (9,2), (9,3)], [257, 258, 260, 272, 288]⟩⟩,
  .edge ⟨270536, ⟨[(5,0), (5,2), (7,0), (7,3), (8,2), (8,3)], [129]⟩⟩,
  .edge ⟨33992, ⟨[(4,0), (4,2), (7,0), (7,3), (8,2), (8,3)], [129]⟩⟩,
  .edge ⟨327758, ⟨[(6,1), (6,3), (7,0), (7,3), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1114214, ⟨[(6,1), (6,3), (7,2), (7,3), (9,1), (9,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1052715, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨4299, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨715, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1069136, ⟨[(5,1), (5,2), (7,1), (7,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨148048, ⟨[(4,1), (4,2), (7,1), (7,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨853, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨147795, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨66763, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1114155, ⟨[(6,0), (6,1), (7,0), (7,2), (9,1), (9,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨90283, ⟨[(6,0), (6,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨66768, ⟨[(4,1), (4,2), (7,1), (7,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨414, ⟨[(6,1), (6,3), (7,0), (7,1), (8,0), (8,3)], [66]⟩⟩,
  .edge ⟨88069, ⟨[(5,0), (5,1), (6,0), (6,3), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨33480, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129]⟩⟩,
  .edge ⟨2563, ⟨[(6,0), (6,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131808, ⟨[(4,1), (4,2), (7,2), (7,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1052896, ⟨[(5,1), (5,2), (7,2), (7,3), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨266440, ⟨[(5,0), (5,1), (7,0), (7,3), (8,1), (8,3)], [129]⟩⟩,
  .edge ⟨286774, ⟨[(5,0), (5,2), (6,1), (6,3), (7,1), (7,2), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨50230, ⟨[(4,0), (4,2), (6,1), (6,3), (7,1), (7,2), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33413, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨266373, ⟨[(5,0), (5,1), (6,0), (6,3), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨786510, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨557134, ⟨[(6,1), (6,3), (7,0), (7,3), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1572966, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨6222, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2638, ⟨[(6,1), (6,3), (7,0), (7,3), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨542792, ⟨[(5,0), (5,1), (7,0), (7,3), (9,1), (9,3)], [129]⟩⟩,
  .edge ⟨786822, ⟨[(5,0), (5,1), (6,1), (6,3), (8,0), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1065395, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8499, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1331, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨541059, ⟨[(6,0), (6,1), (8,0), (8,3), (9,1), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1067080, ⟨[(5,0), (5,2), (7,0), (7,3), (9,2), (9,3)], [129]⟩⟩,
  .edge ⟨1065648, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨532688, ⟨[(5,1), (5,2), (7,1), (7,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨327765, ⟨[(6,0), (6,3), (7,1), (7,3), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨786517, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨557141, ⟨[(6,0), (6,3), (7,1), (7,3), (9,0), (9,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4437, ⟨[(6,0), (6,3), (7,1), (7,3), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8549, ⟨[(6,0), (6,3), (7,2), (7,3), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1065643, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨541867, ⟨[(6,0), (6,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨467, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨49744, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2645, ⟨[(6,0), (6,3), (7,1), (7,3), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨655462, ⟨[(6,1), (6,3), (7,2), (7,3), (9,1), (9,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨532683, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,3), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨34003, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨270547, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨282704, ⟨[(5,0), (5,1), (7,1), (7,3), (9,0), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1052845, ⟨[(5,1), (5,2), (6,0), (6,3), (7,0), (7,2), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131757, ⟨[(4,1), (4,2), (6,0), (6,3), (7,0), (7,2), (8,1), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1067091, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,3), (9,2), (9,3)], [65]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "BNILAnHJAPcHAC3NABcPAAzdAAcBAAJDAACSAALFAABGAANXAAEMAAPRAAA8AARlAAEQAATfAAFUAAVhAAD8AAXTAAEGAAZZAAEUAAbnAAESAAB8AAeXAAEMAAgRAAA8AAilAAEQAAkfAAFUAAwDAAnFAAAcAAphAAD8AArTAAEGAAtZAAEUAAvnAAESAAB8AAyTAAEGAAAAAA9FAA2BAABGAA4DAAAcAA6XAAEMAA8TAAEGAAHcAA_XAAEMABNBABCDAACSABETAAEGABGZAAEUABMhABJVAACiABLjAAAiAADeAACcABPZAAEUABbDABSRAAA8ABafABVVAAAMABXTAAAGABZhAAAKAAEOAABkAAAOACCdABpFABgBAABGABiDAAAcABklAAEQABmfAAFUABonAAESAAFQAB1DABsBAACSABulAAEQABwfAAFUAB0XABzVAADMAADuAAA6AB3lAAEQAB5nAAESACBRAB8hAAAEACABAB_TAAACAAD4AAFQAAH4ACWBACFDAACSACHFAABGACVTACUZACLXAAAoACNRAAACACThACSnACRfAAAGAABeAACmAABwAACyAAD4ACsFACZDAAAcACnZACcXAAAoACmTAClhACgRAAACACknACjfAAAGAABeAAD-AAE0AAHcACrfACqhAAAKAAGAAAFOAC2fAC1XACwZAAAoAC0lACzhAAAKAAGAAABqAAA6AABkAIBBAC6DAACSAFSFAEHPADOdAC_VAACqADBjAAC2ADDbAACwADFpAADyADHhAAC6ADJTAADwADLZAAC4ADNnAACkAAByADQVAACqADSbAACwADUZAAC4ADWTAADwADkjADZnAACOADbhAAAiADdRAAAYADfXAAA6ADhfAABAADjlAACKAAB8ADypADnXAAA6ADphAACIADrnAABSADtRAAEgADvfAADAADxlAABuAAB8AD8hAD1RAAAEAD3XAAA6AD5fAAAKAD7lAACGAAB0AEGnAD_XAAA6AEBRAAEgAEDfAADGAEFlAACWAAB0AAByAFBdAEKhAAC6AEMnAACkAEOjAAC2AEQpAADyAEeVAETZAACgAEVTAAAeAEXfAAAMAEZRAAAQAEbXAADMAEdlAABqAAB8AEsbAEhTAACaAEjZAAAsAEllAABqAEnRAAB6AEpXAABCAErfAABkAAB8AE2TAEvfAAAGAExRAAACAEzXAAD0AE1lAABqAAB0AFAZAE5lAABqAE7RAAB2AE9XAAAoAE_fAABkAAB0AAByAFLZAFEXAAAoAFGRAAB2AFKfAFJhAAAKAABwAABeAFRhAFOfAAAKAFQlAACGAACCAAGAAHmPAHJdAFoZAFXhAAGAAFZfAADEAFblAACCAFdRAAB2AFfXAAAoAFhpAAAuAFjbAAAsAFljAACMAFnVAACgAAB0AF8TAFrfAAAGAFthAACEAFvjAAAwAFxbAACaAFzVAAAeAF1pAAIEAF3XAAD0AF5RAAACAF7lAAFwAAB0AGOhAF_RAAAEAGBVAACiAGDbAACYAGFXAAE2AGHfAAAKAGJlAACGAGLjAAAiAGNpAACIAAB0AGgnAGRbAABOAGTfAADGAGVRAAB4AGXXAAA-AGZlAACWAGbVAACsAGdjAACOAGfpAABSAAB0AGqRAGjjAAAYAGlVAAAQAGnbAAB6AGppAAB-AAByAG0lAGtbAACUAGvVAAC8AGxjAACKAGzpAABuAAByAG-fAG3VAAAMAG5bAADCAG7jAABAAG9pAADAAAByAHIXAHBbAABCAHDVAADMAHFjAAEoAHHpAABEAAByAAB8AHlnAHMfAADGAHeZAHPXAAAoAHRlAACWAHTRAAB2AHdTAHWbAAAsAHYVAAAeAHajAAAwAHcpAAAuAAB0AACQAHgjAACOAHkTAHjVAAAeAADeAACQAACmAIATAH_ZAHqXAAAoAHsRAAACAH-hAH9nAHwfAAAGAHylAACGAH0bAAAsAH8dAH3VAAAeAH5jAAAiAH7pAAAuAAB0AABeAAGiAAGgAACyAAD4AKfXAIEZAAAoAJWPAIldAIYDAIJFAADKAILTAAD0AINnAAA-AIPhAAE2AIRbAABCAITVAADMAIVjAAEoAIXpAABEAAByAIifAIbTAAAGAIdnAAA-AIfhAAAKAIhlAAEkAAFQAIkhAAE2AAAIAI7DAIoFAADKAI6fAIrnAAA-AItTAAAGAIvhAAAKAIxVAAAMAIzpAABEAI5RAI2bAABCAI4jAAAYAAByAAEOAABkAJRfAI-nAAA-AJQlAJBTAAAGAJDhAAAKAJPRAJGjAAAYAJIVAAAMAJOFAJLbAABCAJNpAABEAAByAACcAAAAAAFQAJVlAJUTAAD0AAF0AAF2AKCfAJZnAAA-AJ_dAJsDAJdFAADIAJfTAAAGAJrlAJihAAAKAJkpAABEAJmVAAAMAJobAABCAJqjAABAAAByAAHqAJ-lAJvTAAAGAJ9RAJyhAAAEAJ0VAAAMAJ2jAAAYAJ8FAJ5bAABCAJ7pAABEAAByAACyAAAAAAFQAKBhAAAKAAGAAKcdAKZDAKUFAKHjAAC0AKJpAABEAKLbAABCAKNVAADMAKPnAAA-AKRhAACcAKTTAAD0AAByAKYlAKXTAAD0AAHoAAHqAKbTAAD0AAF0AKeTAAD0AAF8AOLDAMgFALfdAKyPAKlRAAHWAKnfAADIAKplAAC-AKrhAACcAKtTAAD4AKvZAACyAKxnAACmAAB8AK0fAADIAK2lAAC-AK4jAAC0ALIRAK7VAAAQAK9bAAB6AK_hAAAEALBpAAEEALDTAAACALFZAAB2ALHnAACmAAByALKpAAEEALUVALNhAACcALPTAAAeALRZAACgALTnAACmAAB8ALebALXnAABOALZTAACaALbZAAAsALdhAACcAAB8AAB0AMXPALiRAAHWALkVAACoALmbAACuAL0fALpjAABAALrpAADAALtTAAAGALvZAACyALxhAAAKALznAADGAAByAMClAL3ZAACeAL5jAACKAL7pAABuAL9TAAD4AL_hAACGAMBnAACWAAByAMMjAMFTAAAwAMHZAACyAMJhAAAiAMLnAACOAAB8AMWpAMPZAAAuAMRTAAD4AMThAACIAMVnAABSAAB8AAB0AMflAMahAACGAMeTAMdRAAACAABwAACEAAEkAOKPAODdAM2fAMlTAAAGAMnZAADEAMphAAAKAMrnAADGAMtRAABeAMvVAAAMAMxbAADCAMzjAABAAM1pAADAAAByANIRAM5hAAAEAM7ZAAB2AM9TAAACAM_nAAB4ANBjAAAYANDbAAB6ANFVAAAQANHpAAB-AAByANalANLZAACCANNTAAFwANPbAACUANRhAACGANTnAACWANVVAAC8ANXjAACKANZpAABuAAByANkhANdVAACiANfbAACYANhjAAAiANjpAACIAAB0ANuTANnjAAAwANpbAACaANrpAAIEANtVAAAeAAB0AN4ZANxpAAAuANzbAAAsAN1VAACgAN3jAACMAAB0AOCnAN7bAABOAN9VAACsAN_jAACOAOBpAABSAAB0AAB8AOJfAOGhAAAKAOIpAADAAABsAABkAAA6AO7PAOcdAORfAOQTAAAGAAHcAOVlAOUTAAFwAAF0AObhAOYRAAAEAOaTAACEAAAAAAAIAOgfAOfnAADGAAD-AOmlAOlTAOkhAACGAAAIAAF0AO6FAO5TAO4ZAO3nAOsRAAACAO2hAOvVAAAeAOxbAAAsAOzjAAAiAO1pAAAuAAB0AAAIAAD-AAAOAAF0AABkAPVdAPUTAPTnAPSZAPBfAAAGAPDlAACWAPFRAAACAPRhAPIVAAAeAPQFAPLbAAAsAPNjAAAiAPPpAAAuAAB0AAA6AAAIAAAOAAD-AAHcAPbFAPalAPZhAACGAAE0AAEkAAA6AbINAUFPAQydAQFDAPiFAAAcAP0BAPlXAAFkAPnVAAEyAPpbAAE6APrjAABcAPtpAAE4APvfAAE8APxlAAE-APzRAAIWAAB0AP2ZAAEUAP4TAAEGAP6VAAEyAP8bAAE6AP-jAABcAQApAAE4AQChAAD8AQEnAAESAAByAQHZAAEUAQnBAQYFAQLVAAEyAQNbAAE6AQPTAAEGAQRpAAE4AQTjAABcAQVhAAD8AQXnAAESAAByAQaTAAEGAQcVAAEyAQebAAE6AQgjAABcAQipAAE4AQkhAAD8AQmnAAESAAByAQpTAAEGAQrnAAESAQthAAD8AQxlAQwXAAEkAAAOAAFQASQFARxBAQ2DAAAcAQ4XAAA6AQ6VAAEyAQ8bAAE6ARMjAQ_TAAAwARBZAAEUARDfAABMARFlAABYARHRAADcARJhAAAiARLnAACOAAB8ARcpARPZAAAuARRfAAFgARTlAAFiARVRAAEgARXTAAEGARZhAACIARbnAABSAAB8AReTAAEGARgZAAEUARohARjfAABiARllAAIIARnRAAEgAAB0ARwnARrRAAEgARtfAAIMARvlAAIKAAB0AAByARzDAAAcAR1ZAAEUAR3TAAEGASPXAR6nAAGeASAhAR9VAACiAR_fAAGcAAFSASORASNfASMlASFVAADOASHbAAEAASJjAADcASLpAAECAAByAAFQAAAIAAAAAAAOATYBATPDASUXAAFkASWVAAEyASYbAAE6ASojASbTAAAwASdZAAEUASffAAFIAShlAAFCASjRAADcASlhAAAiASnnAACOAAB8AS4pASrZAAAuAStfAAFGASvlAAFAASxRAAIWASzTAAEGAS1hAACIAS3nAABSAAB8AS6RAAIWATEfAS9TAAEGAS_ZAAEUATBhAAAIATDnAAFSAAByATOlATHZAAEUATJTAAEGATLhAAFyATNnAAFQAAByAAB0ATRZAAEUATTTAAEGATXnATWjAACOAAD6AACmATaZAAEUAT-DATdVAAEyAT3XATgbAAEAATqjATjTAAAwATlnAACOATnhAAAiATpRAADcAAEOATspAAECAT2RAT1fATwTAAEGATyhAAGcAT0nAAGeAAByAABkAAGYAT9jAT6TAAAwAT8hAAAiAAHYAADsAUATAAEGAUEXAUDnAAGeAACmAAAOAX9dAWMFAVbBAUKDAAAcAUMpAAE4AUOjAABcAUwVAURhAACiAUhbAUUnAABOAUWTAAAeAUYlAABqAUaZAAAsAUcRAAEWAUeXAABQAUgfAABkAAB8AUjfAABkAUlRAAEWAUnXAABaAUplAABqAUrTAAAeAUtZAACgAUvnAAESAAB8AVCbAUzlAABqAU1nAABOAU3TAACaAU5ZAAAsAU7hAAD8AU9RAAIQAU_XAABQAVBfAABkAAB8AVEfAABkAVGlAABqAVQXAVJZAAAyAVLnAABUAVNTAAIaAVPhAAD8AAByAVaRAVThAAD8AVVTAAHKAVXZAAIOAVZnAAESAAByAAB0AVdDAAAcAVfnAAESAVxZAVipAAAuAVqTAVlVAAAeAVnjAAAwAVplAAIkAAFQAVshAAD8AVwfAVvlAAIkAAFQAAAIAV5TAV0hAAD8AV4lAV3fAAIYAAAIAAFQAV7hAAD8AWLlAWKfAWJXAWIRAWBVAADQAWDpAAEKAWFbAAEIAWHjAABcAAByAAAAAAAOAAAIAAFQAXyDAXPBAWQpAAE4AWSjAABcAWkVAWVfAADQAWXlAAE-AWZXAAEwAWbhAACiAWdRAAH-AWfnAAESAWhTAAAeAWjZAACgAAB8AW2bAWnnAABOAWplAAEIAWrTAACaAWtZAAAsAWvfAAE8AWxRAAH8AWzXAAEuAW1hAAD8AAB8AW4fAAE8AW6lAAE-AXEXAW9nAAD-AW_TAAHcAXBZAAAOAXDhAAD8AAByAXORAXHTAAAAAXJZAAGSAXLhAAD8AXNnAAESAAByAAB0AXdVAXSZAACgAXUhAACiAXWTAAAeAXYnAAESAXclAXbRAADSAAEgAAHqAXfjAABcAXhpAAE4AXlbAXklAAEIAADkAXxlAXwfAXpTAAIYAXrZAAIkAXthAAD8AXvnAAESAAByAADuAADkAX8TAX1nAAESAX7ZAX4VAAAeAX6jAAAwAADaAACyAAD4AZfFAYOBAYBDAAAcAYJTAYEXAAIaAYGbAACaAYIjAAAwAAEiAYNhAYMfAABiAAF8AACEAYQDAAAcAY-ZAYxTAYonAYlhAYWjAAAiAYYVAAAeAYabAAAsAYcpAAAuAYkRAYjXAYifAYhlAAB8AAEcAAGGAAEiAAGIAYnVAAAeAAEmAYuhAYrVAAAeAYtbAAAsAAEYAYwVAAAeAAEmAY9hAY2nAY1jAAAiAAG2AY8fAY7XAY6jAAAiAAG2AAD-AAFSAACEAZehAZXTAZKnAZDjAAAiAZFbAABOAZJlAZIpAABSAAEaAACCAZWlAZVRAZOVAAAeAZUfAZTXAZSbAACaAAEYAAAOAAFOAAGSAACCAZdfAZclAZbjAAAiAAG2AACCAAFOAAGAAaVDAZ0BAZtZAZkXAAAOAZqfAZnhAAAIAZpTAAF0AACEAZsRAAGSAABeAZzhAZwfAAAIAZylAAFyAACCAAGAAaOhAZ3jAAAiAZ5VAACiAaNfAaMlAZ9pAACIAaLXAaKRAaDbAaCTAACaAAG2AaJTAaIZAaHnAAB8AAEYAAEaAAG2AAEgAAA6AABqAABkAaUZAaTRAaSVAACgAAEmAABwAAGAAavBAauTAatZAaaVAAAeAashAarnAaejAAAiAagbAAAsAaipAAAuAaqRAapXAaofAanlAAB8AAEcAAGGAAEiAAGIAACmAACcAACyAAD4AbHTAbGZAbFhAbEnAa1VAAAeAa3jAAAiAa5bAAAsAbDlAa8pAAAuAbCXAbBRAbAfAAB8AABkAAEgAAA6AABqAACmAACcAACyAAD4AhADAezBAeIPAdfdAbeFAbPVAACoAbRTAAD4AbTZAACyAbVnAACmAbXhAACcAbZbAACuAbbpAAEEAbdjAAC0AAByAbyZAbhfAAFOAbjlAACCAblXAAAOAbnRAAGSAbphAAGAAbrpAAAuAbtbAAAsAbvjAACMAbxVAACgAAB0AcGTAb1fAAF0Ab3hAACEAb5XAAHcAb7RAAAAAb9lAAF4Ab_jAAAwAcBbAACaAcDVAAAeAcFpAAIEAAB0AcYnAcJfAAFSAcLXAAD-AcNRAAIAAcPlAAFQAcRbAABOAcTVAACsAcVjAACOAcXpAABSAAB0AcqhAcbVAACiAcdXAAE0AcfRAABwAchfAAAIAcjlAAFyAclbAACYAcnjAAAiAcppAACIAAB0Ac0fActVAAFKAcvbAAFEAcxjAAFIAczpAAFGAAByAdAXAc3lAAEkAc5bAAEuAc7VAAEwAc9jAAEqAc_pAAEsAAByAdURAdLlAdEVAAFMAdGbAAEcAdIjAAFCAdKpAAFAAAByAdNVAAH-AdPbAAH8AdRjAAGIAdTpAAH6AAByAdelAdXVAAFMAdZbAAEcAdbjAAFCAddpAAFAAAByAAB8AdtFAdiXAAA6AdkRAAEgAdsfAdnVAACoAdrlAdqjAAFCAAGOAAEQAAFUAeDXAeCfAdxnAAD-AdzZAAAOAd1TAAF0Ad3hAAAIAd5VAAEwAd7pAAEsAd9jAAFIAeBRAeAbAAEuAAByAAFeAAFUAeHfAeGnAAFSAAH2AAFUAeodAehfAeMFAABkAegXAePZAAAOAeRnAAD-AeTTAAF0AeVVAAEwAeXpAAEsAeflAeahAAAIAecjAAFCAeebAAEuAAByAAHiAAEMAenXAekZAAAOAemTAAHcAAHaAAEMAeyfAexXAesZAAAOAewlAevhAAAIAAGAAACCAAEMAAFUAfxPAfIdAfHFAe4jAAC0Ae6hAACcAe8ZAACyAe-TAAD4AfAnAACmAfCVAACoAfEbAACuAfGpAAEEAAByAABGAfwFAfLVAACoAfZjAfOnAACOAfQTAAAwAfYXAfTZAACyAfVhAAAiAfXRAAGuAAFeAAH2AfvRAfcTAAA2AfknAffpAABSAfhbAABOAfjXAAGiAAICAfmZAACyAfuXAfphAAGgAfrbAACuAftpAAGwAAByAAH2AAGOAABGAgbdAgaFAf1jAAC0Af_VAf4ZAACgAf6TAAAeAf8hAACcAf-fAAHmAAHaAgLbAgCZAAAsAgEnAABOAgGTAACaAgKfAgJlAAHkAAHiAAG6AgNpAAEEAgZfAgYlAgRTAACQAgTZAAF6AgVhAACcAgXnAACmAAByAAG4AAG6AABGAg_FAg2hAgfjAAAiAg1RAg0lAgjVAACiAgzfAgmpAACIAgyXAgrbAgqTAACaAAG2AgxTAgwZAgvnAAB8AAEYAAEaAAG2AAEMAAFUAAEQAAA8Ag-RAg9ZAg8XAg7VAAAkAAEmAAEMAAGAAAA8AABGAkuPAjrdAhkhAhFZAAGAAhfBAhaFAhJVAACiAhLRAABwAhNTAACEAhPbAACYAhRXAAA6AhTjAAAiAhVpAACIAhXfAABkAhZlAABqAAB0AhcTAACEAheRAABwAAA4AhhTAACEAhjRAABwAAAAAjEBAidFAh4ZAhplAABqAhrjAACMAhtpAAAuAhvfAABkAhxbAAAsAhzVAACgAh1RAAEgAh3XAAA6AAB0Ah6fAABkAh8lAABqAiKTAh_jAAAwAiBpAAIEAiDbAACaAiFVAAAeAiHRAAEgAiJXAAA6AAB0AiYnAiNbAABOAiPRAAEgAiRXAAA6AiTVAACsAiVjAACOAiXpAABSAAB0AiaXAAA6AicRAAEgAAB8Ai1ZAikTAihjAAAwAijfAAF8AAGmAiynAinbAAAsAixRAiqjAACMAisVAACgAiupAAAuAiwlAACCAAG8AAA4Ai0lAACCAAG8Ai5TAi4fAAF8AAGmAjDRAjAnAi_XAi-fAABeAAGmAAHyAjCfAABeAAGmAAA4AjSZAjLTAjIjAAAwAjKfAAF8AAAIAjRfAjQXAjPlAACCAAFyAAHcAAAIAjaTAjXnAjWfAAF8AAAIAjZfAAF8AAAIAjqFAjjnAjifAjhXAjgRAABeAAAAAAAOAAAIAjpfAjolAjnXAAEkAAAOAAFQAAAIAABGAkRBAj0FAjvXAAA6AjznAjypAABSAAICAAH2AkQhAkPnAj4jAAAiAkKZAkJTAj8VAAAeAj-pAAAuAkAbAAAsAkIRAkHXAkGfAkFlAAB8AAEQAAFUAAICAAGOAAD6AkOTAkNVAAAeAADeAAD6AACmAACcAktFAksnAkrhAkWjAAAiAkoZAknTAkaVAAAeAkcpAAAuAkebAAAsAkmRAklXAkkfAkjlAAB8AAEQAAFUAAICAAGOAAGoAkqpAABSAAGKAAGMAAGaAABGAlydAlVFAk6BAk3VAk0ZAACgAk2lAABqAAHiAk5fAABkAAG6AlUZAlTTAk-VAAAeAlQnAlBbAAAsAlDjAAAwAlPhAlGpAAAuAlORAlNXAlMfAlLlAAB8AAG4AAG6AAEMAAA8AAHOAlSbAAAsAAIeAAHEAAHCAlxBAlwTAlvZAlaVAAAeAluhAlrnAlejAAAiAlgbAAAsAlipAAAuAlqRAlpXAlofAlnlAAB8AAG4AAG6AAEMAAA8AltjAAAiAADaAADgAACyAAD4AABGAmuBAmXFAmOhAl3jAAAiAmNRAmMlAl7VAACiAmLfAl-pAACIAmKXAmDbAmCTAACaAAG2AmJTAmIZAmHnAAB8AAEYAAEaAAG2AAEMAAFUAAEQAAA8AmWRAmVZAmUXAmTVAAAkAAEmAAEMAAGAAAA8AmthAmsTAmrZAmqnAmdjAAAiAmfVAAAeAmhbAAAsAmpRAmolAmnfAmmXAAB8AAEMAAFUAAEQAAA8AACmAACyAAD4AACcAnGFAnFZAnETAnDnAnChAm1jAAAiAm3VAAAeAm5bAAAsAnBRAnAlAm_fAm-XAAB8AAEMAAFUAAEQAAA8AAGMAAGaAAHEAAHCAABGA_hHAykNAr3PAoYdAnxBAnOFAABGAngDAnRlAAEQAnTfAAFUAnVRAAA8AnXXAAEMAnZTAAHEAnbZAAHCAndhAAGMAnfnAAGaAAB8AniRAAA8AnklAAEQAnmfAAFUAnoXAAEMAnqVAAEyAnsbAAE6AnujAABcAnwpAAE4AAB0AnzRAAA8An1lAAEQAoNDAn4fAAFUAn6XAAEMAoEFAn9hAACcAn_TAAD4AoBZAACyAoDnAACmAAB8AoGVAAEyAoIbAAE6AoKjAABcAoMpAAE4AAB0AoPfAAFUAoRXAAEMAoXTAoWZAoVhAACEAAAIAAAOAAAAAp8FAobBAABGApZDAoeRAAA8AogXAAEMAoiVAAEyAoylAolbAACUAonjAACKAoppAABuAorZAACyAotTAAD4AovhAAG8AoxnAAHsAAByApCfAo1TAAD4Ao3nAAHuAo5ZAACyAo7hAAGmAo9bAAE6Ao_jAABAApBpAADAAAByApEbAAE6ApOjApHTAAD4ApJZAACyApLhAAAaApNnAAIcAAB8ApYpApRZAACyApTTAAD4ApVhAAG-ApXnAAHwAAB8AAB0ApbXAAEMApdRAAA8AplfApilAphTAAHaAAAAApkTAAHaAAAAAprlApqTAppZAAHiAAAOAAAAAp7TAp6ZAp5nAp4hApxVAAEyApzbAAE6Ap1jAAHeAp3pAAHgAAB0AAAIAAD-AAAOAAAAArgBAq_DAqAVAAEyAqCbAAE6AqUjAqFTAAGEAqHZAAHCAqJRAAAYAqLnAAFoAqNhAAGCAqPXAAEMAqRfAABAAqTlAACKAAB8AqmpAqXZAAHAAqZXAABEAqbfAADAAqdlAABuAqfRAAA8AqhTAAHEAqjhAAHQAqlnAAFqAAB8AqoTAAHEAqqZAAHCAq0nAqtXAAD-AqvfAAFSAqxlAAFQAqzRAAA8AAB0Aq-hAq3RAAA8Aq5XAAEMAq7fAAAIAq9lAAFyAAB0AAByArBVAAEyArDbAAE6ArNjArGRAAAYArIfAABAArKlAACKArMTAAHeAACQArTpArQXAABEArSZAAHgAADeArfTAreZArXRAAA8ArZXAAEMArbfAAHaArdlAAHiAAB0AADeAAD6AriXAAEMArsDArlRAAA8ArrfAroVAAAMArqpAADAAABsAABkAr2fAr1lArwRAAA8AryVAAAMAr0ZAAHiAAAOAABqAABkAvndAtoFAr7BAABGAtLDAr-lAAEQAsAfAAFUAsgRAsDhAACcAsFjAAAYAsTXAsIbAABCAsKpAABEAsMVAAAQAsOTAAA4AsQZAAGUAsSnAACmAAByAsVbAAB6AsXVAAAQAsZnAACmAsbTAAA4AsdZAAGUAsfpAAE4AAByAsyXAsjpAABEAslVAADMAsnnAACmAspTAAH0AsrZAAHyAsthAACcAsvbAABCAsxjAABcAAByAs0hAACcAs2nAACmAtATAs5jAABcAs7VAAG0As9bAAGyAs_pAAE4AAB0AtKZAtDVAAGQAtFbAAFWAtHjAABcAtJpAAE4AAB0AAB8AtNlAAEQAtPfAAFUAtTXAtSnAAH2AAFQAtXRAtWhAAFeAAAIAtnnAtmTAtlZAtkhAtdVAADUAtfbAAFuAthjAABcAtjpAAE4AAB0AAAIAAAOAAAAAAD-Au0DAurBAtspAAE4AtujAABcAuAVAtxfAAAMAtzXAADMAt1lAAEQAt3RAAAQAt5hAADUAt7TAAGqAt9ZAAFaAt_nAAGaAAB8AuSbAuDlAACUAuFnAAFuAuHRAAB6AuJTAAGsAuLXAABCAuNfAAFUAuPZAAFYAuRhAAGMAAB8AuUnAAGaAuWhAAGMAugTAuZfAAFUAubRAAAAAudXAAHcAuflAAEQAAB0AuqZAujlAAEQAulRAAGSAunXAAAOAupfAAFUAAB0AAByAutlAAEQAuvfAAFUAuzXAuyVAADMAADuAAA6Au2lAAEQAveBAvFRAu6VAAAQAu8jAAAYAvEnAu_bAAB6AvBpAAE4AvDhAAFeAADgAADaAvNXAvIVAADMAvKpAABEAvMnAAH2AAH4AvPfAAFUAvdnAvcTAvbhAvUVAADUAvWbAAFuAvYjAABcAvapAAE4AAB0AAGgAAA2AAGiAvmRAvlXAviVAAAQAvkfAAFUAADuAAA6AAEgAw7FAv2DAvrBAABGAvxhAvufAAGmAvwRAAF-AABeAv1RAv0ZAAGUAAGAAABwAv4BAABGAwifAwZlAwSRAwNXAv-VAAAMAwAbAABCAwCjAAAYAwEpAABEAwMhAwLTAwKZAwJnAAB8AAEYAAEaAAG2AAEmAwPjAAAYAwRbAAB6AAEiAwWXAwVjAABAAAGIAwYjAABAAAGIAwhXAwgZAwdVAAAMAwfbAABCAAEcAACCAAEkAw6RAwxlAwoXAwnVAAAQAAGGAwwTAwvZAwsbAAB6AwujAAAYAAEiAAAOAAF0Aw5XAw4ZAw3TAw2VAAAQAAGGAAF0AACCAAEkAABeAxtDAxUBAxLZAxGTAxBXAAAOAxDRAAAAAxFfAAF0AABeAxKfAxJjAABAAAG2AAF8AxPfAxOhAAAIAAGAAxTTAxSRAAAAAABeAAF8AxsfAxrlAxqRAxpXAxaVAAAMAxcbAABCAxejAAAYAxgpAABEAxohAxnTAxmZAxlnAAB8AAEYAAEaAAG2AAEmAAA6AAEgAABqAABkAyLBAyERAxxVAAAQAxzjAAAYAyDTAyCZAx3bAAB6AyBnAyAhAx_XAx-fAx9lAAB8AAEcAAGGAAEiAACcAACmAACyAAD4AyKhAyJfAyIjAABAAAGIAABeAABwAyjlAyifAyhRAygXAyRVAAAMAyTjAAAYAyfhAyWbAABCAyYpAABEAyeTAydZAycnAAB8AACmAACyAAD4AACcAAA6AAEgAABkAABqA4gBA2lPA1KdA03DAy6FAyrTAAD4AytZAACyAyvhAACcAyxnAACmAyzVAACqAy1bAACwAy3jAAC2Ay5pAADyAAByAzMZAy9lAACCAy_fAAFOAzBXAAAOAzDRAAGSAzFpAAEaAzHjAAFmAzJVAAFaAzLbAAFYAAB0AzgTAzPfAAF0AzRjAAGEAzTlAAF4AzVRAAAAAzXXAAHcAzZhAACEAzbVAAGqAzdbAAGsAzfpAAISAAB0Az8nAzjfAAFSAzllAAFQAznRAAIAAzpXAAD-AzzhAzsVAAEmAzubAAEYAzwjAAFoAzypAAFqAAB0Az1VAAIUAz3bAAEYAz5jAAFoAz7pAAFqAAB0A0OhAz_RAABwA0BlAAFyA0DfAAAIA0FXAAE0A0HVAAEmA0JbAAHSA0LjAAGCA0NpAAHQAAB0A0YRA0RjAAAYA0TVAAAQA0VbAAB6A0XpAAB-AAByA0ilA0bbAACUA0dVAAC8A0fjAACKA0hpAABuAAByA0sfA0lVAAAMA0nbAADCA0pjAABAA0rpAADAAAByA02XA0vbAABCA0xVAADMA0zjAAEoA01pAABEAAByAAB8A1JFA06VAACqA08bAACwA0-jAAC2A1ApAADyA1CRAAEgA1ElAABqA1GfAABkA1IXAAA6AAB0AAAcA18DA1VFA1OTAAD4A1QZAACyA1UnA1TlAAFQAAIkAAESA1tZA1oTA1ZXAAAOA1bfAAF0A1dRAAAAA1flAAF2A1hVAAFaA1jbAAFYA1ljAAGEA1npAAHAAAB0A1sfA1rnAAFSAAESAAIYA13TA1wfAAF0A12lA1zjAACKA11pAABuAAHGAAIkA17nA16fAAFSAAIYAAESA2kFA1_VAACqA2BbAACwA2LjA2EfAABAA2GlAACKA2IRAAAYA2KTAAIoAAIYA2XpA2WTA2PXAAA6A2RZAAImA2TfAADAA2VlAABuAAIkAAHIA2jTA2iZA2bRAAEgA2dXAAA6A2ffAAHoA2hlAAHqAAB0AAHGAAHIAAAcA3vdA3KDA3JZA2yFA2rXAAAOA2tlAABqA2vfAABkA2xhAACcAAGcA20XAAAOA24fA23nAAFSAAGeA26lAAF2A28RAAGSA3ITA2_VAAFaA3HhA3CbAAFYA3EjAAGCA3GpAAHAAAB0AAGcAAEGAAEUA3uFA3ZXA3OVAADMA3QpAABEA3SbAABCA3UjAAC2A3YhA3XZAAHYAAEUAAHUA3bfAABkA3dlAABqA3thA3gRAAEOA3sZA3rnA3kVAAGkA3mbAAFsA3ojAAC2A3qpAADyAAB0AAGeAAA0AAGcAAAcA3_DA3-ZA39TA30XAAAOA32bAAFYA38nA35fAAFSA37lAAFQAAEcAAESAAEGAAEUA4fZA4eTA4LVA4EXAAASA4KnA4HRAAAQA4JfAAAMAABeAAESA4dhA4cnA4bfA4QbAACAA4SjAABAA4aXA4VpAABEA4ZRA4YlAAB8AAEcAAGIAAEiAAGGAAESAAD8AAEGAAEUA8gPA7JdA5UfA4lRAABeA5FDA44FA4pVAAAMA4rTAACQA4tbAADCA4vZAACyA4xjAABAA4zpAADAA41nAACmA43hAACcAAByA5CXA47lAAEkA49VAAAMA4_bAABCA5BTAAF8AAHKA5ETAAF8AAHKA5LlA5IXAAEkA5KTAAF8AAAAA5RXA5OVAAAMA5QTAAF8AAAAA5TTAAF8AAAAA66DA6jFA52RA5ZhAABwA5bjAAAYA5plA5ebAAB6A5gZAACCA5iVAAAQA5knAACmA5mpAABuA5oTAAA2AAByA5rTAAA2A5tbAAB6A5vpAAB-A5xVAAAQA5znAACmA51ZAACyAAByA6KlA55ZAACCA57XAAEkA59TAAD4A5_bAACUA6BVAAC8A6DhAACcA6FjAACKA6HnAACmA6JpAABuAAByA6MhAACcA6cXA6PjAAEoA6RnAACmA6TZAACyA6VTAAD4A6XVAADMA6ZbAABCA6bpAABEAAByA6eTAAD4A6gZAACyA6inAACmAAB8A6tXA6mlAAEkA6shA6pRAABwA6rTAACEAABgAABiA6xRA6whAABwAABiA65TA62lA61ZAACCAAAyA64hAACEAABiAABgA7ClA69XAAEkA7BTA7AZAACCAAAOAAF0A7IhA7FRAABwA7HTAACEAAAAAAAIA7_FA7iDA7RRA7OTAAA2A7QjAAAYAAHIA7ZXA7UVAADMA7WpAABEA7YZAACyAAHGA7ffA7cjAABAA7eTAAD4AAHIA7hTAAD4AAIYA7-fA79lA74XA7njAABAA7ppAABEA73RA7sVAAAMA7ubAABCA72TA71ZA70hA7znAAB8AAESAAD8AAHGAAHIAAHMA76jAABAA78pAABuAAIqAAE-AAE8A8fDA8efA8ZXA8YlA8FpAABEA8VRA8IVAAAMA8KbAABCA8MjAAAYA8UTA8TZA8ShA8RnAAB8AAESAAD8AAHGAAHIA8XVAAAMAAGYAABqA8dlA8cpAABuAABsAABqAABkAAAcA94dA9VFA86DA8vXA8mVAADMA8obAABCA8uTA8rjAAD6A8thAACcAAHUAAEGA8zfA8ynAACmAAGeA85ZA82lAAF6A84hAACcAAGcAAA0A9UXA9RfA9QRA8_VAAAMA9BbAABCA9PlA9EjAAAYA9GpAABEA9OTA9NZA9MhA9LnAAB8AAIGAAHUAAEUAAEGAAIiAAIWA9TVAADMAAIgAAFkA93DA92XA9xfA9slA9rRA9cVAAAMA9ebAABCA9gjAAAYA9ipAABEA9qTA9pZA9ohA9nnAAB8AAIGAAHUAAEUAAEGAAEgA9uVAAAMA9wbAABCAAFcA91TA90VAADMAADuAABgAAA6AAAcA_GDA-tFA-sZA-dfA-KbA9_VAAAMA-JhA-CjAABAA-ITA-FXAABCA-HnAACAAAESAAEGAAD8A-MjAABAA-cTA-bXA-QVAAAMA-ahA-ZnA-UpAABEA-YRA-XlAAB8AAEcAAGIAAESAAD8AAEiAAEGA-rTA-iXA-hVAAASAAGGA-qRA-lbAAB6A-pnA-oVAAAQAAGGAAESAABeAAEGAAEUA_FXA_EfA_DlA_CRA-zVAAAMA-1bAABCA_BhA-4jAAAYA-6pAABEA_ATA-_ZA--nAAB8AAESAAEUAAEGAAD8AAEgAABqAABkAAA6A_gFA_ffA_eXA_dlA_cRA_NVAAAMA_PbAABCA_bhA_SjAAAYA_UpAABEA_aTA_ZZA_YnAAB8AAESAAEUAAEGAAD8AAIWAAE-AAFkAAE8AAAcBKPNBD6PBAhdBAKFA_5BA_sDA_plAABqA_rhAACcAACGA_ulAABqA_wRAAEgA_yXAAA6A_0fAABkA_4hA_3TAACEAAACAAAEBAJDA_8hAACcA_-TAAD4BAAZAACyBACnAACmBAIRBAHlBAGXAAEkAAAoAACGAAACAACSBAclBAXRBAOVAADOBAQbAAEIBASjAABcBAUZAACCBAWXAAEkAAAoBAbTBAaZAACCAAB2AAACBAghBAfZAAGAAACeAACGBBlFBBKBBArDBAmXAAA6BAoRAAEgBAqTAAD4AAACBAtXAAA6BAvRAAEgBA1lBA0TBAzZAAHqAAAoAAACBA5fBA4TAAHoAAACBBJTBBIZBBHhBBGnBA_VAAEyBBBbAAE6BBDjAAHeBBFpAAHgAAB0AAA-AAAEAAAoAAACBBkDBBNTAAD4BBPZAACyBBjRBBShAAGgBBiXBBVnAAGiBBhfBBglBBZVAADOBBbbAAEABBdjAADcBBfpAAECAAByAACGAAAGAAAoAAACAACSBDJBBCaDBCBXBB-RBBrTAAAABBtZAAAOBB9fBB8lBBxnAAD-BBzVAADOBB1bAAEABB3hAAAIBB5jAADcBB7pAAECAAByAACeAAAGBCATAAHcAAACBCFRBCETAAAAAAD0BCZTBCYZBCJfAAF0BCLlAAF2BCXhBCWnBCPVAAEyBCRbAAE6BCTjAAHeBCVpAAHgAAB0AAA-AAAEAAAoAAACBC8TBC7lBCwRBCfVAADOBChjAADcBCvXBCufBClbAAEABCtZBCopAAECBCshBCrnAAB8AACmAACcAADeAADIAADiBC6hBC5ZBC4nBC1pAAHgBC3VAAEyAAGWAACmAAB2AAAEAAC-BDIfBDHRBDGXBDFlBDCVAADOBDEjAADcAAD6AAC-AAD0AAACAAAGBD5DBDsXBDhRBDgfBDflBDQVAADOBDSjAADcBDUbAAEABDeZBDXpAAECBDdTBDchBDbnAAB8AACkAAC6AAD2AADqAABqAABkBDrhBDqTBDpZBDmpAAECBDoVAAEyAAGYAAB2AAACAAAEBD4hBD3TBD2nBD1ZBDyVAAEyBD0jAAHeAADsAAAoAAA-AAD0AAC6AACSBHMdBFFFBEoBBEDDBEAlAABqBEChAACcAACGBEFlAABqBETXBEIfAABkBEShBELVAABaBENpAABWBEPRAAEOBERZAAHYAAB2AAAKBEVfAABkBEnhBEmnBEZRAAEOBElTBEkZBEdVAADUBEfbAAFuBEhjAABcBEjpAAE4AAB0AAAoAAACAAA-AAAKBFEDBErhAACcBEtnAACmBFDlBEyTBExfAACQAAAKBFCfBE1ZAAF6BFBRBFAXBE5VAADQBE7pAAEKBE9bAAEIBE_jAABcAAByAAAoAAACAAAGAACGAACSBGhDBF8BBFjlBFgfBFLnAAFQBFdRBFcXBFPTAAAABFRZAAAOBFTVAADQBFVhAAAIBFXpAAEKBFZbAAEIBFbjAABcAAByAAA-BFfhAAAIAAAEBFinAAFQAADGBFnfBFmnAAFSAACWBF7nBFqXAAD-BF6TBF5ZBF4hBFvRAAAABFxVAADUBFzbAAFuBF1jAABcBF3pAAE4AAB0AAAKAAAoAAAGAACWBGUlBGTRBGAVAADSBGSfBGRXBGEpAAEKBGGbAAEIBGIjAABcBGQTBGPZBGOhBGNnAAB8AADmAADoAAC4AADwAAA6AADuAAEgBGgZBGfTBGehBGZVAADUBGdnBGcbAAFuAAFcAACWAACGAADwAACeBHLBBHKRBG5lBGmVAADSBG4XBG3fBGqpAAEKBGsbAAEIBGujAABcBG2TBG1ZBG0hBGznAAB8AADaAADgAACyAAD4AADWAADKBHJnBHAVBG_ZBG-hAADUAACGAACeBHIZBHHhBHGTBHFjAABcAADYAAD4AACGAACeAACWAAHWAACSBJWFBI5hBICDBHZBBHSlAAFyBHYZBHXTBHWXAAAOAAEkAAFwAACCBH1ZBHwTBHtnBHeVAAAWBHgjAAAaBHibAAFWBHkpAAG-BHsRBHrXBHqfBHplAAB8AAEcAAGGAAEiAAGIBHvbAAFWAAEYBH0fBHzjAAAaAAG2AAAGBIBlBIAfBH5jAAAaBH_RBH-TBH9pAAG-AAEaAAG2AAB2AADEAACCBI4BBIplBIgfBIZXBIIpAABWBIWRBILbAABQBINjAABMBIPVAABaBIVTBIUZBITnAAB8AAEYAAEaAAG2BIYjAABMAAGIBIbjAABMBIfRBIebAAEeAAEiAAGIBIoRBIjbAAEeBInTBImVAAEWAAGGAAAGAABeBI3XBIwfBIvZBIubAABQAAEcAACCBI2TBI1ZBI0bAABQAAEcAACCAAAGAAEkAACSBJVRBJMBBJLlBJKXBJBDBJAZAAAOAAGABJJfBJEbAABQBJGpAABWBJIVAABaAAEmAAAKAAE2AACGBJUDBJTZBJSTBJRVAAGQAAEmAACEAAGAAACSAAAEBJ8BBJrDBJmTBJjZBJcRAAAABJihBJhnBJgfAAAIAABeAAB4AAAEBJlfAAF0AADEBJqhBJpfAAAIAAAGAACEBJ7RBJ6lBJ5fBJ4XBJ3hBJ2TBJ1ZBJ0nAAB8AACmAACyAAD4AACcAADKAADIAAC-AAHWBKODBKNhBKMlBKLfBKKXBKJRBKITBKHZBKGnAAB8AACkAAC4AADwAAEgAAA6AABkAABqAAC6AACSBLxPBLKdBK1FBKoDBKbBBKWTAAD4BKYZAACyBKaRAAEgAAACBKdTAAD4BKfhAACcBKhZAACyBKnRBKknAACmBKmfAABeAAAGAAACBK0BBKrlAABqBKtfAABkBKzhBKwRAABwBKyZAAGAAAB2AAAKAACSBLJBBLIDBK9TBK6hAACEBK8fAAF0AAAKBLBZBLAfAAFOAAAGBLHRBLEnAAIABLGfAABeAAAGAAACAAAcAABGBLmFBLZDBLOTAAD4BLYnBLXRBLSBAAEgBLWfBLVlAAH4AAEQAAAGAAACAAESBLlBBLklBLjfBLeRAAEgBLgXAAA6BLiTAAHoAAACAAFUAAEQAACSBLwBBLvDBLufBLtlBLsnAAFQAAESAAEQAAFUAAAcAABGBMZdBMQFBMDBBMCXBL5DBL4ZAAAOAAEUBL7fAABkBMBTBMAhBL_ZAAHYAAEUAAAKAAAGAAEMBMPDBMOZBMNTBMInAACmBMMXBMLfAACQAADGAAA-AAEGAAEUAACSBMYBBMXDBMWXBMVTAAHcAAEGAAEMAAAcAABGBMzBBMyZBMhDBMgTBMfXAAAOAAEMAAEGBMxFBMwTBMvhBMunBMtRBMslBMrfBMqXAAB8AAEMAAFUAAEQAAA8AAESAAD8AAEGAAAcAAEUBNHDBNGFBNFZBNETBNDhBNCnBNBRBNAlBM_fBM-XAAB8AAEMAAFUAAEQAAA8AAESAAD8AAEGAAEUAABGAACSBzKJBaxHBQENBOjPBN8dBNjBBNQDAACSBNSFAABGBNUZAAEUBNWTAAEGBNYhAAD8BNanAAESBNcRAAA8BNelAAEQBNgfAAFUBNiXAAEMAAB8BNlZAAEUBN3DBNoFAAAcBNqTAAEGBNshAAD8BNunAAESBNwRAAA8BNylAAEQBN0fAAFUBN2XAAEMAAB8BN5TAAEGBN7XAAEMAAAOBOGFBN_BAABGBOBDAAAcBODXAAEMBOFTAAEGAAHcBOUBBOJDAACSBOLZAAEUBONTAAEGBOTnBOQXAAA-BOSfAADGAACQAACmBOWXAAEMBOgDBOffBOaTAAAGBOchAAAKBOeZAAEUAAHYAABkBOiZAAEUAAAOBPLdBOwFBOnBAABGBOpDAAAcBOrfAAFUBOtlAAEQBOvnAAESAAFQBO-DBOzBAACSBO1lAAEQBO3fAAFUBO9RBO8XBO7TAAACAAHoAAA6AAEgBPKTBPBnAAESBPDRAAACBPJBBPGfAAAGBPIlAAEQAAH4AAEgAAD4BPhFBPOBAABGBPQDAAAcBPcTBPZZBPURAAACBPYnBPXfAAAGAABeAAIABPbfAAAGAAFOBPghBPffAAAKAAF0AACEBPvDBPkBAACSBPulBPtfBPohAAAKBPsRBPrZAAB2AAGAAABwAABkAABqBP9BBP8TBP7hBP6ZBP1RAAACBP5nBP4fAAAGAABeAACmAACyAACcAAD4BQDTBQCZBQBRAAACAAEgAACyAAD4BWaPBTJdBRAFBQbBBQKDAACSBQMhAAC6BQOlAABqBQQfAABkBQSXAAA6BQURAAEgBQWTAADwBQYZAAC4BQanAACkAAB8BQtDBQeRAAHWBQglAAC-BQifAADIBQkXAADKBQmhAACcBQoTAAD4BQqZAACyBQsnAACmAAB8BQzTBQwhAACEBQyfAAAGAAAIBQ3ZBQ2fAADEAAF0BQ_RBQ6hAAAEBQ8nAAB4BQ-fAABeAAAIAAAABRehBRDRAAAEBRNBBRGDAACSBRIZAAGABRKTAACEBRMVAAEmAAGQBRPlAACGBRRXAAE2BRbDBRUfAAAKBRabBRZpBRYVAAEmAABaAABWAABQBRdZAAGAAAAOBSWDBRhBAACSBRxlBRkXAAEkBRsfBRnTAAAGBRpZAACCBRrbAAEcAABQBRuZAACCBRwbAAEcAABQBR7fBR0RAABeBR6bBR3TAAAGBR5VAAGGAAEWAAEeBSDXBSCjBR_RAAGIBSBbAAEiAAEeAABMBSVpBSIRBSHjAAGIAABMBSUbBSTjBSSVBSNTAAG2BSPZAAEaBSRnAAEYAAB8AABaAABMAABQAABWBTABBSlZBSalAACCBScfAADEBSkjBSfRAAB2BShTAAG2BSjpAAEaAAG-AAAaBSrTBSofAAAGBSqjAAG2AAAaBSvnBSubAAEYAAFWBS_VBS-jBS9bBS8pBS1RAAGIBS3XAAEiBS5fAAGGBS7lAAEcAAB8AAG-AAFWAAAaAAAWBTIlBTDZAACCBTFTAAFwBTHXAAEkAAAOAAFyBVRFBT2DBTNBAACSBTPRAAHWBThlBTSnAACWBTcVBTVZAACeBTXhAACGBTZTAAD4BTbjAADYAABcBTeZAACeBTghAACGAADUBT1VBTkXAADKBTmfAADWBT0pBTzbBTyjBTrTAAD4BTtZAACyBTvhAADgBTxnAADaAAB8AABcAAEIAAEKAADSBUcBBUFlBT6ZAACeBT8TAADwBT-hAACGBUEVBUBnAACWBUDbAAFcAAFuAADUBUHRAAEgBUbVBUKfAADuBUMXAAA6BUapBUZbBUYjBURTAADwBUTZAAC4BUVhAADoBUXnAADmAAB8AABcAAEIAAEKAADSBU2lBUzfBUgnAACWBUyXBUjTAAAGBUlZAAAoBUnhAAAKBUxRBUwVBUvbBUujBUtpAAB0AAE4AABcAAFuAADUAAAAAAD-BU1nAACWAAFSBU6fBU5nAADGAAFQBVQnBU_RBU-hAAAEAAAIBVBXAAA-BVPTBVOZBVNVBVMhBVLpBVKbBVJjAAByAABcAAEIAAEKAAAIAADQAAAOAAAAAAFQBVvBBVUDAACSBVuhBVtnBVYlAACGBVqTBVbfAAAGBVpZBVeRAAACBVgXAAAoBVoVBVnpBVmbBVljAAByAABcAAEIAAEKAADQAAF6BVsfAAAKAACQAACmAACcBWVDBWUlBWHXBWGfBV1hAAAKBV3nAAA-BWFRBV6TAAACBV8ZAAAoBWEVBWDbBWCjBWBpAAB0AAE4AABcAAFuAADUAAEOAABkBWTfBWKhAAAKBWSVBWRpBWQRBWPZAAB2AAHYAAEOAABWAABaAABkAABqBWZlBWYhAACGAACcAABqBZ0dBYxFBXOBBWfDAACSBWtXBWihAAC6BWkTAAD0BWmnAAA-BWoZAAAoBWsVBWrjAADsAAHeAAEyBW5RBWwhAAAEBWyTAAACBW0ZAAB2BW4pBW3VAAGYAAEyAAECBW7fAABkBW9lAABqBXNVBXMjBXLbBXCZAADqBXKpBXFTAAD2BXHhAAC6BXJnAACkAAB8AAECAAEAAADcAADOBX-DBXdTBXSfAAAGBXURAAACBXWXAAD0BXYlAAC-BXcVBXbjAAD6AADcAADOBXflAAC-BXrRBXihAAAEBXkZAAB2BXmnAACmBXqpBXpVAAGWAAEyAAHgBX9VBX8jBXvXAADiBXxfAADIBX7bBX0ZAADeBX6pBX3hAACcBX5nAACmAAB8AAECAAEAAADcAADOBYYXBYVRBYCTAAACBYEZAAAoBYUfBYTlBYIhAAAEBYKnAAA-BYSVBYRbBYQjBYPpAAB0AAHgAAHeAAE6AAEyAAF2AAF0BYXTAAD0AAAABYcRBYbTAAACAAHcBYwTBYvZBYgfAAAGBYilAACeBYunBYtVBYsbBYrhBYqjBYppAAByAAECAADcAAAIAAEAAADOAAD-AAAOAAAABZNBBY0DAACSBZMTBZLZBY4RAAACBZKhBY7XAAAoBZJnBY-fAAAGBZAlAACGBZIVBZHbBZGjBZFpAAByAAECAADcAAEAAADOAAGiAAGgAACyAAD4BZtDBZsXBZrRBZmlBZjfBZUTAAACBZWZAAAoBZYhAAAEBZanAAA-BZiVBZhbBZgjBZfpAAB0AAHgAAHeAAE6AAEyBZlTAAACAAHoBZoTAAACBZqZAAAoAAHqAAEgAAA6BZzXBZyRBZxTAAACAAD4AAEgAAA6BaMFBZ7lBZ4hAACGBZ6ZAACeAAGABaBRBZ-TAAACBaAZAAB2AACCBaLVBaKbBaJjBaIZBaHXAAAoAAEkAACCAABcAAEIAADOBaeBBaPDAACSBadhBacTBabZBaanBaVRAAACBaXlAACGBaZXAAAoAAEkAACmAACyAAD4AACcBasDBarlBaqRBapXBaofBalhAAAEBanTAAACAACEAABkAAA6AAEgAABqBawlBavhAACGAACcAABqBnvNBh0BBd1PBcedBbRDBa4FAAAcBa6fAAE8Ba8XAAFkBa-lAAE-BbARAAIWBbQVBbPbBbEhAAD8BbOjBbNpBbITAAEGBbKZAAEUBbMnAAESAAB8AABEAAAYAABCAAAMBbrFBbUXAAA6BbWfAABkBbYlAABqBbaRAAEgBbqVBbpbBbehAAD8BbojBbnpBbiTAAEGBbkZAAEUBbmnAAESAAB8AABEAAAYAABCAAAMBbtZAAEUBb9fBbwTAAEGBb6XBbzRAABeBb5bBb2nAAESBb4VAAGGAAAQAAB6Bb8VAAGGAAASBcRbBcQjBcBTAAEGBcDXAAEiBcPVBcGhAAD8BcInAAESBcOpBcLRAAGIBcNlAAEcAAB8AABEAAAMAABABcdVBcUhAAD8BccjBcXTAAEGBcbXBcanAAESAACAAABCAABAAAAMBdCFBchDAAAcBcjXAAA6BcpfBcmTAABgBcoVAADuAADMBcvlBcuVBctbAAFcAABCAAAMBcxRAAEgBdBVBdAbBc_jBc-pBc3TAAEGBc5ZAAEUBc7hAAHUBc9nAAIGAAB8AABEAAAYAABCAAAMBdeDBdFXAAFkBdJfBdIVAAIgAADMBdLRAAIWBddVBdcbBdPlAAIiBdbjBdapBdTTAAEGBdVZAAEUBdXhAAHUBdZnAAIGAAB8AABEAAAYAABCAAAMBdqXBdnfBdiZAAA0BdmlBdlhAAGcAACcAAF6BdpnAAGeAACmBd0VBdzbBduTAAEGBdyjBdxhAAHUAACcAAD6AABCAADMBfNdBeYFBd5DAAAcBd7fAABkBeBXBd-lAABqBeApAABsAABuBeDlAABqBeXpBeIRBeHVAAGYAAAMBeWVBeVbBeUjBeNTAAHIBePZAAHGBeRhAAD8BeTnAAESAAB8AAAYAABCAAAMAABEBe2DBebfAAE8BedlAAE-BejXBeijBehpAAIqAABuAABABe1jBe0pBenRAAHMBezVBeybBerTAAHIBetZAAHGBevhAAD8BexnAAESAAB8AABCAAAMAABEAABABfIRBfBXBe8fBe7TAAIYAAD4BfAjBe_TAAHIAAD4AABABfHVBfGpBfFZAAHGAACyAABEAADMBfMTBfLjAAHIAAAYAAA2BhDfBfeDBfXlBfShAAAIBfWRBfVTAAAAAACEAABwBfdXBfaTAAF0BfcZAAAOAACCAAEkBf2FBftXBfqRBfjTAABgBfnlBfmhAABiAACEBfpZAAAyAACCBfshAABiAABwBf1lBfwhAABiBf0RBfzTAABgAACEAABwAAEkBgkRBgRlBgQhBgBXBgATBf_ZBf-nAAB8AACmAACyAAD4BgPjBgOnBgNZBgMTBgLVBgKbBgJpAAByAABEAABCAADMAAD4AACyAACmAAEoAACcBgjZBgiXBghTBggbBgfVBgehBgdjBgcnBgbpAAByAABuAACmAACKAACcAAC8AACUAAD4AAEkAACCBhChBhBjBg0lBgzTBgybBgxpBgwVBgvnBguZAAByAACyAACmAAAQAAB-AAB6AAA2BhAbBg_ZBg-VBg9nBg8pBg7TAAByAAA2AABuAACmAAAQAACCAAB6AAAYAABwBhzRBhUDBhPlBhKXBhJTAAAAAAF8BhOVBhNTAAAAAAF8AAAMBhTXBhSTAAAAAAF8AAEkBhiFBhZXBhYTAAHKAAF8BhhlBhgVBhfbBheTAAHKAAF8AABCAAAMAAEkBhyVBhxTBhwbBhvZBhujBhtpBhsnBhrhAAByAACcAACmAADAAABAAACyAADCAACQAAAMAABeBjwPBindBiYDBh5ZAAEUBh7TAAEGBiPVBh-hAAD8BiAnAAESBiCfAAGGBiObBiNjBiGXAAEiBiMpBiJRAAGIBiLlAAEcAAB8AABEAABAAACABiXXBiSnAAESBiWRBiVfAABeAAAMAAAQAAASBiaZAAEUBicTAAEGBimXBilbBignAAESBikfBijlAAEcAAFQAAFSAAFYAAAOBjNDBiqFAAAcBjAXBi_fBi-lBivhAAGcBi9RBiyZAAA0Bi0nAAGeBi8VBi7bBi6jBi5pAAB0AADyAAC2AAFsAAGkAAEOAABqAABkBjMVBjLpBjKbBjJjBjGhAAHUBjIZAAEUAAHYAAC2AABCAABEAADMBjPZAAEUBjnFBjmXBjjfBjilBjhRBjWTAAEGBjgVBjZhAAGcBjfbBjejBjdpAAB0AAHAAAGCAAFYAAFaAAGSAAF2BjlnAAGeAAFSAAAOBjvXBjulBjtfBjshAAGcAACcAABkAABqAAAOBlMdBkbDBj0FAAAcBkaVBkZbBkQjBkFpBj6TAAHIBj8ZAAHGBkERBkDXBkCfBkBlAAB0AAHqAAHoAAA6AAEgBkHTAAHIBkPXBkOZBkNfBkMlAAIkAABuAADAAAImAAA6BkYfBkXlBkWRBkVTAAIYAAIoAAAYAACKAABAAACwAACqBlDFBksZBkjTBkgnAAESBkifAAIYAAFSBkrfBkmlAAIkBkqjBkppAAHGAABuAACKAAF0BkyTBkvfAAIYBkxnAAESAAFSBlCXBlBfBlARBk_lBk-VBk9bBk8jBk7pAAB0AAHAAAGEAAFYAAFaAAF2AAAAAAF0AAAOBlLTBlKZBlHnAAESBlJlAAIkAAFQAACyAAD4BlgDBlPFAAAcBlfVBlebBldjBlcpBlbRBlalBlZfBlYXAAB0AAA6AABkAABqAAEgAADyAAC2AACwAACqBneFBnNZBm6TBmfnBmOhBmFRBl8lBlzfBlqXAAB8BlybBlxVBlwjBlvpAAByAABEAAEoAADMAABCBl7VBl6bBl5jBl4pAAByAADAAABAAADCAAAMBmEbBmDVBmCjBmBpAAByAABuAACKAAC8AACUBmNjBmMVBmLbBmKpAAByAAB-AAB6AAAQAAAYBmeRBmdlBmcfBmbXBmaVBmZbBmYjBmXpAAB0AAHQAAGCAAHSAAEmAAE0AAAIAAFyAABwBm5fBm4lBm3RBm2XBmthBmsVBmrbBmqjBmppAAB0AAFqAAFoAAEYAAIUBm1VBm0bBmzjBmypAAB0AAFqAAFoAAEYAAEmAAD-AAIAAAFQAAFSBnMfBnLjBnKlBnJRBnIXBnHhBnGVBnFbBnEpAAB0AAISAAGsAAGqAACEAAHcAAAAAAF4AAGEAAF0BndlBncfBnbXBnaRBnZpBnYjBnXVBnWbAAB0AAFYAAFaAAFmAAEaAAGSAAAOAAFOAACCBnuTBntZBnshBnrnBnqVBnpbBnojBnnpAAByAADyAAC2AACwAACqAACmAACcAACyAAD4BudPBqudBpbFBoqDBoNBBn2lAABqBn4fAABkBn6RAAEgBn8XAAA6BoMVBoLjBoAhAACcBoKbBoJpBoETAAD4BoGZAACyBoInAACmAAB8AABEAABCAAAYAAAMBoVRBoQhAABwBoSfAABeBoUjAAGIAABABopVBoojBoZTAAD4BobZAACyBonbBoenAACmBoghAACcBoiXAAEiBokfAAGGBomlAAEcAAB8AAB6AAAYAAAQBpEBBotfAABkBovlAABqBoxRAAEgBozXAAA6BpDVBpCbBpBjBpApBo5hAAEmBo7TAAG2Bo9ZAAEaBo_nAAEYAAB8AABEAAAYAABCAAAMBpOZBpLfBpITAAF8BpKRAABeAAAABpNhAAGAAAAIBpUTBpRfAAF8BpTjAAG2AABABpaXBpZRBpYfAABeAAF0AAAAAAAOBqhDBqgBBp3fBpgRAABeBpqlBpjXAAEkBplZAACCBpnTAAF0BppVAAGGAAAQBp0XBptTAAF0BpvZAAAOBpzbBpyjAAEiAAAYAAB6Bp2VAAGGAAAQBqBlBp6XAAEkBp8ZAACCBqAVBp_bAAEcAABCAAAMBqJRBqGXBqFjAAGIAABABqIjAAGIAABABqPXBqOjBqNbAAEiAAB6AAAYBqfVBqebBqdjBqcpBqVhAAEmBqXTAAG2BqZZAAEaBqbnAAEYAAB8AABEAAAYAABCAAAMAABGBqtBBqohBqlRAABwBqnZAAGAAAGUBqsfBqrRAABeAAF-AAGmAABGBsuFBrjDBrilBq7BBq0RAAEgBq2XAAA6Bq6VBq5fAADuAAFUAAAQBrVRBrOXBrNfBrAnAAGiBrCTAAA2BrEhAAGgBrMVBrLbBrKjBrJpAAB0AAE4AABcAAFuAADUAAFUBrUVBrTpBrSnAAH4AAH2AABEAADMBrhVBrgjBrZnAADaBrfbBrepBrdhAADgAAFeAAE4AAB6AAAYAAAQAAEQBrtBBrslBrrfBroXAAA6BrqVAADuAADMAAFUAAEQBstpBssjBsbVBsKbBsJnBsIhBr_TBr2ZAAByBr-lBr9RBr8XBr7fAAB0AAFUAAAOAAGSAAEQBsHfBsGRBsFXBsElAAB0AAEQAAHcAAAAAAFUAAGMAAGaBsalBsZnBsYRBsXTBsWXBsVfBsUZBsThAAB8AAGMAAFYAAFUAABCAAGsAAB6AAFuAACUBsrfBsqXBsplBsoRBsnhBsmTBslZBsknAAB8AAGaAAFaAAGqAADUAAAQAAEQAADMAAAMAABcAAE4BucBBtNDBtMlBtLfBtIXBtFRBs2nAAD-Bs4TAAAABs6ZAAAOBs8hAAAIBtEVBtDbBtCjBtBpAAB0AAE4AABcAAFuAADUBtHhAAAIAAFeBtKnAAFQAAH2AAFUAAEQBublBuafBt7RBtqXBtphBtonBtfTBtWZAAB8BteVBtdbBtcjBtbpAAB0AAE4AABcAAFWAAGQBtnjBtmVBtlbBtkpAAB0AAE4AAGyAAG0AABcAACmAACcBt6pBt5VBt4nBt3TBt2ZBt1hBt0bBtzjAAByAABcAABCAACcAAHyAAH0AACmAADMAABEBuZhBuYjBuLXBuKbBuJVBuInBuHTBuGZBuFpAAByAAE4AAGUAAA4AACmAAAQAAB6BuXbBuWpBuVVBuUTBuTZBuSnAAByAACmAAGUAAA4AAAQAABEAABCAAAYAACcAAFUAAEQAABGBx9dBwaFBu3BBu2XButDBukfAABkBumlAABqBusRBurVBuqZAAAOAAHiAAAMAAA8Bu1RBuwfAABkBu0VBuzpAABsAADAAAAMAAA8AAEMBvZDBvYVBvXbBvOjBvJpBu-TAAD6BvAZAADeBvIRBvHXBvGfBvFlAAB0AAHiAAHaAAEMAAA8BvNXBvMZAADeAAHgAABEBvWRBvVfBvUlBvTTAACQAAHeAACKAABAAAAYAAE6AAEyBwZVBwYbBwHjBv2pBv1TBv0ZBvrnBvihAAByBvqRBvpXBvofBvnlAAB0AAFyAAAIAAEMAAA8BvzXBvyfBvxlBvwRAAB0AAA8AAFQAAFSAAD-AAHCAAHEBwGZBwFXBwEfBwDlBwCRBwBTBwAhBv_nAAB8AAFqAAHQAAHEAAA8AABuAADAAABEAAHABwXTBwWZBwVRBwUnBwThBwSXBwRfBwQlAAB8AACKAABAAAEMAAGCAAFoAAAYAAHCAAGEAAE6AAEyBx8BBw_DBw-XBw9RBw2fBwxlBwiTAAAABwkZAAAOBwmnAAD-BwohAAAIBwwVBwvbBwujBwtpAAB0AAHgAAHeAAE6AAEyBwzTAAAABw1ZAAAOAAHiBw6lBw5TAAAAAAHaBw8TAAAAAAHaAAA8AAEMBx7RBx6XBx5VBxqlBxbfBxabBxRjBxIpAAB0BxQZBxPTBxOhBxNnAAB8AAHwAAG-AAD4AACyBxZTBxYZBxXhBxWnAAB8AAIcAAAaAACyAAD4AAE6BxpTBxonBxnZBxmhBxlbBxkjBxjpAAByAADAAABAAAE6AAGmAACyAAHuAAD4Bx4bBx3jBx2pBx1ZBx0TBxzhBxynAAByAAHsAAG8AAD4AACyAABuAACKAACUAAEyAAEMAAA8AABGBylBBykRByjlByMDByLfByKXByFTAAAAByHZAAAOByJhAAAIAACEAAEMAAFUByifByhXByYFByXVByWbByVjByUpAAB0AAE4AABcAAE6AAEyByghByfTByeZBydnAAB8AACmAACyAAD4AACcAAEMAAFUAAEQAAA8BzJFBy4DBy3RBy2lBy1fBy0XByzVByybByxjBywpAAB0AAE4AABcAAE6AAEyAAEMAAFUAAEQAAA8BzIlBzHfBzGRBzFXBzETBzDZBzChBzBnAAB8AAGaAAGMAAHCAAHEAAEMAAA8AAFUAAEQAABGCK2HB_LNB5UDB1nPB0kdBzpBBzSFAABGBzUZAAHCBzWTAAHEBzYnAAGaBzahAAGMBzojBznVBzmbBzfRAAA8BzhlAAEQBzjfAAFUBzlXAAEMAAB8AAAsAAAeAAAiB0BFBzshAACcBzuTAAD4BzwZAACyBzynAACmB0AjBz_VBz-bBz3RAAA8Bz5lAAEQBz7fAAFUBz9XAAEMAAB8AAAsAAAeAAAiB0LhB0ERAAA8B0GZAAGAB0IXAAEMB0KVAAEmAAAkB0jjB0ORAAA8B0QlAAEQB0iVB0TfAAFUB0hpB0WXAAEMB0ebB0ZTAAG2B0bZAAEaB0dnAAEYAAB8B0gTAAG2AACaAACIAACiAAAiB1CFB0nBAABGB0pTAAD4B0rZAACyB1BVB0uhAADgB0ynB0xjAADaAAAiB1AjB0_bB0-pB03RAAA8B05XAAEMB07fAAG6B09lAAG4AAB8AAAuAAAsAAAiAAAeB1eBB1FZAAHCB1HTAAHEB1dVB1MnB1LbAAIeAAAsB1cbB1bjB1QhAAHOB1apB1TRAAA8B1VXAAEMB1XfAAG6B1ZlAAG4AAB8AAAuAAAwAAAsAAAeB1iVB1hfAAG6AABkB1mZB1llAAHiAABqAACgB2rdB2GBB1rFAABGB1tnAAGaB1vhAAGMB2FjB10ZB1zpAAGKAABSB12TAAGoB2EVB2DpB2CbB17RAAGOB19XAAICB1_fAAFUB2BlAAEQAAB8AAAsAAAuAAAeAAAiB2kFB2JhAACcB2LnAACmB2jjB2SZB2PTAAD6B2RVAADeAAAeB2UTAAD6B2iVB2hpB2gbB2ZRAAGOB2bXAAICB2dfAAFUB2flAAEQAAB8AAAsAAAuAAAeAAAiB2qXB2nnAAH2B2ppAAICAABSAAA6B4zhB3UBB3HZB3ATB2xFAABGB25nB20fAAAIB22lAAFQB24XAAAOAAEkB27fAAAIB29XAAAOB2_RAAAAAABeB3EnB3DfAAAIAAF8B3GfAAAIAAF8B3PTB3KfAAAIB3MXAAHcB3OlAAFyAACCB3TjB3SfAAAIAAF8AAAwB38FB3lZB3iTB3ZRAAA4B3dnB3cfAAGmAABeB3fXAAHyB3hfAAGmAABeB3kfAAGmAAF8B33TB3qnB3plAAG8AACCB32bB3tRAAA4B31jB30VB3zpB3ylAAG8AACCAAAuAACgAACMAAAsB37jB36fAAGmAAF8AAAwB4iZB4hfB4glB4TTB4GnB4FXB4ERAAB8AAEgAAA6B4SbB4RRB4QXB4PVB4OjB4NpAAB0AABSAACOAACsAAA6AAEgAABOB4fjB4epB4dbB4cVB4bRB4aXAAB0AAA6AAEgAAAeAACaAAIEAAAwAABqAABkB4ylB4xjB4wpB4vfB4ubB4tVB4sRB4rXAAB0AAA6AAEgAACgAAAsAABkAAAuAACMAABqB5TZB46BB45TB44RAAAAAABwAACEB5AFB4_TB4-RAAA4AABwAACEB5SVB5RRB5QTB5PbB5OXB5NjB5MpB5LfB5KlAAB0AABqAABkAACIAAAiAAA6AACYAACEAABwAACiAAGAB7iBB6lPB58dB5ZFAABGB5jhB5cRAAA8B5eZAAGAB5gXAAEMB5iVAAEmAAAkB57jB5mRAAA8B5olAAEQB56VB5rfAAFUB55pB5uXAAEMB52bB5xTAAG2B5zZAAEaB51nAAEYAAB8B54TAAG2AACaAACIAACiAAAiB5-FAABGB6kjB6bVB6QbB6PpB6EfAAG6B6GlAAG4B6OTB6NZB6MhB6LnAAByAACmAACcAAF6AACQAAEEB6aZB6ZnB6YTB6VfAAG6B6XlAAHiAAHkAACaAABOAAAsB6jZB6iTB6hhB6gfAAHaAAHmAACcAAAeAACgAAC0B7PdB6oFAABGB7OVB7BjB6sRAAGOB7ATB65nB64ZB6xXAAH2B63hB62bB61pAAByAAGwAACuAAGgAACyB6_pB6-bB69XAAICAAGiAABOAABSAAA2B7NnB7MTB7FXAAH2B7LZB7KhB7JRAAFeAAGuAAAiAACyAAAwAACOAACoB7RFAABGB7hjB7ghB7fZB7eTB7dnB7cVB7bbB7apAAByAAEEAACuAACoAACmAAD4AACyAACcAAC0B8OPB7vdB7mfAAFUB7oXAAEMB7uZB7rlAACCB7thAAGAAAAIAAAOB73fB7yXAAEMB72ZB71TAAHaAAHcAAAOB8NFB76XAAEMB8MZB8LnB8KTB8JVB8IpB8BlAAHiB8HhB8GjB8FbAAByAAEuAAFCAAAIAAEsAAEwAAF0AAD-AAAOAABkB84dB8rFB8WXB8TfAAFUB8VnAAH2AAFSB8YfAAFUB8qnB8pZB8oTB8nhB8mVB8lpB8kjB8hRAAFeB8jbAAByAAEuAAFIAAEsAAEwAAAIAAF0AAAOAAD-B83XB82RB8vfAAFUB81VB8ylAAEQB80jAAGOAAFCAACoAAEgAAA6B-6FB-nZB-UTB-DnB9yhB9pfB9eXB9LRB9ClAAB8B9KVB9JbB9IjB9HpAAByAAFAAAFCAAEcAAFMB9VlB9UVB9TbB9SjB9RpAAByAAH6AAGIAAH8AAH-B9dVB9cbB9bjB9apAAByAAFAAAFCAAEcAAFMB9olB9nbB9mVB9ljB9kpAAByAAEsAAEqAAEwAAEuAAEkB9xVB9wbB9vjB9upAAByAAFGAAFIAAFEAAFKB-CVB-BXB-ARB9_fB9-lB99bB98jB97pAAB0AACIAAAiAACYAAFyAAAIAABwAAE0AACiB-TfB-SXB-RRB-QlB-PbB-OVB-NjB-MpAAB0AABSAACOAACsAABOAAFQAAIAAAD-AAFSB-mfB-lhB-kXB-jRB-ilB-hjB-gbB-fVB-epAAB0AAIEAAAeAACaAAAwAAF4AAAAAAHcAACEAAF0B-5fB-4lB-3XB-2RB-1hB-0pB-zbB-yjB-xVAAB0AACgAACMAAAsAAAuAAGAAAGSAAAOAACCAAFOB_KVB_JTB_IZB_HnB_GhB_FbB_EpB_DjAAByAAC0AAEEAACuAACcAACmAACyAAD4AACoCGPPCCYdCA3FCACDB_pBB_STAAD4B_UZAACyB_WhAACcB_YnAACmB_oVB_njB_mbB_dlAABqB_lpB_gXAAA6B_iRAAEgB_kfAABkAAB8AAAuAAAsAAAiAAAeB_rTAAD4B_tZAACyCABVB_whAACcB_ynAACmCAAjB__bB_-pB_3RAAGIB_5XAAEiB_7fAAGGB_9lAAEcAAB8AAAuAAAsAAAiAAAeCAkBCALhCAGZAAGACAIRAABwCAKVAAEmAACgCAjjCAiVCAPfAABkCARlAABqCAhpCAUXAAA6CAWRAAEgCAebCAZTAAG2CAbZAAEaCAdnAAEYAAB8CAgTAAG2AACaAACIAACiAAAiCAsZCAnhAAGACArfCAqlAACCAAFyAAAICA2XCAxfCAwRAABeAAGSCA1hCA0TAACEAAF0AAAIAAAOCCJBCCIDCBbZCA8hAAGACBETCA_fAAFOCBBlAACCCBDjAAG2AAAiCBSnCBHlAACCCBJRAAGSCBRVCBMfAAFOCBOXAAAOCBQbAAEYAACaAAAeCBajCBZbCBWlAACCCBYpAAEaAABSAABOAAAiCBpTCBehAACECBmnCBhfAAFSCBjXAAD-CBljAAG2AAAiCBojAAG2AAAiCBznCBuhCBtVAAEmAAAeCByVCBxbAAEYAAAsAAAeCB3hCB2VAAEmAAAeCCHjCCGVCCFbCCEpCB9RAAGICB_XAAEiCCBfAAGGCCDlAAEcAAB8AAAuAAAsAAAeAAAiAAAcCCXDCCQTCCNhAACECCPfAAF8AABiCCWXCCVbCCUjAAEiAAAwAACaAAIaAAAcCEKFCClDCCcTAAD4CCknCCfZAACyCCjVCCijAADaAAAwAAAeAAESCDJBCC8VCC7jCC6pCC3bCCslAADkCCufAADuCC2TCC1ZCC0hCCznAAByAAESAAD8AAIkAAIYCC5lAADkAAEIAAE4AABcCDIZCDHhCDGTCDFnCDClAAHqCDERAAEgAADSAAESAAAeAACiAACgCEJpCEIjCD3VCDmbCDlfCDklCDbXCDSRAAB0CDaTCDZZCDYhCDXnAAByAAESAAD8AAGSAAAACDjnCDiTCDhZCDghAAByAAD8AAAOAAHcAAD-AAE-AAE8CD2nCD1lCD0TCDzZCDyfCDxRCDwXCDvhAAB8AAD8AAEuAAH8AAE8AAAsAACaAAEIAABOCEHfCEGlCEFXCEEhCEDRCECnCEBTCEAZAAB8AACgAAAeAAESAAH-AACiAAEwAAE-AADQAABcAAE4CE8BCE7DCE6nCEpZCEiTCEhhCESlAAFQCEUfAAAICEWXAAAOCEYRAAAACEgVCEfpCEebCEdjAAByAABcAAEIAAEKAADQAAD8CEohCEllAAFQCEnfAAAIAAIYAAD8CE5pCEyTCExhCEufAAAICEwlAAFQAAIkAAD8CE4VCE3jCE2lAAFQAAIkAAAwAAAeAAAuAAESAAAcCGODCGNpCGMjCFrVCFabCFZfCFYlCFPXCFGRAAB0CFOhCFNTCFMZCFLnAAByAAESAAIOAAHKAAD8CFXZCFWnCFVTCFUhAAByAAD8AAIaAABUAAAyAABqAABkCFqlCFpnCFoTCFnZCFmhCFlRCFkXCFjfAAB8AABkAABQAAIQAAD8AAAsAACaAABOAABqCGLhCF8bCF7fCF6RCF5XCF4lCF3TCF2ZCF1nAAB8AAESAACgAAAeAABqAABaAAEWAABkCGKnCGJTCGIlCGHZCGGRCGFXCGEfAAB8AABkAABQAAEWAAAsAABqAAAeAABOAACiAABcAAE4AAAcCJjdCIGFCG_BCG-ZCGbDCGaTCGXXAAAOCGZnAACmAAGeAAEGCG9VCGkXCGfjAADsCGjTCGihAAHYAAAiAAAwCG8bCGzjCGypCGpRAAGYCGrfAABkCGxTCGwhCGvnAAByAAGeAAGcAAEGAAECCG7TCG6nCG5hCG4RAAEOAADcAAAiAACOAAAwAAEAAAEyAAEUCHJDCHIZCHHTCHEnAACmCHGjAAD6AACOAAEGAAEUCIFXCIEVCIDbCH0jCHlpCHkRCHbfCHSlAAB0CHaZCHZTCHYhCHXnAAByAAFQAAFyAAEGAAEUCHjTCHiZCHhhCHgnAAByAAFSAAAIAAEUAAEGAAIWCHzZCHyfCHxlCHwRCHvTCHuhCHtnAAB8AABSAACIAAEGAAIWAAFAAAFGAAAuCICTCIBZCIAfCH_lCH-RCH9hCH8nAAB8AACOAAAiAADcAAFCAAFIAAEUAAAwAAE6AAEyAAFkCImBCIlDCIkZCIjTCIMXAAAOCIinCIdhCIQRAAAACISfAAAICIUlAAFQCIcVCIbbCIajCIZpAAByAAECAADcAAEAAADOCIhVCIgfAAFSAAGcAACiAAGeAAEGAAEUAAAcCJiDCJhXCJgVCJfbCJQjCJBpCJATCI_ZCI4hCIxnAAByCI3RCI2fCI1lAAB0AAIKAAIMAAEgCI-fCI9lCI8RAAB0AAEgAAIIAABiAAEUAAEGCJPZCJOfCJNlCJMRCJLTCJKhCJJnAAB8AABSAACIAAEGAAEgAAFiAAFgAAAuCJeTCJdZCJcfCJblCJaRCJZhCJYnAAB8AACOAAAiAADcAABYAABMAAEUAAAwAAE6AAEyAAA6AAAcCKRDCKQZCJxBCJwTCJvnCJuhCJrlAAFQCJtXAAAOAAEkAAD8AAESAAEGCKBFCKATCJ_VCJ-bCJ9jCJ8pCJ7hCJ6nAAByAAESAAD8AAE4AABcAAE6AAEyAAEGCKPVCKObCKNTCKMpCKLjCKKhCKJnAAByAAESAAD8AABcAAE4AAEGAAE6AAEyAAEUCK1FCKkBCKjZCKiTCKhVCKgbCKfjCKepCKdhCKcnAAByAAESAAD8AAE4AABcAAE6AAEyAAEGAAEUCK0XCKzVCKybCKxjCKwpCKvfCKulCKtRAAB0AAIWAAE-AAE8AAE4AABcAAE6AAEyAAFkAAAcCXcNCSTBCP2XCMLDCLcPCLDdCK-FAAA6CLAlAAEkCLChAAE0AACGCLFTAAHcCLHnAAD-CLJZAAAOCLbfCLalCLZRCLOhAAAICLYVCLRFAAA6CLXbCLWjCLVpAAB0AAAuAAAiAAAsAAAeAAACAACWAAAGCL8dCL5fCL0lCLhFAABkCLjTAAF0CLlZAAAOCLnnAAD-CLzRCLqhAAAICLyVCLxbCLwjCLvpAAB0AAAuAAAiAAAsAAAeAAACCL2TAAF0CL4hAAAIAACGCL7nAAD-AADGCMIfCMFlCMAhAAAICMERCMDTAAAAAACEAAAECMHTAAF0AAFwCMKTAAHcAAAGCN3FCMOPAAA6CMWdCMRfAABkCMVhCMUpAABsAADAAAAKCNkfCNTRCNClCM5hCMwTCMnZCMenAAB8CMmbCMlVCMkjCMjpAAB0AABSAACOAACsAABOCMvpCMubCMtVCMsjAAB0AACMAACgAAAsAAAuCM4jCM3bCM2pCM1VAAB0AAAeAAIEAACaAAAwCNBVCNAbCM_jCM-pAAB0AACIAAAiAACYAACiCNSZCNRTCNQbCNPhCNOnCNNVCNMjCNLpAAByAABuAACKAAC8AACWAACGAACUAAFwAACCCNjhCNiZCNhTCNgnCNfjCNebCNdVCNcpAAByAAB-AAAQAAB6AAAYAAB4AAACAAB2AAAECN2TCN1ZCN0hCNznCNyRCNxVCNwbCNvjCNupAAByAADAAABAAADCAAAMAABeAADGAAAKAADEAAAGCO5dCOCPCN7lAAEkCOBhCN-TAACECOARAABwAAACAACGCO4RCO3VCO2bCOpfCOclCOTjCOKpAAB0COSZCORTCOQhCOPnAAB8AABSAACIAAD4AAAuCObTCOaZCOZhCOYnAAB8AACOAAAiAACyAAAwCOoZCOnjCOmpCOlTCOkhCOjnAAByAACWAACGAAD4AABuAACKAACeCO1jCO0pCOzTCOyZCOxhCOwnAAByAADGAAAKAACyAAAGAADAAABAAACuAACoAAHWCPnPCPmfCPllCPkjCPVRCPUpCPLVCPCbAAB0CPKnCPJTCPIZCPHhAAB8AACcAAAsAACaAABOCPThCPSTCPRZCPQnAAB8AACmAACgAAAeAACcAAEECPjVCPibCPhhCPgpCPfTCPeZCPdnAAByAACmAAB2AAACAAEEAAAEAAB6AAAQAAC0AAC-AADICP1RCP0fCPzlCPyhCPxTCPwZCPvnAAB8AACmAACyAAD4AACcAAC-AADIAAHWCSSZCRBPCQWfCP9dCP8TAAF8AAD0CQBDCQATAAF0AAD0CQHFCQElAAHqCQGTAAHoAAD0CQVjCQUpCQTbCQSVCQRnCQQhCQPTAAByAAD0AACcAAA-AADMAABCAABEAAC0CRAnCQbdCQahAAGAAAAKCQvDCQelAAFQCQuTCQhRAAAACQthCQsVCQrjCQmFAACyCQqbCQppAAByAABEAABCAAAYAAAMAAAEAAAGCQ_FCQ-TCQzlAAHqCQ9hCQ8pCQ7VCQ6bCQ5jAAByAABAAABCAAAMAABEAAAKAAAGAADIAAA-CRzdCReDCRJfCRGlAAF2CRITAAF0AAD0CRdnCRMlAAFQCRcTCRbhCRQRAAAACRajCRZVCRUFAACcCRYbCRXpAAByAABEAABCAAAMAAAYAAAKAAAGAAA-CRyFCRhfAABkCRxnCRwTCRvhCRuVCRtpCRoRAAEOCRsbCRrjAAByAAAYAABCAABEAAAMAAAKAAAGAAA-AADKCSBDCR4fCR3hAAAIAAE2CSATCR_nCR-hCR9lAAFQAAEkAAAKAAA-AAAGCSRFCSQTCSPnCSOhCSNbCSMVCSLjCSKpAAByAABEAAEoAADMAABCAAE2AAA-AAD0AADKAAAoCXbDCVEFCSxPCSYTAAD4CSaZAACyCSwXCSvRCSehAAGgCSgnAAGiCSufCStlCSsbCSldAABeCSrVCSqjCSppAAB0AAAuAAAiAAAeAAAsAACGAAAGAAACAAAoCTPdCS0nAACmCTOfCS9ZCS8jCS5TAACQCS7VAADeAAAeAACOCTNXCTMlCTLRCTCTAACQCTKbCTJVCTIjCTHpAAB0AAAuAAAwAAAeAAAsAAB2AACWAAAoAADGCUxZCUeTCUNhCT8nCTzRCTqlCThfCTYXAAB8CTgbCTfVCTejCTdpAAByAABEAAEoAADMAABCCTpVCTobCTnjCTmpAAByAADAAABAAADCAAAMCTybCTxVCTwjCTvpAAByAABuAACKAAC8AACUCT7jCT6VCT5bCT4pAAByAAB-AAB6AAAQAAAYCUMbCULfCUKRCUJXCUIlCUHVCUGjCUFpAAB0AABSAACOAACsAACWAAA-AAB4AADGAABOCUdRCUcVCUbbCUaXCUZfCUYlCUXjCUWpAAB0AACIAAAiAACGAAAKAAE2AACYAACiAAAECUwfCUvhCUujCUtbCUsVCUrpCUqXCUpRCUolAAB0AAFwAAACAAD0AAIEAAAeAACaAAAwAACEAAAGCVDhCVCfCVBlCVARCU_XCU-pCU9bCU8jCU7VAAB0AACgAACMAAAsAAAuAAAoAAB2AACCAADEAAGACWQPCVXdCVOZCVJhAAGACVNfCVMlAACCAACGAAAKCVWXCVVRCVSfAABeCVUhAABwAAAKAAB2AAAoCWPhCWOnCWNjCWMpCV_VCVybCVpTCVgZAAByCVolCVnRCVmXCVlfAAB0AABkAAAoAAB2AABqCVxfCVwRCVvXCVulAAB0AABqAAD0AAACAAAGCV-TCV9ZCV8lCV7RCV6XCV5fAAB8AABkAABCAAB6AABqAAAsAACaCWLZCWKTCWJfCWIRCWHXCWGlAAB8AABqAADMAAAQAAAMAAAeAACgAADyAAC2AACkAAC6CXKdCXJVCXIbCXHZCXGTCW5jCWspCWjhCWanAAByCWiXCWhRCWgfCWflAAB0AACWAADGAAEgAAA6CWrRCWqXCWpfCWolAAB0AACGAAAKAAA6AAAECW4XCW3hCW2nCW1RCW0fCWzlAAB8AABuAADAAAEgAABSAACIAAA6CXFnCXEhCXDRCXCXCXBfCXAlAAB8AACKAABAAAA6AAAYAAAiAACOAADwAAC4AACwAACqCXaVCXZjCXYbCXXpCXWhCXVTCXUZCXTnAAByAACkAAC4AADwAAC6AADyAACwAAC2AACqAACSCY4PCYTdCYABCXrFCXifAABkCXkXAAA6CXqZCXnlAABqCXphAAGAAAAKAAAoCX_DCXyZCXvfAAFOCXxhAAGAAAAKCX-XCX1TAAHcCX3hAAE0CX9RCX6nAAD-CX8fAABeAAAGAAACAAAoAAAcCYSDCYRFCYETAAD4CYGZAACyCYQXCYPRCYKhAABwCYMnAACmCYOfAABeAAAGAAACAAAoAABGAACSCYtFCYiDCYhlCYgnCYZRAAH4CYfhCYcBAAFQCYeTAAD4AAACAAAEAAESAAEQCYsBCYrlCYqfCYnXAAA6CYpVAADuAADMAAFUAAEQAACSCY3BCY2DCY1lCY0fCYznAAFQAAESAAFUAAEQAAAcAABGCZidCZZFCZYXCZLBCZKZCY_DAAAOCZJRCZCfAABkCZIVCZHTCZGhAAEOAAAKAAAGAAAMAAA8AAEUCZXDCZWTCZVZCZQhAACcCZUVCZTjAADeAAAiAACiAAEUAAEGAACSAAEMCZhBCZgDCZfXCZeTAAHcAAEGAAEMAAAcAABGCZ6BCZ5XCZ4RCZ3lCZ2fCZrDCZqTAAAAAAEGCZ1FCZ0hCZzTCZyZCZxnAAB8AAESAAEUAAEGAAD8AAAcAAFUAAEQAAA8AAEMCaODCaNFCaMXCaLRCaKlCaJfCaIhCaHTCaGZCaFnAAB8AAESAAEUAAEGAAD8AAFUAAEQAAA8AAEMAABGAACS"⟩

def fixedEdgeWeights : List (List Nat) := [[17, 34, 36, 258, 260, 272, 514, 516, 528], [18, 34, 258, 514], [66], [65], [129], [257, 258, 260, 272, 288]]


end FiniteTopology.R865TenTargetReplay.SplitMixed028_056
