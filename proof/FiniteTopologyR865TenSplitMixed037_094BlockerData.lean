module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_094
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 3, 3, 31, 63, 63, 63]

def facets : List Nat := [68, 72, 81, 82, 132, 136, 145, 146, 161, 162, 260, 264, 273, 274, 289, 290, 516, 520, 529, 530, 545, 546]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨85, ⟨[(6,0), (6,2), (7,0), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨102, ⟨[(6,0), (6,3), (7,0), (7,3)], [65, 66, 80]⟩⟩,
  .edge ⟨106, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [65, 66, 80]⟩⟩,
  .edge ⟨4377, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨4394, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [65, 66, 80]⟩⟩,
  .edge ⟨5392, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨149, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨5200, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨5264, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨17680, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨279696, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨5129, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨17481, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨277, ⟨[(6,0), (6,2), (7,0), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨17507, ⟨[(6,2), (6,3), (7,0), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨18528, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9221, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨89, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [65, 66, 80]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨9225, ⟨[(6,1), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨33805, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨33801, ⟨[(6,1), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨3173, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3177, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨166, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3237, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3241, ⟨[(6,1), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨541, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨17413, ⟨[(6,0), (6,2), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨3629, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨554, ⟨[(6,1), (6,3), (7,1), (7,3)], [65, 66, 80]⟩⟩,
  .edge ⟨537, ⟨[(6,1), (6,2), (7,1), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨3625, ⟨[(6,1), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3120, ⟨[(7,2), (7,3), (8,2), (8,3)], [132]⟩⟩,
  .edge ⟨3365, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨327685, ⟨[(6,0), (6,2), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨327689, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [65, 66, 80]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨3211273, ⟨[(5,0), (5,1), (6,1), (6,2), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨396293, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨327760, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨396297, ⟨[(4,0), (4,1), (6,1), (6,2), (8,2), (8,3), (9,0), (9,3)], [65, 66, 80]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨62400, ⟨[(7,4,0), (7,4,1), (7,5,0), (7,5,1), (8,4,0), (8,4,1), (8,5,0), (8,5,1)], [145]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨153, ⟨[(6,1), (6,2), (7,1), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨51, ⟨[(6,2), (6,3), (7,2), (7,3)], [68]⟩⟩,
  .edge ⟨18485, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨10293, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨10297, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨34877, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨280633, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (8,0), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨34873, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨279561, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨2114569, ⟨[(5,0), (5,1), (6,1), (6,2), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨3075, ⟨[(6,2), (6,3), (8,2), (8,3)], [68]⟩⟩,
  .edge ⟨1590281, ⟨[(6,1), (6,2), (8,0), (8,2), (9,0), (9,1)], [65, 66, 80]⟩⟩,
  .edge ⟨18720, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨589833, ⟨[(6,1), (6,2), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨1131520, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨199680, ⟨[(8,2), (8,3), (9,2), (9,3)], [260]⟩⟩,
  .edge ⟨393222, ⟨[(6,0), (6,3), (9,0), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨196694, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [65, 66, 80]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨196656, ⟨[(7,2), (7,3), (9,2), (9,3)], [132]⟩⟩,
  .edge ⟨393312, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1182725, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨658437, ⟨[(4,0), (4,1), (6,0), (6,2), (8,2), (8,3), (9,1), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2231309, ⟨[(4,0), (4,1), (6,0), (6,2), (8,2), (8,3), (9,1), (9,3)], [65, 66, 80]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨3993600, ⟨[(8,4,0), (8,4,1), (8,5,0), (8,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [273]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1114117, ⟨[(6,0), (6,2), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨2162701, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨327734, ⟨[(6,0), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨6150, ⟨[(6,0), (6,3), (8,0), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨6240, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1179744, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨655456, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2228328, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨399360, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨3933120, ⟨[(7,4,0), (7,4,1), (7,5,0), (7,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [145]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨203024, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨661504, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1185792, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨2242560, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨211472, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨202896, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1120304, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨596016, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨2177072, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨6304, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨14880, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨333872, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨2162697, ⟨[(6,1), (6,2), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨1114185, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨196709, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨527894, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3222, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3350, ⟨[(6,0), (6,3), (7,0), (7,2), (8,2), (8,3)], [65, 66, 80]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨559110, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨396432, ⟨[(4,0), (4,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨921104, ⟨[(4,0), (4,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨396560, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨327824, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨852496, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨327952, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨952320, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨885760, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨18438, ⟨[(6,0), (6,3), (8,0), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨411648, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨10246, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨403456, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨336896, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨332800, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨2163216, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1114652, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2162832, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨2162972, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1114260, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1114384, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨589968, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨590100, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨590352, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨34830, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨1148988, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨34976, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2197552, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨35116, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨35360, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨624688, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨1117348, ⟨[(4,0), (4,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2165920, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1117472, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2166060, ⟨[(4,0), (4,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1117740, ⟨[(4,0), (4,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨2166304, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨593056, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨593188, ⟨[(4,0), (4,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨593440, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2196480, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1147916, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨623616, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨34826, ⟨[(6,1), (6,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2162960, ⟨[(5,0), (5,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1114640, ⟨[(5,0), (5,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨196611, ⟨[(6,2), (6,3), (9,2), (9,3)], [68]⟩⟩,
  .edge ⟨34053, ⟨[(5,0), (5,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨33925, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨230944, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨196901, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2179077, ⟨[(5,0), (5,1), (6,0), (6,2), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨213541, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨3162, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,2), (8,2), (8,3)], [65, 66, 80]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨396368, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨196773, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2228238, ⟨[(4,0), (4,1), (6,0), (6,3), (9,1), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨1179654, ⟨[(6,0), (6,3), (9,0), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨393299, ⟨[(6,2), (6,3), (7,0), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨2180108, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨214572, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨214304, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2171904, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨2167816, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨206368, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨202280, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2228768, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨206116, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨230700, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨202016, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2228524, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨205984, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨230560, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨201888, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2228384, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1179812, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1123332, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1179936, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1119232, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1180204, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨599040, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨655652, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨594944, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨655904, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨655520, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨607236, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨214180, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨5656, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨5174, ⟨[(6,0), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨2262064, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨2237488, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨1213500, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨1188916, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨689200, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨664624, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨34076, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9492, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨33936, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9360, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨34320, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9744, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2245692, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨1197104, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨672820, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨17948, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨17556, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2233400, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨1184816, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨660528, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨1082373, ⟨[(5,0), (5,1), (6,0), (6,2), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨5283, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨13859, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨5411, ⟨[(6,2), (6,3), (7,0), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨5125, ⟨[(6,0), (6,2), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨2177027, ⟨[(4,0), (4,1), (6,2), (6,3), (8,0), (8,3), (9,1), (9,2)], [68]⟩⟩,
  .edge ⟨1120259, ⟨[(6,2), (6,3), (8,0), (8,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨595971, ⟨[(4,0), (4,1), (6,2), (6,3), (8,0), (8,3), (9,1), (9,2)], [68]⟩⟩,
  .edge ⟨589829, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨6197, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2162750, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨1114166, ⟨[(6,0), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨2172976, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨2181180, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨1124404, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨1132592, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨10532, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨10400, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨18596, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨6432, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2168888, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨589878, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨1179701, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2228285, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨655366, ⟨[(4,0), (4,1), (6,0), (6,3), (9,1), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨655413, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨18988, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨608308, ⟨[(4,0), (4,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨600112, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨10784, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨6696, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨346160, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨362552, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨337968, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨328216, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨34920, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨10336, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1114192, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2162776, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨589904, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨294, ⟨[(6,0), (6,3), (7,0), (7,3)], [65, 66, 80]⟩⟩,
  .edge ⟨559157, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨524821, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨527909, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨6227, ⟨[(6,2), (6,3), (7,0), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨215120, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨206928, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨231632, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨18515, ⟨[(6,2), (6,3), (7,0), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨10323, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (8,1), (8,3)], [68]⟩⟩,
  .edge ⟨35027, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (8,1), (8,3)], [68]⟩⟩,
  .edge ⟨346115, ⟨[(6,2), (6,3), (8,0), (8,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨337923, ⟨[(4,0), (4,1), (6,2), (6,3), (8,1), (8,3), (9,0), (9,2)], [68]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨886787, ⟨[(4,0), (4,1), (6,2), (6,3), (8,1), (8,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨214112, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨230504, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨205920, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨6419, ⟨[(6,2), (6,3), (7,0), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨6291, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨14867, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (8,0), (8,3)], [68]⟩⟩,
  .edge ⟨1182800, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨658512, ⟨[(4,0), (4,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2231504, ⟨[(4,0), (4,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨852515, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨327971, ⟨[(6,2), (6,3), (7,0), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨327843, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨201001, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨1179731, ⟨[(6,2), (6,3), (7,0), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨655443, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (9,1), (9,3)], [68]⟩⟩,
  .edge ⟨2228435, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,2), (9,1), (9,3)], [68]⟩⟩,
  .edge ⟨327738, ⟨[(4,0), (4,1), (6,1), (6,3), (7,2), (7,3), (9,0), (9,2)], [65, 66, 80]⟩⟩]

def witnesses020 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨8725, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65, 66, 80]⟩⟩,
  .edge ⟨201734, ⟨[(6,0), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨202757, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨197150, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨196886, ⟨[(6,0), (6,3), (7,0), (7,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨196758, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨215312, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2234376, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨203288, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨330758, ⟨[(6,0), (6,3), (8,2), (8,3), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨9315, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,3), (8,1), (8,2)], [68]⟩⟩,
  .edge ⟨34019, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,3), (8,1), (8,2)], [68]⟩⟩,
  .edge ⟨230414, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨214022, ⟨[(6,0), (6,3), (8,0), (8,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨205830, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,2), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨1117258, ⟨[(4,0), (4,1), (6,1), (6,3), (8,2), (8,3), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨393269, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨398384, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩]

def witnesses021 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1117190, ⟨[(6,0), (6,3), (8,2), (8,3), (9,0), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨592902, ⟨[(4,0), (4,1), (6,0), (6,3), (8,2), (8,3), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨2165894, ⟨[(4,0), (4,1), (6,0), (6,3), (8,2), (8,3), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨34950, ⟨[(4,0), (4,1), (6,0), (6,3), (8,1), (8,3)], [65, 66, 80]⟩⟩,
  .edge ⟨2162821, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65, 66, 80]⟩⟩,
  .edge ⟨231557, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨215045, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨206853, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨17462, ⟨[(6,0), (6,3), (7,2), (7,3), (8,0), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨9270, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨33854, ⟨[(4,0), (4,1), (6,0), (6,3), (7,2), (7,3), (8,1), (8,2)], [65, 66, 80]⟩⟩,
  .edge ⟨202761, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,3), (9,2), (9,3)], [65, 66, 80]⟩⟩,
  .edge ⟨330848, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2241539, ⟨[(4,0), (4,1), (6,2), (6,3), (8,0), (8,2), (9,1), (9,3)], [68]⟩⟩,
  .edge ⟨393491, ⟨[(6,2), (6,3), (7,0), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨398339, ⟨[(6,2), (6,3), (8,0), (8,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨660483, ⟨[(4,0), (4,1), (6,2), (6,3), (8,0), (8,2), (9,1), (9,3)], [68]⟩⟩,
  .edge ⟨1184771, ⟨[(6,2), (6,3), (8,0), (8,2), (9,0), (9,3)], [68]⟩⟩]

def witnesses022 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1114211, ⟨[(6,2), (6,3), (7,0), (7,3), (9,0), (9,2)], [68]⟩⟩,
  .edge ⟨17699, ⟨[(6,2), (6,3), (7,0), (7,3), (8,0), (8,2)], [68]⟩⟩,
  .edge ⟨589923, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,3), (9,1), (9,2)], [68]⟩⟩,
  .edge ⟨951299, ⟨[(4,0), (4,1), (6,2), (6,3), (8,1), (8,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨410627, ⟨[(6,2), (6,3), (8,0), (8,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨402435, ⟨[(4,0), (4,1), (6,2), (6,3), (8,1), (8,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨1182992, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2162915, ⟨[(4,0), (4,1), (6,2), (6,3), (7,0), (7,3), (9,1), (9,2)], [68]⟩⟩,
  .edge ⟨393363, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨918035, ⟨[(4,0), (4,1), (6,2), (6,3), (7,1), (7,2), (9,0), (9,3)], [68]⟩⟩,
  .edge ⟨201824, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "A-AhAaxJAHkVACLLAAGXAABAAAIjAAB2ABKFAAbBAAUHAANDAABUAAPrAACEAARlAABEAATZAAAWAACSAAWDAABUAAYnAAGkAAaZAAGcAACYAA1ZAAeDAAFqAAglAADWAAinAAFeAAkpAAFWAAqrAAnHAAE4AApfAAEKAADIAA0fAAtPAAAQAAvRAAAKAAxTAAGAAAzNAAAOAACUAADIABJlAA4DAACGABInAA7PAADCAA9TAADEAA_RAADGABBbAADUABDfAADKABFNAABMABHdAAFkAABQAACYAACSACGDABNBAABUABtZABQlAADWABSnAAFeABerABVRAAAKABXTAADYABZPAAAQABbNAAAOABdbAAE2AADSABgpAAFWABiPAAAQABkRAAAKABqTABnHAAA6ABpbAAGCAADSABsNAAAOAACUACFlACEnABxTAADEABzPAADCAB1NAABMAB3bAADUAB5RAADGAB7fAADKAB9HAAIgACDrACCdACBpAABuAACaAABQAACcAACYAACSACKZACJlAADWAAByAACIAEjFACuBAChXACQjAABwACaHACTDAABmACVrAACEACXnAABsACZTAAA0AAE-ACcDAABmACenAAGkACgPAAAMAAFiACpHACkTAAA0ACmPAAAMACoZAAAWAACoACrPAAAMACtZAAGcAACoADkXACxjAABwADLnAC0DAAJIAC2TAADoAC4PAADkAC6RAADmAC8NAAHiADKrADJpADIHADBZAAE4ADDbAAE2ADFfAAEKADHdAABuAABQAAAEAACMAAE-ADjPADODAAC2ADQpAADgADSrAADcADiNADVlAABMADhTADYZAAAOADgRADbbAAF6ADddAAASADffAAF8AACAAAFUAAE-AACMAAFiAECZADnPAAAQADpnAAFeAEBjADsDAAIkADyTADvHAAFoADxNAAAOAAAEAD0RAAAKAD2NAAAOAEAbAD_HAD6pAAFSAD8rAAE2AD-lAADUAACUAAAEAAG2AAFiAEejAEdPAEGDAAIsAEaTAEZRAEKnAADkAEMpAADgAEOrAADYAEQbAAF6AEYNAETlAABMAEVfAAF8AEXdAAASAACAAACKAAG6AEcbAAF-AACqAACoAEiPAEhnAADkAACYAACoAF5XAEmjAABwAFenAFDHAEqBAABsAFAlAEtPAADCAEvTAADEAExNAABMAE_pAE0ZAADWAE2RAADGAE-DAE5fAADKAE7bAADUAE9dAABuAABQAAACAACMAFCNAAHiAAB4AFbDAFGZAAFeAFITAADoAFarAFLPAADcAFZpAFONAAHeAFYlAFRRAADGAFTbAADUAFVfAADKAFXdAABuAABQAAB4AAFQAAE-AFdNAAHiAAACAF4DAF3NAFiBAABmAF2PAFlrAADcAF1TAFolAABMAFqpAAEUAF0RAFtZAAAKAFvfAAF8AFxbAAF-AFzdAAASAACAAAFUAAE-AAFiAACOAAHEAG7ZAGaHAF9BAAAWAF_PAAAQAGBTAAFoAGDNAAAOAGXjAGWbAGHRAAAKAGVDAGUdAGTfAGMnAAEOAGOrAAEKAGQlAADUAGSpAABuAACUAADuAAAeAAACAAG2AGZnAAFeAACOAG4DAGzjAGelAADWAGgPAAAQAGybAGjnAAFaAGlpAAFWAGxfAGorAAEKAGwdAGrRAAAKAGtTAAGAAGvNAAAOAACUAAG4AADuAAG2AG1PAAAQAG3nAAFeAAFiAG6PAAAQAAAuAHZjAHYDAHXPAHABAAEWAHUTAHDbAAF-AHTRAHSNAHHlAABMAHJrAADYAHLnAADkAHNpAADiAHPfAAF8AHRdAAASAACAAACKAAG0AHWbAAF-AACqAACoAACIAHjPAHeHAHdlAADCAACSAHiTAHhnAADkAACYAAHQAACoAPmBAKxFAJWLAIfXAHqjAAB2AHsDAABUAH-HAHvrAACEAHxTAAA0AHzNAAAAAH1PAAAMAH3RAAAaAH5lAABEAH7nAABsAH9pAACCAACUAIAnAAGkAICbAABYAIEPAAAMAIGRAAAaAIINAAAAAIKdAABWAIMZAAGmAIWTAIPpAACCAIRfAAD0AITlAABEAIVrAADYAACAAIefAIZlAABEAIbpAACCAIdrAADwAACUAABQAIhjAAB2AI3HAIklAABEAImrAACEAIonAABsAIqpAACCAI2ZAItDAABUAIvTAAA0AIxNAAAAAIzPAAAMAI1RAAAGAACUAACSAI5DAABUAI7lAABEAI9nAAGkAI_pAACCAJVZAJIrAJDPAAAMAJFRAAAaAJHdAAEgAADOAJUfAJTbAJMNAAAAAJOPAAAMAJQRAAAaAJSTAAIiAACUAADSAADIAACSAKCXAJxjAJaDAAEWAJuHAJdrAACEAJflAABEAJhTAAA0AJjNAAAAAJlZAAImAJnPAAAMAJpRAAAaAJrnAABsAJtpAACCAACUAJwNAAAAAAAEAJ5HAJ0rAACEAJ2nAABsAJ4NAAAAAACOAJ_DAJ8nAAGkAJ-NAAAAAACOAKBNAAAAAAAEAKeHAKFTAAA0AKHNAAAAAKZjAKKPAAAMAKMRAAAaAKYZAKPrAACEAKXbAKSlAABEAKUnAABsAKWpAACCAACUAAG2AACKAKbPAAAMAKdnAABsAACOAKkjAKhDAAEWAKjNAAAAAAAEAKmNAAAAAKoPAAAMAKsTAKrnAADoAACOAKwZAKvnAAGkAACOAACKAMrXALQLAK1jAAB2AK3DAABUAK7HAK6lAABGAAByALPlALOnAK_ZAACkALBTAADEALDNAABMALFPAADCALHRAADGALJbAAHMALLdAAHSALNfAAD2AABQAAHEAAByALujALTDAAEWALXHALWNAAAiAAACALtNALsRALblAABMALdZAACWALfpAADiALrPALinAADkALkrAADcALmdAAHuALobAAHwALqfAAHyAACAAAAuAAHkAAACAMiDAMJNALyHAAAiAL0nAAHiAMIPAMHRAL4ZAAHsAL6lAABMAL8pAADiAL-rAADcAMGTAMBbAAH2AMDdAAH0AMFfAAH4AACAAAE-AAFcAAFiAMhnAMMHAABsAMgrAMflAMQTAADEAMepAMTZAAGgAMVPAADCAMXRAADGAMZbAAH8AMbdAAH6AMdfAAH-AABQAACMAAB4AACQAACOAMmHAMlNAAAiAAACAMqNAMpnAAHiAAHEAAACANNLAMuDAABUAMwjAAB2AM0HAMzlAABGAAByANMlANLnANKrAM5PAADCAM7TAADEANJfANIpAM_NAABMANBRAADGANHZANGbANFdAACAAADMAADQAACIAAEsAADqAAEqAAHEAAByANZHANQNAAAiANUjANTDAAEWAAACANWPAABSANYnAABsAACOAPBDANcjAAEWAOSNAN7TAN0PANxRANilAABMANknAADkANmrAADYANwZANppAADiANvbANudANtfAABQAADIAADOAADSAACSANznAADkAAFcAN4RAN3pAADiAAFQAN6nAADoAAFcAOJPAOERAN_lAABMAODZAOCnAADkAAFgAACSAOIZAOHnAADkAAFcAAG6AORZAOORAONpAADiAAFQAOQnAAHiAAFcAACoAOkTAObPAOYRAOXlAADCAAB4AOanAADkAACOAOfRAOerAADYAACQAOjZAOinAADoAACOAACKAPAZAOtPAOqRAOplAADCAAB4AOsnAADkAACOAOxRAOwpAADiAACMAO_bAO-dAO9nAO8fAO7pAO6rAO5lAACAAAB4AACQAACMAADuAACOAAAeAAG0AACKAPbjAPaNAPZPAPYRAPXTAPInAADkAPWfAPLlAABMAPNpAADiAPPrAADYAPVZAPUbAPTdAABQAADMAADQAACIAAC6AAA6AAHkAAAuAAACAPlNAPkPAPjRAPiTAPhlAABMAAByAAA6AAHkAAAuAAACASSLARVXAQuFAPrjAAB2AQBDAP-HAPvfAADqAPxZAACIAPzlAACGAP1bAADQAP3dAADMAP5pAAGqAP7rAAGoAP9nAAG-AACAAQAbAADQAAAkAQbZAQWbAQFlAACsAQHnAACkAQJrAACmAQLpAACiAQVdAQOPAACoAQQTAACqAQSNAAAeAQURAABqAACUAAJyAQaHAQZlAACsAAJ0AAAkAQtlAQsHAQfTAAHYAQhRAADGAQjNAABMAQlPAADCAQnbAAHWAQpdAAHSAQrfAAHUAABQAAAWAAJkAQwjAAB2ARUZAQzlAACsARTbARKfAQ3rAACmAQ5nAACkARJDAQ8HAAEQARIdAQ_NAAAeARBTAACqARDPAACoARFRAABqARHpAACiAACUAAA2AAByARSHARNTAACqARPNAACKARRPAACoAAEaAAAmAAAgAAGcARxFARYjAAB2ARwDARtHARclAACGARenAAG-ARgpAAGqARirAAGoARsZARlNAAACARnRAAAIARpPAAAuARrTAAA6AACUAACSARvlAACGAABOAABmARzjAAB2ASRDAR4HAR3lAAIgAABKASQlASPnASOrASNpAR-TAADEASANAABMASCPAADCASMfASFRAADGASLZASKbASJdAACAAAAYAAAgAAAWAAAmAAB6AAB-AAB8AABKAABmAYSXAUpjAT0FAStDASqHASZZAACIASblAAByASdNAAB0ASfRAAIqAShPAAIsASjTAAIoASlfAADqASnbAADQASpdAADMAABQASsZAACIAAAWATTZATANASxlAABMAS9HAS0rAAHgAS2pAACaAS4nAACYAS6RAACWAS8dAAHuAAJsAS_dAAHuAABiATSHATDRAACWATFTAAIyATHPAACgATRdATKlAACSATMrAAIwATOnAACYATQpAACaAACUAAAcAAAEATzHAToNATnRATYlAABMATarAADeATcpAADiATenAADmATgdAAHuATibAAHwATmPATlfAAHyAACAAAGWAAGaATyRATrlAADGATtrAADeATvpAADiATxdAAIuAAAcAAGaAAAWAUoZAUHNAT4lAABMAUEHAT7rAAHgAT9pAACaAT_PAACgAUDfAUCDAAEQAAAuAAEaAUGdAAHuAAA2AURHAUKRAACWAUQDAUNTAAIyAUPfAAEQAAEYAAACAUndAUURAACWAUmDAUlfAUYlAACSAUkbAUbTAACeAUdPAACgAUfnAACYAUhpAACaAUjrAACcAACUAAAgAAAmAAACAAAYAAGcAW1FAVyDAVbHAVCnAUvTAADoAUxfAAC6AUzNAAHiAU1RAADmAU3PAADkAVBpAVArAU7ZAACIAU9bAADQAU_dAADMAABQAAE-AACMAVGpAVFTAADaAAFgAVKrAVJNAAHgAACMAVaNAVZPAVOfAADqAVQlAABMAVYTAVTZAACIAVVbAADQAVXdAADMAACAAAE-AAFOAACMAVpnAVeNAAHiAVorAVhPAADcAVjRAADmAVlTAADYAVndAADMAAAYAACQAVxNAVwPAVtpAADgAVvdAADMAABoAAFiAACOAWcNAV1nAAHiAV3lAABMAWbZAWKHAV7rAAHgAV9pAAHeAWJPAWITAWHRAWGbAWFdAWEfAABQAAJwAAJyAAJ0AAFUAAE-AAFOAWaTAWNpAAEUAWZdAWQrAADYAWYPAWXbAWWfAWVRAABQAAFUAAAoAAAkAAFOAABiAAA6AAJkAW0HAWzlAWgTAAHYAWiPAADCAWkRAADGAWyZAWxnAWwdAWvpAWurAWtbAWsfAACAAAI4AAI2AAE-AACMAAAcAACOAAGWAAB4AAAEAYNDAXWHAXFnAXCpAW7TAADoAW9NAAHeAW_PAADkAXBfAAEQAAEaAXEPAADkAAFQAXJpAXINAAHeAACOAXVPAXUNAXTRAXOrAADcAXQlAABMAXSfAAEQAAGUAAFUAACMAAFQAXypAXvrAXsnAXbNAAHeAXdTAADYAXrfAXqdAXhPAADcAXjRAADiAXpZAXobAXnlAACAAAB4AAAgAAAWAAAYAAAmAXuRAADiAAFcAXxNAAHeAACQAX2nAX1NAAHiAACMAX6rAX5PAADcAAFQAYMNAYLfAYKPAYJRAYIdAYHTAYClAABMAYGZAYFbAABQAAAgAAAWAAE-AAA2AAFGAAFOAAAmAACMAYRNAYQnAAHiAAHEAAACAZwFAZlHAYwjAYvDAYYTAAIoAYaNAAB0AYcPAAIsAYeRAAIqAYuZAYtbAYsdAYrfAYklAAByAYmnAAHEAYopAAEsAYqrAAEqAACUAADuAAAeAAG2AACKAABmAZKNAYzlAABMAZJZAY2nAAHiAZITAY5pAADaAY7rAADYAZHPAZGDAZFRAZEbAZDdAZCfAABQAADIAADOAADSAAFUAABmAAFOAAFgAACSAZkZAZPTAZOlAAHYAAB4AZTPAZSlAADCAAB4AZjbAZinAZXRAADmAZhdAZgfAZfpAZerAZdlAACAAAB4AAE-AACMAADuAAAeAACOAAG2AACKAZvNAZqjAZpDAAB0AABmAZuZAZtlAABMAABOAAAWAAAsAawDAaNHAaMPAaLNAaKRAZ3lAABMAaJjAZ6rAADcAZ8nAADkAZ-pAADiAaITAaHZAaGbAaFdAaEfAABQAAGUAAA2AAAgAAGcAAHqAABKAABCAAAqAAAwAanjAamTAalNAakPAajRAaUlAABMAaWpAADiAaYnAADkAaidAahfAacrAADYAagZAafbAABQAAAgAAAWAAAmAAA2AABCAAAwAAAqAAA4AavNAauTAatPAaslAABMAABKAAAwAAA4AAAqAABmAs_VAiWBAeTFAcgXAbtLAa4jAABwAa6DAABmAbMHAa9rAACEAa_fAAAmAbBZAAAWAbDbAAAgAbFdAAA2AbHnAABsAbJpAACCAbLlAABEAACAAbOPAAAwAbQbAAAgAbSnAAGkAbURAABCAbWNAAAqAbYpAACCAbalAABEAbkrAbddAAA2AbfTAAECAbhZAAGcAbjfAAEKAABQAbsTAbnZAAGcAbpdAAA2AbrfAAD0AACAAACUAbvjAABwAcDHAbyrAACEAb0nAABsAb2pAACCAb4lAABEAb6fAAAmAcCNAb9ZAAAWAb_bAAAgAcBdAAAYAACAAAB4AcFDAABmAcHnAAGkAcJpAACCAcfNAcOrAcNPAAJOAAFiAceTAcdPAcSZAAGcAccRAcVfAAEYAcXbAAAgAcZdAAA2AcblAABEAACAAAAIAAFOAAA6AAAEAdaLAdPjAckDAAEWAc2HAcnrAACEAcpfAAAmAcrZAAAWActdAAA2AcvbAAAgAcxnAABsAczpAACCAc1lAABEAACAAc4PAAEoAc6nAAGkAc8pAACCAc-bAAAgAdAdAAA2AdCZAAGcAdOfAdFRAAEYAdHNAACyAdJTAAEcAdLlAABEAdNrAAEKAACUAAEQAdVHAdSZAAAWAdUlAABEAACSAdXZAAGcAdZlAABEAACSAd4HAddZAAAWAdzjAdgfAAAmAdibAAAgAdkdAAA2AdyNAdnrAACEAdxPAdwTAdrlAABEAdtnAABsAdvpAACCAACAAACqAACoAAAeAd1bAAAgAd3rAACEAACcAd6ZAAGcAeIjAd9DAAEWAeHfAeAbAAAgAeGTAeFNAeEPAAEaAACoAAAEAAA6AAEQAeKbAAAgAeSNAeRTAeQPAePlAABEAACSAACoAACqAACKAgXLAe6XAeXjAABwAefHAeaDAABmAecZAAAWAeenAABsAAHEAehDAABmAe5nAekZAAFeAembAAFaAeofAAEOAe4pAerdAABuAe3rAeuPAAD6AewTAAECAeyRAAD8Ae2NAe1lAAJeAAByAABQAAEqAAEsAAHEAfYjAe9DAAEWAfBHAfAZAAAWAACIAfXfAfWZAfFnAAEOAfVbAfINAAIEAfKPAAFIAfMTAAEcAfORAAFEAfQlAADUAfSrAAEKAfUpAAFWAACUAADQAACIAADqAgMDAffHAfcZAAAWAfelAABGAACSAf1ZAfilAADWAf0bAflnAAFaAfnNAAI2AfzdAfqRAAGaAfspAABuAfurAAE2AfwPAAGWAfyTAAGYAACUAADOAADSAgLlAgKnAf5bAADUAf7fAADKAf9NAAJuAgJrAgARAAIUAgIpAgDPAAIWAgFTAAISAgHdAABuAABQAACaAACcAACYAACSAgQHAgPZAAAWAACIAgWZAgVfAgUlAADWAAByAADqAACIAg5XAgajAABwAggHAgdDAABmAgfnAABsAAHEAgiDAABmAg4nAg3pAg2rAg1lAgoZAADWAgqbAADUAgsfAADKAg0NAgzRAgyPAgxTAACUAAA6AAAuAAAIAAACAAByAAEqAAEsAAHEAhHHAg8ZAAAWAhCjAg_bAAAkAhBDAAEWAACIAhEbAAAkAhGnAABsAACYAh1DAhKjAAEWAheZAhNnAAFeAhdNAhcPAhbRAhaTAhTlAADWAhZbAhYdAhXfAABQAADIAADOAADSAAFgAAFcAAFiAACOAhibAhhnAAFaAACYAh0TAhzNAhyPAhxRAhwlAhvrAhunAhrfAADKAhtpAACUAACaAACYAACcAACSAAG0AACoAACKAACqAiPjAiOfAiNZAiMbAiLdAh8nAAEOAiKNAh_lAADUAiBpAABuAiDrAAEKAiJPAiIRAiHTAABQAAA6AAHkAAAuAAACAADMAADQAACIAADqAiVZAiUfAiTnAAEOAAHEAADqAACIApALAkBjAiaXAABwAjiFAixDAiuHAifNAAACAihRAAHkAijPAAAuAilTAAA6AinnAAHEAippAAEsAirrAAEqAitlAAByAACUAiwPAAAuAABSAjNNAi0ZAAJ-Ai2bAAIEAjEHAi5fAAICAi7dAAIAAi9nAACOAi_pAACMAjBrAACQAjDlAAB4AACAAjMPAjHnAACOAjJdAAFmAjLfAAFKAAEQAABSAjhZAjQPAAFMAjgHAjTRAAFEAjVTAAE8AjfbAjYnAAFaAjapAAFSAjcrAAE2AjelAADUAACUAAH2AAAiAAHsAkANAjlZAAJ-Aj_DAj8TAjpbAAE6AjrHAAAEAj7PAjunAACOAj6RAjxdAAE0AjzfAAEcAj1pAACMAj3rAAE-Aj5lAAB4AACAAAAGAAAMAj-HAAAEAAA0AACIAAAAAl3XAlQFAkZDAkWHAkHfAADqAkJZAACIAkLbAADQAkNdAADMAkPNAAACAkRPAAAuAkTRAAHkAkVTAAA6AABQAkYPAAAuAABSAkvPAkcnAAEEAkuNAkfbAAG2AkhZAACKAkjdAAAeAklfAADuAknlAAJeAktRAkqpAAD4AksrAAD6AACAAAJiAAIcAk9NAkybAAHcAk8HAk1ZAACKAk3fAAHaAk5dAAAeAk7lAAJeAAJ6AABSAlPHAlOnAlBRAAEGAlNlAlETAAEIAlGZAADWAlIbAADUAlKfAADKAlMdAAFkAABQAAEuAAIcAAAiAl2NAlvTAlUZAACKAlWbAAHOAlqDAlZHAAAEAlpPAlcfAADuAloRAlfdAAAeAlhnAAEEAljrAAD6AlllAAJeAlnpAAD8AACAAAAGAAAMAluPAltnAAEEAAHEAAAMAl1HAlyDAAAEAl0lAAJeAAByAAA0AAAAAnzDAm2FAmTZAmMHAl9lAADWAl_nAAFeAmBpAAFWAmDrAAE4AmFNAAACAmHRAAAIAmJPAAAuAmLTAAA6AACUAmOlAADWAmQnAAFeAmSNAAACAAAiAmpHAmYbAmXnAAFaAACYAmolAmnnAmcfAADKAmeNAAACAmgdAAFkAmiPAAAuAmkRAAHkAmmTAAA6AABQAACYAACSAmtbAmsnAAFaAACYAm1lAm0nAmxfAADKAmzNAAACAAAiAACYAACSAnSZAm_HAm6lAADWAm8nAAFeAm-TAAA6AAHoAnRTAnClAADWAnEnAAFeAnQNAnPPAnObAnNdAnMfAnLRAABQAAAaAADIAADOAADSAAAMAAAAAAA0AncHAnXbAnWnAAFaAACYAnblAnaTAAA6AAIiAACSAngbAnfnAAFaAACYAnyTAnxlAnwrAnvNAnuPAntRAnsnAnpfAADKAnrpAACUAACaAACYAAAGAAAMAAAAAACcAACSAAA0Ao7FAoeZAn3lAADWAodNAn6nAAFeAoMHAn9pAAFWAn_rAAE4AoLPAoKRAoJTAoIbAoHdAoGfAABQAADIAADOAADSAAJ8AAJiAAJ6AocfAobPAoaTAoZbAoSpAAFSAoUrAAEKAoYRAoXdAABQAADOAAJiAADSAAA8AABSAADIAAEuAo6lAo5NAoibAADUAo0HAoznAomfAADKAoodAAFkAoyPAoxRAowTAovpAourAACUAACcAACaAAIKAAIGAAIIAACYAo4nAo3fAADKAAEQAACYAAHsAACSAo_ZAo-lAADWAAByAACIArkFAp9XAp8DApFjAABwApHnAAJIApJpAAJGApnHApWrApNfAADqApVNApQZAACIApSbAADQApUPAAJKAAFiAACMApYlAAI0ApmNApbfAADqAplPApkTApfZAACIAphbAADQApjdAADMAACAAAE-AAFOAAB4Ap7NAp6PAp5TApsZAACIApubAADQAp4RApxfAAJMApzdAADMAp1lAAI0Ap3rAAJKAACAAAAGAAA8AABSAAAiAABUAqtZAqCjAqBDAAIkAABUAqoNAqFnAAFeAqHlAADWAqZHAqKrAAE4AqYPAqXTAqOpAAFWAqWRAqVbAqUdAqTfAABQAADIAADOAADSAAFUAAE-AAFOAqnTAqmPAqlbAqkdAqjfAqgpAABuAqiRAABQAAFUAABgAABeAABaAABSAAA8AqsHAqrnAAFeAACOAAAiArJjArIDAqxbAAI-ArHHAq0fAAI6Aq2dAAI8ArGNArFPArETArDRAq8lAAByAq-nAAHEArApAAEsArCrAAEqAACAAABqAACqAACoAAAeAABaAABUArjNArObArNnAAFaAACYAriHArhPArgTArflAreRArdnArWfAADKArYdAAFkArcpArbrAACUAACcAACaAACYAAG6AACSAACqAACoAABaAACKAsOXArnjAABwAsNDAsMnAr3HAr2pAr1lAruZAADWArwfAADKArybAADUAr0NAAJAAAAAAAJCAAHAAsLpAsKrAsJlAr8ZAADWAr-bAADUAsITAsBfAADKAsHNAsGPAsFRAACUAAAGAAAMAAAAAAA0AAJCAAHCAAHAAAHGAABUAs-DAs5jAs4bAs3ZAsoHAsVnAAFaAsndAsmfAsZrAAEKAsblAADUAsdpAABuAslNAskPAsjRAsiTAABQAAHoAAAaAAAMAAAAAAHmAABWAs2fAs1dAssnAAEOAs0TAszNAsyPAsxRAABQAAAaAAAMAAAAAAA0AABWAABcAAGmAABYAs9ZAs8nAAFeAAHGAAGmAABUA3nBA08LAx1XAukFAtLjAtGDAAEWAtIZAAImAtKPAAEoAAAQAtRDAtOPAAAuAtQZAACIAAAQAt3PAtUZAACoAtkHAtXrAACEAtZbAAG2AtbdAAG4AtdfAADuAtflAABEAthnAABsAtjpAACCAACAAt2TAtnbAAG2AtpdAAG4AtrfAADuAt1RAtulAABEAtwnAAGkAtypAACCAt0rAAJOAACAAAAKAAFoAujZAuOHAt7TAAHQAt9rAACEAt_NAACKAuBRAAG6AuDlAABEAuFnAABsAuNbAuMdAuLfAuKpAACCAACUAAF8AAASAAF-AuibAuRRAAG0AuTTAACqAuVNAACKAuhdAugfAuZlAABEAubnAAGkAudpAACCAufrAAEgAACUAAF8AAASAAF-AAAQAwMZAvBjAuoHAAJcAuqPAACoAvAbAutlAACSAuvTAACqAu_dAuyNAAAeAu0RAABqAu-fAu3DAAEWAu5nAACYAu7pAACaAu9rAACcAACUAAF4AAAUAAF-AvtDAvUHAvFNAAAEAvHTAAA6AvJPAACoAvLRAAAIAvTbAvOlAABGAvSdAvRfAAEQAAF8AAASAAF6AvqbAvXPAACoAvpdAvaNAAAeAvcTAACqAveRAABqAvofAvhlAAH6AvjnAAGiAvlpAAGgAvnrAAGeAACUAAF4AAGMAvsPAACoAAF-AvvPAACoAv3HAvyTAAHQAv0NAACKAv2lAABGAAByAwLbAwKdAv7NAAAeAv9TAACqAv_RAABqAwJfAwIlAwHnAwGpAwFrAACAAAEqAAEsAAHEAAByAAF4AAGMAAF-Ax0PAw5jAw4NAwjHAwSDAAAEAwUrAACQAwWbAAG2AwYnAABsAwiRAwbfAADuAwdpAACMAwfdAAAeAwhlAABGAACAAAAKAw3TAwmbAAG2Aw2RAwpnAACOAwrDAAEWAwtdAAAeAwvfAADuAwxpAACMAwzrAAE-Aw1lAAB4AACAAAAKAAFoAAAOAxTDAw-HAw9NAAAEAAAOAxSTAxRNAxCbAAG2AxQRAxFlAAIUAxHdAAAeAxJfAADuAxLnAAJuAxNpAAJqAxPrAAJ4AACAAAAKAAAOAAFoAxfHAxeNAxXbAAG2AxdRAxafAADuAxcpAACwAAEsAAAKAAAOAxzTAxyRAxjbAAG2AxlfAADuAxxNAxodAAAeAxwlAxvnAxupAxtrAACUAAEqAAEsAAHEAAByAAAOAAAKAAFoAAAQAzDjAyaFAx5DAAEWAx7PAAEoAyXHAx-rAACEAyANAACyAyCRAAEeAyWZAyJTAyGnAABsAyIdAAEiAAASAyLlAABEAyNnAABsAyVbAyUdAyTfAySpAACCAACUAAF8AAASAAF-AAAKAyZNAACyAAEkAycDAAEWAzCPAynHAygnAABsAymRAyjrAACuAylZAAIYAACIAAC4AzBRAy6TAy5NAysnAACOAy4fAyvpAACMAyxrAAE-Ay3ZAy2bAy1dAABQAADMAADQAACIAAC6AAEkAzAfAy_NAy-nAACOAAC0AAEkAADqAAC4AAC2AzvFAzGlAABEAzuNAzJDAAACAztZAzsPAzdHAzOrAACEAzQnAABsAzSpAACCAzcRAzbTAzabAzZdAzYfAABQAADIAADOAADSAAC-AADAAzrRAzqfAzpbAzodAzjrAAEgAzlTAABQAznnAAGkAAC-AADOAADSAAEQAADAAAC8AACSAAEmA0jDA0MlAzzHAABGA0JZAz2PAAIWAz4RAAIUA0IbA0HdA0GfAz_NAz-pAAJqAAJ2A0FpA0EnA0DrAACAAAIQAAIOAAIMAAF4AAASAAF6A0LPAAIWAAAQA0iNA0PHAAAEA0hZA0gPA0fRA0cTA0VnAAJuA0bbA0adA0ZfAABQAADIAADOAADSA0enAAJuAAC-AADAAAC8AACSAAEmA07lA0mHAABGA06ZA05fA04bA03dA02NA01RA00nA0zPA0ypA0xrAACAAAEqAAEsAAC2AAHEAAC4AAEkAADMAADQAADqAACIAAByA3mXA2FjA1uFA1BDAAEWA1DZAAImA1XHA1GlAABEA1IrAACEA1WPA1LnAABsA1NbAAJUA1PdAAJSA1VRA1SfAAJQA1UpAACCAACAAAAKAAAQA1tPA1sTA1rRA1clAABEA1qNA1fdAAJSA1hbAAJUA1jfAAJQA1lnAAGkA1npAACCA1prAAJOAACAAAAEAAAIAAA6AAAQA1wDAAEWA2EZA1zHAAJcA2DbA2CdA13lAACSA2BfA2ANA1_PA1-RA19TAABQAAA6AAHkAAAuAAACAAJaAAJWAAJYAAFqA2lFA2InAAGkA2kZA2RrA2MDAACIA2OHAACEA2QPAAJOAAFiA2TDAACIA2jTA2iNA2hPA2YpAACCA2gbA2ffA2eRA2ddAABQAAGGAAFUAAFsAAFuAAFOAACOAAE-AAGSA3PDA26nA2pHAABsA2rZAAGiA25pA24rA23lA22PA21RA20TA2zNAACUAAAOAAFoAAAKAAAQAAJEAAGOAAGQA3OZA3NbA2-pAAGgA3MdA3LfA3ClAAH6A3KNA3JPA3IRA3HTAABQAAFgAAFUAAFQAAB4AAF0AAGGAAF2AAGSA3THA3SnAABsAAHEA3lZA3knA3jpA3irA3hdA3gbA3ffA3eNA3dlAACAAAByAAACAAJaAAJYAAJWAAEqAAEsAAHEAAFqAABAA7hFA6mLA5jXA5YHA35DA3yjA3vZAACIA3xPAAAuAAAQA30fAADqA32ZAACIA34PAAAuAAAQA4pjA4SZA39TAAHQA3_PAACoA4BNAACKA4DRAAG6A4RbA4GlAACSA4IrAACcA4QdA4PfA4MnAACYA4OpAACaAACUAAF8AAASAAF-A4oPA4nNA4mRA4XbAAG0A4ZfAADuA4lTA4cdAAAeA4enAACOA4gpAACMA4irAACQA4klAAB4AACAAAGAAAAKAAAOAAAQA5BZA4sPAACoA4uNAACKA5AlA4xTAAHQA4zRAAG6A4_bA4-fA49dA48nA47pA46rAACAAAIeAAIaAAIcAAASAAF8AAF-AAEuA5XPA5WNA5FbAAG2A5HdAAAeA5VlA5KfAADuA5URA5TTA5SnA5RpA5QrAACUAAJgAAJoAAJmAAGAAAAKAAJkAAAOAAAQA5iZA5djA5cPAACoAABSA5fDAACIA5hPAACoAABSAAAWA6DjA6CDA5_HA5oNAAACA5qPAAAuA5sRAAHkA5uTAAA6A5-ZA59bA58fA5zlAAByA57dA52nAAHEA54pAAEsA56rAAEqAACUAAASAAF8AAF-AAAKA6BPAAAuAABSAABmA6lDA6eHA6HNAAACA6dZA6clA6LRAAAIA6NPAAAuA6bpA6QTAAA6A6abA6ZfA6YdA6XnA6WrAACAAAIQAAIOAAASAAF8AAF-AAIMAAEmAAAOA6kZA6jlA6iNAAACAAAiAABOAAAWAABmA7gXA7FjA7EDA7BHA6sZAACIA6ufAADqA7APA6xlAAByA6zbAADQA6_TA62dAADMA6-RA65nAAHEA67pAAEsA69rAAEqAACAAAAKAAGAAAAQA7DZAACIAAAWAABUA7fDA7cHA7JfAADqA7LZAACIA7bnA7aPA7ZpA7YTA7XNA7WRA7VrA7UlAACUAAJEAAFsAAAKAAAOAAGAAAGQAAAQAAF0A7eZAACIAAAWAABUAABAA8tLA7yXA7tHA7sZA7pjA7oPAACoAAAMA7rPAACoAAAMAAGcA7xZA7wPAACoAAAMAAAWA8SjA77HA76DA75PA74NAAAEAAAAAAAMAABmA8RDA8QTA8PPA8ONA8NRA8CnAACOA8EpAACMA8MdA8LfA8KZA8JbAABQAAAgAAAWAAAmAAA2AAAaAAAAAAAMAAA0AABmA8sDA8ZHA8YZA8XRAAAIAAAaAAGcA8rZA8qlA8pfA8obA8ndA8mNA8lTA8kPA8jRAABQAAAaAAAMAAA0AAAAAAA2AAAgAAAmAABKAAAWAABmA9_XA9WjA9BHA9ADA8_ZA8-bA81fAAEQA89PA88RA85lAACSA87pAACaAAGUAAAaAAAMAAAgAAGcAABUA9VZA9UdA9TfA9SbA9HlAACSA9RDA9QTA9PNA9OPA9NRAABQAAAaAAAMAAAAAAA0AABUAAAgAAAmAAA2AAAWA9-DA9tHA9snA9rPA9qpA9pRA9obA9nNA9gfAAEQA9mTA9llA9krAACUAAFsAAJCAAGAAAAAAAAgAAAaAAHAAAAMAAHGA99TA98PA97RA96NA95ZA94fA93dA92bAABQAAAgAAA2AAAmAAAWAAAAAAAaAAAMAAA0AABUAABABhQJBPDVBEcBBAjFA_YLA-HXAABAA-xjA-KDAABUA-cHA-NTAAA0A-PPAAAMA-RRAAAaA-TNAAAAA-VZAAAWA-XfAAAmA-ZdAAA2A-bbAAAgAABQA-enAAHGA-gPAAAMA-ipAAHAA-kRAAAaA-mbAAAgA-oNAAAAA-wfA-rTAAGAA-tlAAJCA-vrAAFsAACUAAEQA_HHA-0ZAAAWA-2dAAA2A-4fAAAmA-6bAAAgA_GlA-9DAABUA-_TAAA0A_BNAAAAA_DPAAAMA_FRAAAaAABQAACSA_JDAABUA_LZAAGcA_NbAAAgA_XfA_QPAAAMA_SRAAAaA_WlA_VpAAGUAACaAACSAAEQBAUXA_1jA_cDAABmA_wHA_fZAAAWA_hlAABKA_jfAAAmA_lbAAAgA_ndAAA2A_pNAAAAA_rTAAA0A_tPAAAMA_vRAAAaAABQA_yZAAGcA_0RAAAaAAAIBANHA_4DAABmA_6TAAA0A_8PAAAMA_-NAAAABAARAAAaBAMnBALpBAEdAAA2BAGfAAAmBAIZAAAWBAKbAAAgAABQAACMAACOBAPDAABmBARPAAAMBATNAAAAAAAEBAaHBAXZAAAWBAZPAAAMAACoBAcZAAGcBAgjBAfPAAAMAACoBAiPAAAMAACoBBfLBAmXAABABBCjBApDAABUBAtHBAsZAAAWAACIBBBfBBAZBAxnAAF0BAzPAAAQBA1pAAGQBA3TAAGABA5NAAAOBA7RAAAKBA9rAAFsBA_lAAJEAACUAACIAADqBBEDAABUBBIHBBHZAAAWAACIBBeZBBdfBBMPAAAQBBclBBbbBBQTAAGABBadBBTRAAAKBBZnBBYpBBXrAACAAAEqAAEsAAHEAADMAADQAAByAADqAACIBCjXBCEjBBjDAABmBBrHBBmZAAAWBBolAABOBBqNAAAiAAACBCDNBBuZAAAOBBwlAAEmBCCRBCBPBB0pAAIMBCATBB3bAAF-BB5fAAF8BB7dAAASBB9nAAIOBB_rAAIQAACAAAA6AAAuAAAIAAACBCGDAABmBCKHBCJPAABSAAAuBCiNBChPBCgRBCfTBCQZAAAKBCSbAAF-BCUfAAF8BCelBCXdAAASBCdnBCcpBCbrAACUAAEqAAEsAAHEAAByAAA6AAHkAAAuAAACBCvHBCmZAAAWBCsjBCrDBCqPAABSAACoAACIBCuPAABSAACoBEPDBDgjBDJZBC0PAAAQBC2NAAAOBDIbBDHdBC6lAAJkBDGfBC9RAAAKBC_TAAGABDBnAAJmBDDpAAJoBDFrAAJgAACUAADuAAAeAAG2BDfPBDeNBDNlAAEuBDdTBDcRBDRbAAF-BDTfAAF8BDVdAAASBDXnAAIcBDZpAAIaBDbrAAIeAACAAAG6AAHQAACKAACoBD4ZBDjPAAAQBDlNAAAOBDnRAAAKBD3bBD2fBDrTAAGABD1dBD0nBDzpBDyrBDxlAACAAAB4AACQAACMAACOAAAeAADuAAG0BEOTBENPBEMNBELRBD-bAAF-BEKlBEJrBECdAAASBEEfAAF8BEInBEHpAACUAACaAACYAACcAACSAAG6AACKAACoAAHQBEXjBEWfBEVZBEUPAAAQAAAuAACIAADqBEbZBEaPAAAQAAAuAACIBHILBEfXAABABGBjBFiFBE5DBE2HBElZAAFqBEnnAAHEBEppAAEsBErrAAEqBEtdAAJWBEvbAAJYBExfAAJaBEzNAAACBE1lAAByAACABE4nAAHEAABsBFPnBE8ZAAGSBE-bAAF2BFOpBFBdAAGGBFDfAAF0BFNlBFGNAAB4BFIPAAFQBFKRAAFUBFMTAAFgAABQAAH6AAGgBFhHBFgZBFTpAAGQBFVrAAGOBFXlAAJEBFZPAAAQBFbRAAAKBFdTAAFoBFfNAAAOAACUAAGiAABsBGAnBFlZAAGSBF5rBF4DBFpTAAE-BFrNAACOBFtPAAFOBF3pBFwbAAFuBFyfAAFsBF0RAAFUBF2dAAGGAABQAACCAACIBF_DBF-HBF9PAAFiAAJOAACEAACIAAGkBGZFBGYDBGFZAAFqBGXHBGIbAAJYBGKdAAJWBGWlBGNfAAJaBGPNAAACBGRPAAAuBGTRAAHkBGVTAAA6AABQAACSAAJcAAEWBHHDBHGZBGzHBGePAAAQBGgTAAA6BGiRAAAIBGylBGlNAAAEBGxdBGwbBGvfBGunBGtpBGsrAACAAAJOAACCAAGkAAJQAAJUAAJSAABEBHFlBHErBG3PAAAQBHDnBHCbBHBdBG8RAAAKBHAfBG_pAACAAACCAAJQAAJSAAJUAABsAACEAABEAAImAAEWBKQXBJDjBIYFBHlDBHOlAAByBHkHBHRZAACIBHTfAADqBHVbAADQBHXdAADMBHZNAAEkBHbRAAC4BHdnAAHEBHfPAAC2BHhpAAEsBHjrAAEqAACAAABGBH9lBHoNAAEmBH8HBHrZAACSBHtPAAC8BHvRAADABHzTBHynAAC-AAJuBH7nBH2bAADSBH4dAADOBH6fAADIAABQAAJuAAAEBIXHBICZBIBPAAAQAAIWBIWPBIVRBIGbAAF6BIIdAAASBIKfAAF4BISNBINpAAIMBIPnAAIOBIRrAAIQAACABIUpAAJ2AAJqAAIUAAIWAABGBJClBIbNAAEmBJBDBIeZAACSBIgPAAC8BIwHBIjRAADABIlfAAEQBInbAADSBIpdAADOBIvrBIuTBItnAAC-AAGkAABQAAEgBJArBI_nBI-pBI1RAADABI3TAAC-BI5bAADSBI7dAADOBI9fAADIAABQAACCAABsAACEAAACAABEBJtFBJsDBJHPAAC2BJjHBJKRAAC4BJSTBJNfAADqBJPNAAEkBJRnAAC0AACOBJUNAAEkBJinBJXfAAC6BJhpBJgrBJbZAACIBJdbAADQBJfdAADMAABQAAE-AACMAACOBJrnBJmRAAC4BJqrBJpZAACIAAIYAACuAABsAAEWBKPDBKOPBJzHBJyNAAEkAACyBKNrBKMNBKLRBJ4ZAAAKBKGTBKFlBKEnBJ9bAAF-BJ_dAAASBKBfAAF8BKDpAACUAACCAABsAABEBKKnBKJdAAASAAEiAABsAAEeAACyAACEAAEoAAEWBNiFBL7ZBKUPAAAQBLQjBK3DBKsHBKZTAAFoBKbRAAAKBKrbBKqfBKfNAAAOBKpdBKilAAByBKknAAHEBKmpAAEsBKorAAEqAACUAAAeAADuAAG2BKuNAAAOBK2bBKxRAAAKBK1fBK0pAAEsAACwAADuAAG2BLNHBK6TAAFoBK8NAAAOBLMbBK_RAAAKBLLlBLKdBLJfBLInBLHpBLGrAACAAAJ4AAJqAAJuAADuAAAeAAIUAAG2BLPNAAAOAAAEBLSNAAAOBLoHBLVTAAFoBLnbBLYRAAAKBLmnBLlDBLkdBLjfBLipBLhrBLglAACAAAB4AAE-AACMAADuAAAeAAEWAACOAAG2BL6DBL5rBL4bBL3nBLuRAAAKBL2fBL1pBL0dBLzlAACAAABGAAAeAACMAADuAABsAAG2AACQAAAEBNHjBMcDBMbPBMUHBMBbAAF-BMDdAAGMBMTNBMSTBMRRBMIfAAF4BMKlAAByBMMnAAHEBMOpAAEsBMQrAAEqAACAAABqAACqAAAeBMaTBMZNBMYlAAByAABGAACKAAHQAACoBM2HBMhbBMgPAAF-AACoBM1PBMkdAAGMBM0NBMzTBMyRBMpfAAF4BMxlBMwnBMvpBMurAACUAAGeAAGgAAGiAAH6AABqAACqAAAeAACoBNGNBNFTBNEPBNDRBM8bAAF6BNClBM_dAAASBNBfAAF8AAEQAABGAAAIAACoAAA6AAAEBNhHBNgPBNLbAAF-BNflBNeTBNPdAAAUBNdNBNcRBNTfAAF4BNbDBNanBNZpBNYrAACUAACcAACaAACYAAEWAABqAAAeAACqAACSAACoAAJcBO8jBO3DBOSPBNnZAAAQBN9HBNqbAAF-BN8RBN7TBN6NBNvdAAASBNxfAAF8BN5lBN4nBN3pBN2rAACUAAEgAACCAAGkAABEAACKAACqAAG0BORTBOQrBOPNBOORBONlBOMnBOFbAAF-BOHdAAASBOJfAAF8BOLpAACUAACCAABsAABEAAG6AACKAACEAAHQBO2ZBOnHBOWTAAFoBOmbBOldBOkfBObRAAAKBOjlBOinBOhpBOgrAACAAAJOAACCAAGkAABEAADuAAG4AAG2BO1rBO0bBOzdBOyfBOxlBOwnBOvpAACAAACCAABsAABEAADuAAG4AAG2AACEAACoBO7PBO6ZAAAQAACIAAAuBPCDBPBZBPAPAAAQAAEoAAImAAEWBZtBBTELBQhFBP4XBPJDAABUBPPjBPMZAAGmBPOnAAHGAAFeBPRbAABYBPTZAAGmBPjHBPWfAABcBPYdAABWBPinBPbTAAA0BPdNAAAABPfPAAAMBPhRAAAaAABQAAEOBP3nBPmdAABWBPofAAHmBP2rBP1lBP0pBPtNAAAABPvPAAAMBPxRAAAaBPzTAAHoAABQAABuAADUAAEKAAFaBQgjBP7DAABUBP9nAAHGBQTHBQApAAHABQCrAAHCBQElAAJCBQSZBQRbBQITAAA0BQQfBQLNAAAABQNPAAAMBQPRAAAGAACUAADKAADUAADWBQVpAAHABQXlAAJCBQfZBQefBQdbBQcNAAAAAAJAAADUAADKAADWAABwBSJXBRaZBQ_jBQmNAACKBQ8bBQpHAABaBQrPAACoBQtTAACqBQvlAACSBQxRAAG6BQznAACYBQ7fBQ6dBQ3pAACaBQ5rAACcAACUAAFkAADKBQ-nAACYAAFaBRBDAABUBRZbBREHAABaBRYfBRXdBRINAAAeBRKPAACoBRMTAACqBRORAABqBRWlBRVnBRUpBRTrAACAAAEqAAEsAAHEAAByAAI8AAI6AAI-BSGjBRhNBReHAAAiBRgnAACOAAFeBSFnBSElBRzHBRmTAAA8BRoPAABSBRqbAABaBRsdAABeBRufAABgBRypBRxRAAFUAABQAABuBSDrBR2PAAFOBR4TAAE-BSCpBR7RAAFUBR9bAADSBR_dAADOBSBfAADIAABQAAFWAAE4AADWAAFeBSIDAABUAAIkBSLDAABUBTDjBTCnBTBpBSkHBSRNAAAiBSTPAABSBSVTAAA8BSjZBSibBSZRAAAGBShfBSgdBSflBSerAACAAAJKAAI0AADMAAJMAADQAACIBS2rBS1lBSoNAAB4BS0fBSrPAAFOBStTAAE-BSzZBSybBSxdAACAAADMAADQAACIAADqAAI0BTAfBS5NAACMBS_ZBS-bBS9PAAFiAAJKAADQAACIAADqAAJGAAJIAABwBYEjBWPXBUUDBTNFBTKZAACIBTMlAAByAADWBTrZBTQlAACSBTSNAAHsBTqbBTZHBTWnAACYBTYfAAEQAADKBTbnAACYBTpfBTodBTfPAAIIBThRAAIGBTjTAAIKBTlpAACaBTnrAACcAACUAAFkAADKAADUBUTlBTuNAAEuBUSnBUBHBTyfAADIBT0PAABSBT2TAAA8BT4bAADSBUApBT_rBT8RAAJiBT-dAADOAABQAAEKAAFSBURpBUQrBUFPAAJ6BUHRAAJiBUJTAAJ8BULbAADSBUNdAADOBUPfAADIAABQAAE4AAFWAAFeAADWBVSFBU3ZBUuHBUrbBUaTAAA0BUclAACSBUerAACcBUgNAAAABUiPAAAMBUkRAAAGBUmnAACYBUqfBUppAACaAACUAADKBUtnAACYAAFaBU0bBUxlAACSBUzTAAIiAAA6BU2nAACYAAFaBVLHBU6TAAA0BVKlBVJnBU-NAAAABVAPAAAMBVCbAADSBVEdAADOBVGfAADIBVIRAAAaAABQAAFeAADWBVRlBVQnBVPTAAHoAAA6AAFeAADWBV2ZBVhHBVebBVXlAACSBVZnAACYBVdfBVcNAAAiAAACAADKBVgnAACYAAFaBVzbBVklAACSBVmnAACYBVyfBVxNBVwdBVvPBVuRBVtTAABQAAA6AAHkAAAuAAFkAAACAADKBV1nAACYAAFaBV-HBV9lBV8nBV7NAAAiAAACAAFeAADWBWOlBWNnBWMpBWLrBWKNBWJRBWIPBWHTAACUAAA6AAAuAAAIAAACAAE4AAFWAAFeAADWBW3FBWSNAAAABWaTBWVHAAA0BWZDBWYlAAByAAJeAAAEBW2ZBW1bBWiDBWfPAAAMBWhnAAHEAAEEBW0HBWlPAAAMBWzfBWoRAAAGBWydBWxnBWwrBWvlBWupAACAAAD8AAJeAAD6AAEEAAAeAADuAAAEAAHOAACKBXvDBXaPBXNNBW8HAAAiBW-nAAIcBXMRBXBlAAEuBXLTBXKZBXJbBXIfBXHdAABQAAFkAADKAADUAADWAAEIAAEGBXZbBXQHAABSBXYZBXXfBXWdBXVlAAJ6AAJeAAAeAAHaAACKAAHcBXunBXdNAAIcBXtbBXsZBXrdBXqfBXplBXkRAAJiBXopBXnrAACAAAD6AAD4AAJeAADuAAAeAACKAAG2AAEEBXzHBXyPAABSAAAuBYDfBYCZBYBbBYAdBX_NBX-PBX9RBX8TAABQAAA6AAHkAAAuAAACAADMAADQAACIAADqBZsXBYlFBYINAAAABYkZBYLDAACIBYPTBYOHAAA0AAAEBYjbBYiHBYTPAAAMBYhnBYWRAAAGBYgdBYffBYepBYdrBYclAACAAAB4AAE-AACMAAEcAAE0AACOAAAEAAE6AAJ-BZXDBY8NBYpZAAHsBY7PBYsHAAAiBY6RBY5TBYwbAAH2BY4nBY3pBY2rBY1lAACUAADUAAE2AAFSAAFaAAE8AAFEAAFMBZWZBZVbBZIHBZBPAABSBZHnBZGdBZFfAAEQAAFKAAFmAACOBZUfBZTdBZSnBZRpBZQrBZPlAACAAAB4AACQAACMAACOAAIAAAICAAIEAAJ-BZbHBZaPAABSAAAuBZrNBZqRBZpPBZoTBZnnBZmpBZlrBZklAACUAAByAAEqAAEsAAHEAAA6AAAuAAHkAAACAABwBdxFBbuLBbNXBbAHBaTDBZ6jBZ1ZAACIBZ3fAADqBZ5nAAHEAAEOBZ8fAADqBZ-ZAACIBaAbAADQBaCdAADMBaSnBaFNAAACBaRlBaQpBaPrBaKPAAAuBaMRAAHkBaOTAAA6AABQAAEKAABuAADUAAEOBa_jBasZBapbBaYTAACqBaaNAACKBacPAACoBaeRAAG0BaglAACSBairAACcBaknAACYBaofBanpAACaAACUAADKBarnAACYAAFaBa-nBavNAACOBaxPAAFiBazRAAFcBa1TAAFgBa9lBa4bAADSBa6dAADOBa8fAADIAABQAADWAAFeAAEWBbMZBbHjBbGbBbFnAACYAABsAAAkBbLbBbKDAACIAAEWAAAkAAAWBbtjBboHBbnDBbSnAAHEBbUpAAEsBbWrAAEqBbYlAAByBbmZBblbBbkfBbdNAAACBbfRAAAIBbhPAAAuBbjTAAA6AACUAADKAADUAADWAABmBbsDBbrnAAHEAABsAABmAABwBdMXBcvjBb8DBb5HBb0ZAACIBb2fAADqBb4lAAByAADWBb7ZAACIAAAWBcqHBcVZBcAlAACSBcCnAACYBcUbBcTfBcSNBcHrAACcBcRRBcKpAACaBcQPBcPTBcOdAABQAABuAAISAAIWAAIUAAJuAADKAADUBcplBcYbAADSBconBcnNBccdAADOBcmRBclpBckrBcjPBciTAACUAAGYAAGWAAE2AABuAAGaAAI2AAFaAADWBcuZBctlAACSAABGAAAWBdLDBdIHBczfAADqBc1ZAACIBdHnBc4bAADQBdGNBdFPBdETBdDRBdClBdBrBdApAACUAAFWAAEKAADUAAFEAAEcAAFIAAIEAAEOBdKZAACIAAAWAAEWBdwjBdpHBdoDBdRnAAHEBdnZBdmbBdlfBdWpAAEsBdkdBdZrAAEqBdjPBdiTBdhRBdeNAABQBdglAAByAAJeAAD8AAECAAD6AABuAAEOAAFaAAFeAABmBdvDBduZBdtnAAHEAABsAAAWAABmAABwBflXBesLBePHBeOZBeBjBeAbBd5NAACKBd7TAACqBd9PAACoBd_lAACSAABEAAAgBeNDBeEfAAEQBeMbBeHTAAA6BeJNAAAEBeLPAACoAAEaAAAgAAEWAAGcBerZBeWjBeVbBeUrAACcAACEAAAgBeqfBepbBeodBebNAAAeBenrBeePAACoBegTAACqBemlBelnBekpAACAAACCAABsAABEAACEAAA2AAAgAAAmAAAWBe4jBezHBeyZBexlAACSAABEAAGcBe3ZBe2lAACSAABEAAAWBfkDBfTHBfSPBfRnBfQpBfPbBfOdBfNZBfCfAAEQBfMRBfLNBfKTBfJlBfIrAACUAAEKAABEAAEcAACyAAEYAAGcAAA2AAAgAACCAAGkAAEoBfjrBfifBfhZBfgdBffbBfenBfdpBfclAACAAABEAACCAABsAAAgAAA2AAAWAAAmAACEAAEWBgZLBgYjBgFHBgEDBgDnBgCpBftNAAAEBf_rBfwTAAA6BfyPAAFOBf-ZBf1RAAAIBf9fBf8bBf7dBf6lAACAAABEAAA2AAAgAAEYAAGcBgBPAAFiAAJOAACCAAGkAABmBgXrBgWnBgVpBgUlBgTfBgMNAAB4BgSZBgRbBgQdAACAAAAYAAAgAAAWAAAmAABEAACCAABsAACEAABwBhPjBhODBg9HBg8PBg7bBg6nBg5RBg4NBg3pBg2lBgtrBgmTAACUBgsZBgrdBgqfAACAAAD0AAA2AAGcBg1dBg0TBgzZBgyfAABQAAEKAAGcAAECAAA2AABEAACCAAAqAABCAAGkAAAgAAAwBhNrBhMfBhLZBhKbBhJdBhInBhHpBhGlAACAAABEAACCAABsAAA2AAAgAAAWAAAmAACEAABmAABwB0eVBsdBBpyLBjzXBiWFBhXDAABmBh7HBhijBhbNAAAqBhdTAAA4BhfPAAAwBhhlAABKAABMBhkTAAA4BhmNAAAqBhoPAAAwBhqRAABCBh6lBh5pBh4nBhvdAAA2BhxfAAAmBh3rBh0ZAAAWBh2bAAAgAABQAADYAADkAADiAABMBh9PAAAwBh_NAAAqBiBRAABCBiVlBiEjAABKBiUrBiTnBiSpBiJTAAHqBiLZAAGcBiNbAAAgBiPdAAA2BiRfAAGUAABQAADiAADkAADcAABMBiiHBiZNAAAsBifjBicZAAAWBielAABOAABMBihDAABmAAB0BjYjBi_NBimZAACKBi8TBi5PBiqbAAG2BisnAACOBi4RBivdAAAeBixfAADuBizpAACMBi1rAAE-Bi3lAAB4AACAAADmBi7lAAB4AADCBi-lAAB4AAHYBjXlBjCZAACSBjWnBjFTAAFgBjVpBjUrBjJPAAFOBjLDAABmBjNRAAFUBjPbAADSBjRdAADOBjTfAADIAABQAADYAADaAAHiAABMBjaDAABmBjyTBjxNBjwPBjvRBjgZAACKBjibAAG2BjkdAAAeBjmfAADuBjulBjtnBjspBjrrAACUAAEqAAEsAAHEAAByAAIqAAIsAAB0AAIoBndjBlSFBj7DBj4NAAACBj6nAAHEAAHiBkzHBkYpBkVnBkSrBkBNAACMBkDfAAAmBkFPAAFOBkHRAAFGBkJdAAA2BkLTAAE-BkRlBkOZAAAWBkQbAAAgAABQAABMBkUPAAFQAADcBkXNAACMAAHiBkcrBkbNAACQAAHeBkgnBkfRAAFcAADiBkyNBkxTBkkfAAAmBkmdAAAYBkwPBkvRBkqZAAAWBksbAAAgBkulAAB4AACAAADiAADcAADYAAHeBlFnBlCpBk3PAAFQBk5NAACMBk7RAAFUBlBrBlAlBk_fAAGUAAEQAABMAADcBlENAACOAAHeBlJpBlIPAAFQAADkBlRTBlQNBlPPBlOfAAEaAAEQAADkAAHeAADoBmWDBltNBlWHAAAEBlYlAAB4BlsTBlrPBlqRBldZAAGWBlfnAACOBlhdAAAcBljpAACMBllrAAE-BlnbAAI2BlpfAAI4AACAAADGAADCAAHYBmVnBmUlBlxZAAJkBmDHBl0TAAA6BmCpBl3dAABiBmBrBl6PAAFOBl8bAAAkBl-fAAAoBmARAAFUAABQAADYAAEUBmTrBmSpBmHPAAFOBmJTAAE-BmLRAAFUBmNbAAJ0BmPdAAJyBmRfAAJwAABQAAHeAAHgAABMAAHiBmuHBmhnBmaNAACOBmcPAAFiBmgpBmfdAABoAADMAADgBmtNBmkrAACQBmsPBmrRBmqTBmpdAAAYAADMAADYAADmAADcAAHiBnInBnFpBnCrBmzNAACMBm1PAAFOBnBfBnAlBm5TAAE-Bm_ZBm-bBm9dAACAAADMAADQAACIAABMAADqBnENAACMAAHgBnHTAAFgAADaBncTBnbfBnaNBnZRBnYPBnPpAACMBnRrAAE-BnXZBnWbBnVdAABQAADMAADQAACIAADkAADmAAHiAAC6AADoBoTFBngZAAGcBoCNBn5HBnkdAAAYBn4RBnnDAAACBnpfAAAmBn3lBnsbAAAgBn2TBn1PBn0nBnzpBnyrAACUAACcAACaAACYAACgAACeAACSAACWBoBRBn8DAAACBoATBn_fAAEYAAEQAAIyAACWBoSlBoHHBoGdAAA2AAHuBoRrBoQpBoPPBoMfAAEaBoODAAAuAAEQAACgAACaAAHgAABMBpbDBo2ZBoXHAAAWBojNBoaRAAGaBoilBohrBogpBofdAAAcAAIuAADiAADeAADGBolRAAGaBo1lBo0rBozpBoynBoxdBowbBotPAAGWBovfAACAAAHyAAHwAAHuAADmAADiAADeAABMBpKNBo5HAAAEBpJRBpITBpHPBo-dAAAcBpGlBpFrBpEnBpDpAACUAACaAACYAAIwAACSAACgAAIyAACWBpalBpPHBpOdAABiAAHuBpZrBpYpBpXnBpWRBpVdAAJsAAHuAACWAACYAACaAAHgAABMBpfHBpeZAAAWAACIBpxZBpwlBpvNBpuRBptPBpsTBprfBpqbBppdAABQAADMAADQAADqAAIoAAIsAAIqAAB0AAByAACIBqwXBqVFBqUjBp3DAABmBqRHBp6lAABKBp8nAAB8Bp-rAAB-BqApAAB6BqQTBqPNBqOPBqFfAAAmBqNRBqIZAAAWBqKbAAAgBqMdAAAYAACAAADGAADCAABMAADEBqTlAABKAAIgAAB2BqvjBqYDAABmBqcHBqblAABOAACGBqulBqtnBqspBqrrBqiZAACSBqqNBqpRBqoPBqnTAACUAAA6AAAuAAAIAAACAAGoAAGqAAG-AACGAAB2BrYFBrXjBq0ZAAGcBrWlBq3bAAAgBrBfBq6HAAAmBrATBq_NBq-PAAEaAACoAACKAACqBrVrBrUnBrFDAAByBrTHBrIdAAA2BrSNBrRTBrQPBrPRBrOpAACUAACiAABqAACoAACqAAAeAAEQAACkAACmAACsAAB2BscjBsHDBruZBrdlAAJkBrfHAAAWBrtTBrsRBrrNBrqPBrpbBrodBrnfAABQAAHUAAHSAAHWAADCAABMAADGAAHYBr0bBrxHAAAkBrzlAAJ0AACsBsGlBsFnBsErBsDpBr6dAAJyBsCPBsBTBsANBr_RAACUAABqAAAeAACqAACoAACiAACmAACkAACsBsLHBsKbAAAkAADQBsbfBsaZBsZlBsYbBsXdBsWpBsVrBsUnAACAAAG-AAGoAAGqAADMAADQAACGAACIAADqAAB2BxTFBvaXBu5LBuuHBtHDBsujBslNAAACBsnPAAAuBspRAAHkBsrTAAA6BstlAAByAABMBswNAAACBsyPAAAuBs0RAAHkBs2TAAA6BtGnBs5fAAC6BtFlBtEpBtDrBs-ZAACIBtAbAADQBtCdAADMAABQAADYAADiAABMAADkButjBt4NBtnTBtMZAACKBtgPBtdRBtQbAAG0BtSdAAAeBtUnAACOBtWfAADuBtYpAACMBtarAACQBtclAAB4AACABtfpAACMAADiBtkRBtjnAACOAADkBtmlAAB4AADCBtxPBtuRBtrZAACKBttnAACOAADoBtwrAACQAADYBt1RBt0nAACOAADkBt3lAAB4AADCBuQTBuDPBt8ZAACoBuARBt_nAAFcAAHiBuCpAAFQAADiBuJRBuGZAAG6BuInAAFcAADkBuPlBuMZAACSBuOnAAFgAADkAABMBuYPBuVRBuUnAAFcAADoBuXpAAFQAADiBucRBubnAAFcAADkBuslBurnBuqrBuhZAACSBuppBukbAADSBumdAADOBuofAADIAABQAADiAADYAADkAABMAAEWBu4NBu1jBu0PBuznAACOAABsAABSBu3DAAACAAEWAAAiBvZDBvYjBvVHBu-lAAByBvAnAAHEBvCrAAEqBvUPBvTTBvGfAADqBvIpAAEsBvSNBvRRBvMZAACIBvObAADQBvQdAADMAACAAADGAABMAADEAADCBvXlAAByAABGAAB2AABUBw2LBwZjBvmDBvjHBvgNAAACBvinAAHEAAHiBvlNAAACAAAiBwANBvpnAACOBv_HBvsrAACQBvulAAB4Bv-TBvxpAACMBv9ZBv8PBv7RBv6bBv5dBv4fAABQAAH-AAH6AAH8AADGAADCAAGgAADEAABsBwYHBwXnBwEPAAFiBwGRAAFcBwWZBwVlBwUpBwTrBwMTAAE-BwSbBwRdBwQfAACAAAH4AAH0AAH2AADcAADiAABMAAHsAAHiAAAiBw1DBwyHBwdNAAACBwfRAAHkBwxlBwwZBwvpBwkPAAAuBwunBwtrBwsdBwrbBwqfAACAAAHyAAHwAAHuAADcAADkAADiAACWAABMBw0NAAACAAAiAAEWBxSjBxRDBxOHBw7lAAByBw9nAAHEBxNZBxMTBxLNBxKPBxJRBxIbBxHdBxGfAABQAAD2AAHSAAHMAADGAADCAABMAADEAACkBxQlAAByAABGAABUAAB2ByvLByEXBxpHBxkjBxjNBxiPBxfTBxcZAACKBxenAACOAAGkBxhnAACOAADoAAAMAAAABxoDBxnNAAAEAAAAAAEWByDTByCNBxxjBxwPBxvnAACOAABsAAAMByBPByARBx1ZAACKBx_rBx4bAAG2Bx-lBx9nBx8pAACUAACCAABsAABEAACEAAAaAAAMAAAAAAA0ByWjByPHByKDByJNAAAEAAAAByOnByNNAACOAAAAAAGkByVrByUnByTNAACOAAAAAABsAACEByuDBybHByaNAAAEAAAABytrByslByrTByqNBypZByoPBynRBymnBylpAACUAACCAABsAAAaAAAMAAImAAAAAAA0AABEAACEAAEWBznXBzmjBzRHBzQDBzPlBzOnBzNpBy4ZAACSBzGrBy7fAADIBy9bAADSBzFNBzEPBzDRBzCTAACUAAIiAAAaAAAMAAAABzMPBzLRBzKdAADOAAEgAAAaAAAMAACCAAGkAABEAABUBzllBzkrBzjnBzipBzXZAACSBzhDBzgTBzfNBzePBzdRAACUAAAGAAAMAAAAAAA0AABUAACCAABsAACEAABEAAB2B0djB0cDB0LHB0KnB0JbB0IPB0HRB0GNB0FdB0EZBz7TBz0fAABQBz6lBz5pBz4rAACUAADwAACCAABEB0DpB0CfB0BlB0ArAACAAADYAABEAAD0AACCAAGmAABWAAAAAAAaAAAMAABYAAGkB0brB0aTB0ZNB0YPB0XRB0WlB0VnB0UpAACUAACCAABsAABEAAAaAAAMAAAAAAA0AACEAABUAAB2B54LB3hFB2MXB1LZB0ujB0lPAACoB0rHB0oTAAHQB0qnAACYAADkB0tlAACSAADCB0wDAACIB0yPAACoB1KBB03TB02bAACqAAF-B1JbB06RAAG0B08NAACKB1IlB1HrB1GnB1FpB1EfB1DdAACAAAASAAF8AADiAADkAADYAABMAAF-AAEWB1tHB1QDB1PPAAAuAAAQB1WjB1VPB1UnAAFiAAFeAAAQB1slB1rPB1abAAG2B1qnB1ppB1efAADuB1orB1hdAAG4B1nRB1mTB1lNAACUAAAOAAGAAAAKAAEKAAFWAAFaAAAQAADWB2LBB2KPB2JTB2INB11jB10nAACOAAFeB13bAAG2B2HRB16DAAACB18dAAAeB1-fAADuB2GnB2FrB2ElB2DpAACUAABuAADUAAEKAAEOAAAKAAAOAAFoAAAQAAAWB3gjB2pnB2QDAAHEB2SNAACOB2oBB2VPAAFiB2nrB2YTAAE-B2mlB2lpB2cRAAFUB2kZB2jfB2ibB2hdAACAAAASAAF-AAF8AAAKAAEUAABMAADcAABmB3FHB2uDB2tNAAACAAHiB3EZB3DTB2yrAAE-B3CPB21pAAFQB3BNB24lAAB4B3ARB2_bB2-fB29dAABQAABuAADKAADUAADGAAHeAADcAADoAAFeB3fBB3KlB3JNAAB4AAHiB3ePB3dTB3cNB3PpAACMB3bZB3aRB3TDAAACB3ZfB3YbB3XdAABQAABuAADUAADKAADGAADWAABMAADEAADCAABsAABwB5XBB4iXB4FZB3qjB3nPAACoB3pnAACYAADkB3sPAACoB4EDB3xTB3wbAACqAAF-B3zRAAG6B4DnB4CpB4BrB4AbB35NAACKB3_lB3-fB39dAACAAAASAAF8AABMAAF6AADYAADgAADkAAIsB4hPB4gnB4JjAAFiB4fDB4aTB4ZRB4YNB4PbAAG2B4RHAAAEB4XpB4WrB4VlAACUAADUAAE2AAFSAAAOAAAKB4eHB4dNAAAEAAAOAAFoAAIkAAFeAAAQB5WjB49nB4mPAAFiB48DB47pB46rB4rNAACMB45lB4uTAAE-B44ZB4xRAAFUB43bB42dB41fAACAAAF8AAASAAF6AAAOAABMAADcAADgAAC2B5VDB5UTB5TPB5SRB5RNB5ErAAE-B5GpAACMB5IHAAAEB5QZB5PbB5OfB5NdAABQAABuAAEKAAE2AAE4AAHiAADmAADkAADoAAJIAABwB5lXB5eHB5dPB5cZAACoAAGcAAAMB5kTB5jPB5iZAACoAAAWAAAMAAA0B53jB5uHB5tDB5snB5rPAAFiAAAMAAGkAABmB52DB51rB50nB5zTAAE-AAA0AABsAACEAABmAABwB7-XB79jB68FB6BDB5-ZAACIB6AlAAByAADWB67BB6cZB6FlAACSB6HnAACYB6bTB6aPB6ZNB6YbB6XRB6WfB6VHB6QrAACcB6SdAABQB6UpAACaAABuAAIgAADKAADGAADUAABMAADCAADEB66lB65nB6urB6tpB6sPB6rRB6mTB6lNAACUAAAOB6qHB6pbAADSAAGCAAA6AAAKAAAQAAFWB64RB63TB62PB61NB60bAADSAAE2AAAOAAAQAADYAAAKAAFeAADWAABUB7sBB7TZB7AlAACSB7SDB7DnAACYB7RPB7QTB7PRB7ObB7NfB7MNB7LdAABQAAFkAABMAADKAADUAADGAADEAADCAACGB7rDB7qlB7pnB7opB7jrB7afAADIB7iPB7hRB7gTB7fNAACUAAAOAAGAAAAKAAAQB7nHB7mfAADIAAEKAAE4AAFWAAFeAADWAAFqB70HB7zDB7ynB7xZAACYAAGcAAGkAABUB78DB77rB76lB75ZAACSAAAWAABEAACEAABUAAB2AABA"⟩

def fixedEdgeWeights : List (List Nat) := [[65, 66, 80], [129, 130, 144, 160], [68], [132], [257, 258, 272, 288], [260]]


end FiniteTopology.R865TenTargetReplay.SplitMixed037_094
