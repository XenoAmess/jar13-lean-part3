module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed012_073
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 3, 3, 7, 63, 63, 63]

def facets : List Nat := [65, 66, 68, 132, 136, 145, 146, 161, 162, 260, 264, 273, 274, 289, 290, 516, 520, 529, 530, 545, 546]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨99, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨110, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨2600, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨141, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨2696, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2565, ⟨[(6,0), (6,2), (8,0), (8,2)], [65]⟩⟩,
  .edge ⟨2630, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨3216, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8806, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨9264, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9360, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8709, ⟨[(6,0), (6,2), (8,0), (8,2)], [65]⟩⟩,
  .edge ⟨139848, ⟨[(4,0), (4,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨140368, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨172544, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨78, ⟨[(6,1), (6,2), (7,1), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨4680, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨4614, ⟨[(6,1), (6,2), (8,1), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨166400, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨168448, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨559616, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨4645, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨17029, ⟨[(5,0), (5,1), (6,0), (6,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨5168, ⟨[(4,0), (4,1), (7,0), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨561696, ⟨[(4,0), (4,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨5200, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨573952, ⟨[(5,0), (5,1), (8,1), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨557096, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨557320, ⟨[(5,0), (5,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨294952, ⟨[(4,0), (4,1), (7,0), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2125, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65]⟩⟩,
  .edge ⟨8461, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [65]⟩⟩,
  .edge ⟨163912, ⟨[(4,0), (4,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨294984, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨5392, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨135171, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨295176, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1081608, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨270, ⟨[(6,1), (6,2), (7,1), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨135437, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65]⟩⟩,
  .edge ⟨45, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨98328, ⟨[(7,2), (7,3), (9,2), (9,3)], [132]⟩⟩,
  .edge ⟨199680, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨2115, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨592896, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨8451, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨291, ⟨[(6,0), (6,1), (7,0), (7,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨164107, ⟨[(6,0), (6,1), (7,1), (7,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨103496, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨103688, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨115784, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨115976, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨1996800, ⟨[(8,4,0), (8,4,1), (8,5,0), (8,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [273]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨163845, ⟨[(6,0), (6,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨196656, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨17488, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨264710, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨8744, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨17000, ⟨[(4,0), (4,1), (7,0), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8840, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨8968, ⟨[(5,0), (5,1), (7,1), (7,2), (8,0), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨262179, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨264195, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1056771, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨8779, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1048707, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨195, ⟨[(6,0), (6,1), (7,0), (7,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1572867, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨557131, ⟨[(6,0), (6,1), (7,1), (7,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨557192, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1572941, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [65]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1605704, ⟨[(5,0), (5,1), (7,1), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨557061, ⟨[(6,0), (6,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨565760, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨99840, ⟨[(8,2), (8,3), (9,2), (9,3)], [260]⟩⟩,
  .edge ⟨1560, ⟨[(7,2), (7,3), (8,2), (8,3)], [132]⟩⟩,
  .edge ⟨200976, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨196688, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨205824, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨201728, ⟨[(4,0), (4,1), (8,1), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨297472, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1088000, ⟨[(4,0), (4,1), (8,0), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨6147, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨1966560, ⟨[(7,4,0), (7,4,1), (7,5,0), (7,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [145]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨31200, ⟨[(7,4,0), (7,4,1), (7,5,0), (7,5,1), (8,4,0), (8,4,1), (8,5,0), (8,5,1)], [145]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨196752, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨16902, ⟨[(6,1), (6,2), (8,1), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨401926, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨410117, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨459024, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨460294, ⟨[(4,0), (4,1), (6,1), (6,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨198149, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨393219, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨395029, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨1685, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨1589, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨394902, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (8,2), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1814, ⟨[(6,1), (6,2), (7,1), (7,3), (8,2), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨263734, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (8,2), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨135685, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨330752, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨425990, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨98582, ⟨[(6,1), (6,2), (7,1), (7,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨180739, ⟨[(6,0), (6,1), (8,1), (8,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨196883, ⟨[(6,0), (6,1), (7,1), (7,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨589872, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨327728, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨589968, ⟨[(7,0), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨591952, ⟨[(4,0), (4,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨329872, ⟨[(4,0), (4,1), (7,0), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨327760, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨165424, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨165520, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨165651, ⟨[(6,0), (6,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1081350, ⟨[(6,1), (6,2), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨107152, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨294918, ⟨[(6,1), (6,2), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1081477, ⟨[(5,0), (5,1), (6,0), (6,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨1098240, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨558736, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨16515, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨311808, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨98453, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨303619, ⟨[(6,0), (6,1), (8,0), (8,2), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨296595, ⟨[(6,0), (6,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨327827, ⟨[(6,0), (6,1), (7,0), (7,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1083152, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨524547, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1114384, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨17680, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨115472, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨327952, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨296720, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨107056, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨558640, ⟨[(7,0), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨98357, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1114163, ⟨[(6,0), (6,1), (7,0), (7,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1082931, ⟨[(6,0), (6,1), (7,0), (7,3), (8,2), (8,3), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨17459, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨115251, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨561667, ⟨[(6,0), (6,1), (8,1), (8,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨103059, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,2), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨4131, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨5267, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨299520, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨1085952, ⟨[(8,1), (8,2), (9,1), (9,2)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨103184, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨3120, ⟨[(7,0), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨101008, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨100912, ⟨[(7,0), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1083907, ⟨[(6,0), (6,1), (8,0), (8,2), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨101139, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨3347, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨98390, ⟨[(6,1), (6,2), (7,1), (7,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1622, ⟨[(6,1), (6,2), (7,1), (7,3), (8,2), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨107091, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨115280, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨589907, ⟨[(6,0), (6,1), (7,1), (7,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨296528, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9299, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨558675, ⟨[(6,0), (6,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨107280, ⟨[(5,0), (5,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨590096, ⟨[(5,0), (5,1), (7,1), (7,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨9488, ⟨[(5,0), (5,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨558864, ⟨[(5,0), (5,1), (7,1), (7,3), (8,2), (8,3), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1114192, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1082960, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨100944, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨3152, ⟨[(4,0), (4,1), (7,1), (7,3), (8,0), (8,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨196637, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨557158, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨200734, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨294949, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨3101, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨7198, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨9245, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨136221, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨135310, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨144414, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨5150, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨458782, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨265246, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨402462, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (8,0), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨262190, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨393358, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨17438, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨393485, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [65]⟩⟩,
  .edge ⟨410653, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨18435, ⟨[(6,0), (6,1), (8,0), (8,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1179651, ⟨[(6,0), (6,1), (9,0), (9,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨199192, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨332800, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨103461, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨24579, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨540675, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨213531, ⟨[(6,0), (6,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨205336, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨475672, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨1087493, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨101381, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨111654, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨103430, ⟨[(6,1), (6,2), (8,1), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1121280, ⟨[(4,0), (4,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨102454, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨594947, ⟨[(6,0), (6,1), (8,1), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1119232, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨103563, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1086488, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨562203, ⟨[(6,0), (6,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨300056, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨1131520, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨599040, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨107656, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨115755, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨107560, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1081387, ⟨[(6,0), (6,1), (7,0), (7,2), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨107595, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1081416, ⟨[(7,1), (7,2), (9,1), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨345088, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 272, 288]⟩⟩,
  .edge ⟨336899, ⟨[(6,0), (6,1), (8,0), (8,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨295051, ⟨[(6,0), (6,1), (7,0), (7,2), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1131032, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨17160, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨598552, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨1115912, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨591496, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨336411, ⟨[(6,0), (6,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨329480, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨329355, ⟨[(6,0), (6,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨344600, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨329288, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨16939, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1115691, ⟨[(6,0), (6,1), (7,0), (7,2), (8,2), (8,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨591400, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1115720, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨591435, ⟨[(6,0), (6,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨16968, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨16526, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨573446, ⟨[(5,0), (5,1), (6,1), (6,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨115718, ⟨[(6,1), (6,2), (8,1), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨214019, ⟨[(6,0), (6,1), (8,1), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨541189, ⟨[(5,0), (5,1), (6,0), (6,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨131139, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨595998, ⟨[(4,0), (4,1), (6,1), (6,2), (7,2), (7,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨327710, ⟨[(6,1), (6,2), (7,2), (7,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1114142, ⟨[(6,1), (6,2), (7,2), (7,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨4142, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨566296, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨560152, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨1098776, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨1084443, ⟨[(6,0), (6,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨101512, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨101643, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1117187, ⟨[(6,0), (6,1), (8,0), (8,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨101416, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1089541, ⟨[(5,0), (5,1), (6,0), (6,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨107525, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨589853, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨591365, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [65]⟩⟩,
  .edge ⟨1048718, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨592408, ⟨[(7,2), (7,3), (8,0), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨1115654, ⟨[(6,1), (6,2), (8,2), (8,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨198280, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1116699, ⟨[(6,0), (6,1), (7,2), (7,3), (8,0), (8,2), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨101446, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1574485, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨100437, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨526101, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,3), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨591622, ⟨[(5,0), (5,1), (6,1), (6,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨296965, ⟨[(4,0), (4,1), (6,0), (6,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨198214, ⟨[(4,0), (4,1), (6,1), (6,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨1115749, ⟨[(4,0), (4,1), (6,0), (6,2), (8,2), (8,3), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨166936, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨329222, ⟨[(6,1), (6,2), (8,2), (8,3), (9,1), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨167942, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨329253, ⟨[(4,0), (4,1), (6,0), (6,2), (8,2), (8,3), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨163910, ⟨[(4,0), (4,1), (6,1), (6,2), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨4872, ⟨[(7,1), (7,2), (8,1), (8,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨2827, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨201240, ⟨[(4,0), (4,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [132]⟩⟩,
  .edge ⟨107622, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨786435, ⟨[(6,0), (6,1), (9,0), (9,1)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨332312, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨329757, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨115813, ⟨[(4,0), (4,1), (6,0), (6,2), (8,1), (8,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1118744, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [132]⟩⟩,
  .edge ⟨102992, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨312344, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [132]⟩⟩,
  .edge ⟨304155, ⟨[(6,0), (6,1), (7,2), (7,3), (8,0), (8,3), (9,1), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨163976, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨173080, ⟨[(7,2), (7,3), (8,0), (8,3), (9,0), (9,2)], [132]⟩⟩,
  .edge ⟨181275, ⟨[(6,0), (6,1), (7,2), (7,3), (8,1), (8,3), (9,0), (9,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨198411, ⟨[(6,0), (6,1), (7,1), (7,2), (8,2), (8,3), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨198184, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨163880, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 130, 144, 160]⟩⟩,
  .edge ⟨1120285, ⟨[(4,0), (4,1), (6,0), (6,2), (7,2), (7,3), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨4747, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,2)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨594459, ⟨[(6,0), (6,1), (7,2), (7,3), (8,1), (8,2), (9,0), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩,
  .edge ⟨104725, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,3), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨104598, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,3), (9,2), (9,3)], [17, 34, 130, 144, 258, 272, 514, 528]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "BGifAcnTAHiHAChJAAGhAABSAAIVAACWABYDAAhBAAQFAANjAABqAAPXAAAKAABUAAWjAATlAAC4AAVZAAAmAAF-AAanAAZXAAAoAABUAAgXAAdlAAB8AAfZAACkAACeAABUAAnFAAklAADoAAmZAAAiAAF-ABBZAAqjAAAmAAunAAtXAAAoAABUAAwlAAEgABAXAAzpAACiAA_bAA-dAA3RAAB4AA5LAAAEAA7NAAAgAA9PAAAIAACmAAGkAACcAABUABXjABEXAAAkABWlABVnABUpABJNAABAABLRAAA4ABNLAAA2ABPdAAA0ABRPAACKABTbAAAcAACoAAGUAABYAADIAACeACQBABfFABcjAABqABeXAAAKAABUAB5ZABijAAAmABmnABlXAAAoAABUABolAAEgAB4XABrpAACiAB3bAB2dABvRAAB4ABxLAAAEABzNAAAgAB1PAAAIAACmAAGkAACcAABUACPjAB8XAAAkACOlACNnACMpACBNAABAACDRAAA4ACFLAAA2ACHdAAA0ACJPAACKACLbAAAcAACoAAGUAABYAADIAACeACcjACZnACUXAAAkACYlACXNAABAAABWAAB8ACbXAAAkAABYACglACfZAAEgAABGAAC4AFDDADMBACvFACmjAABqACoLAABQACuhACrVAACUACtXAAAKAAEmAABsAC_NACyjAABAAC6hAC1VAACUAC3LAAAAAC5XAABWAAEmAC8nAACIAC-LAAAAAABsADHhADCVAACUADGXADFZAACkAAAyAAFQADLlADKjAAC4AACaAADcAEEhADPVAACUADrNADSFAAAeADoLADlRADWnAAA2ADYjAABAADalAAA6ADcdAAB0ADebAAByADgZAAAgADiXAAAEADkpAABKAABoADnbAAByAAFGADqZAAAgAAAuAEDZADuFAAAiAECXAD_bADynAAAoAD0RAAB4AD2jAAAcAD4lAACgAD6pAACiAD8LAAAEAD-PAAAIAACmAEBRAAIqAAFGAAFQAAAyAEmNAEHFAAAeAEJjAABAAEjRAEMnAAA4AEOlAABCAEeVAEdLAESdAAB0AEcPAEVbAAByAEXZAAAgAEZXAAAEAEbpAABKAABoAACqAABsAEiXAEhLAAAEAABsAABUAEllAABCAACyAFClAFBjAEqFAADKAE-nAEtXAAAkAEvRAAA4AE9VAEyLAAA2AE8pAE1ZAAAmAE3dAAA0AE5PAACKAE7bAAAcAACoAAEAAAFQAFAXAAAkAADYAACaAADcAHBBAF-hAFHVAACUAFNFAFKLAABQAFMXAAAKAAEmAFnNAFkLAFhRAFSnAAA2AFUjAABAAFWlAAA6AFYdAAB0AFabAAByAFcZAAAgAFeXAAAEAFgpAABKAABoAFjbAAByAAFGAFmZAAAgAAAuAF9XAF8ZAF5bAFsnAAAoAFuRAAB4AFwjAAAcAFylAACgAF0pAACiAF2LAAAEAF4PAAAIAACmAF7RAAIqAAFGAAAyAAFQAGcjAGBFAABqAGDNAABAAGZnAGYlAGHXAAAkAGJRAAA4AGXVAGMLAAA2AGWpAGPZAAAmAGRdAAA0AGTPAACKAGVbAAAcAACoAAEAAAFQAADcAGbXAAAkAADYAGgnAGfLAAA2AABsAG6VAGllAGkLAAA6AABsAG5RAG4LAG3NAGqFAABQAGsdAAB0AG2PAGvbAAByAGxZAAAgAGzXAAAEAG1pAABKAABoAACqAACaAABsAACyAHAXAG_RAG-LAAAEAABsAAFEAABUAHThAHEVAACUAHONAHLLAHIdAAB0AHKnAAA2AAGEAHNZAAAgAAAuAHSXAHRLAAAEAAAAAABWAHdjAHanAHXLAAA2AHZNAABAAAAAAHcNAABAAAE6AHhlAHgNAABCAACaAAC4AQwFAL3BAIuDAIJhAHoVAACUAH8JAHrXAAAKAHtjAABqAHvnAACQAHxLAAEOAHzpAADkAH1lAADoAH3PAAD0AH5RAADMAH7NAAEyAACmAH-XAAAKAIAZAAAiAICdAACsAIEbAAAWAIINAIHLAAAAAAASAAAyAILlAADoAIfJAIcVAIPnAACQAIRjAABqAITpAADkAIVLAAC-AIXNAAE0AIZPAAC8AIbRAADCAACmAIeZAAAiAAF-AIhjAABqAIjnAACQAIrVAImpAADkAIqNAIpLAAAAAABsAACaAItXAAAKAABUAKyJAJvhAIyVAACUAI0XAAAKAI2jAABqAI4nAACQAJIlAI7LAADUAI9RAAEGAI_NAADcAJBPAAD0AJDZAAEgAJFbAAAWAJHdAADyAACoAJYpAJLbAAAWAJNPAADqAJPZAAEiAJRdAADsAJTLAAEOAJVNAAFKAJXRAAEAAACoAJabAAAWAJkZAJdLAAAqAJfNAAI8AJhPAAD0AJjRAAEkAACmAJudAJnPAAAsAJpLAAEOAJrNAAE4AJtRAAEEAACmAABoAKpVAJynAACQAJ0jAABqAJ2XAAAKAKGpAJ5ZAAEiAJ7bAAAWAJ9dAADsAJ_PAAC8AKBLAAC-AKDNAAFMAKFRAAD8AACoAKILAAC-AKWlAKLRAAEIAKNNAAE8AKPPAAC8AKRZAAEgAKTbAAAWAKVdAADyAACoAKYPAAC8AKgRAKbbAAAWAKdZAABEAKfdAAECAABoAKoNAKjZAAAyAKlbAAAWAKndAABuAABoAACmAKrXAAAKAKvZAKujAAAmAABUAKxjAABqAABUALWhAK1VAACUAK3XAAAKAK9ZAK6bAAAWAK8LAAAqAAASAK_bAAAWALFdALELALDPAAAsAAAOAAASALVLALUNALTRALSPALLjAABqALNlAAFYALPnAACQALRpAADqAABoAAAOAABEAAAyAAASALYjAABqAL0VALbnAACQALhlALeXAAAKALgLAAFYAABsALzRALyLALxPALmpAADqALwNALpXAAAKALrZAAAqALtbAAAWALvdAAAsAABoAACaAACqAABsAACyAL2XAAAKAABUAO1DANQhAMxJAL8VAACUAL-NAAEyAMAlAADoAMCZAAAiAMQnAMFdAAA0AMHRAADMAMJLAADSAMLPAADWAMNXAAAoAMPbAACSAACoAMSRAADMAMejAMVLAABsAMXPAACqAMZdAACsAMbXAAAkAMdbAAAcAACoAMgpAADkAMoLAMjXAAEqAMlbAAEKAMndAACsAABoAMwPAMrXAAEoAMtbAADmAMvdAACsAABoAACmAMzVAACUAM1ZAAAiAM7XAM4lAABwAM6NAAAMAAAyAM9dAACsANPNANOLANBbAAAQANNRANMPANFjAAIoANHlAADoANJnAAFUANLpAADkAABoAAAOAABEAAAuAAAyAOMJAOHVANUlAADoANWNAAE0ANYZAAAiANmnANbdAAA0ANdRAADCANfLAAEMANhPAADuANjXAAAoANlbAACSAACoANoRAADCAN0jANrLAADeANtPAADgANvdAACsANxXAAAkANzbAAAcAACoAN2pAADkAN-LAN5XAAEmAN7bAAASAN9dAACsAABoAOGPAOBXAAAOAODbAAAUAOFdAACsAABoAACmAOJZAAAiAOLlAADoAAF-AOOlAADoAOyVAOZjAOWnAOTZAAAiAOVNAAIoAADcAOYNAAIoAADcAOfnAOeNAOdLAAFUAABsAACaAOxRAOwNAOvLAOuPAOlpAADkAOnXAAAMAOpZAAAiAOrbAAAQAOtdAACsAABoAACqAABsAACaAACyAO0ZAAAiAAF-APhJAPGhAO5VAACUAO_XAO8nAAAoAO-lAACgAAIyAPFlAPCRAAEGAPENAADcAABWAAB8APUVAPPXAPKnAAAoAPMjAAAkAPOlAACgAAC4APTZAPSNAAAyAABWAACkAPcXAPXjAAAkAPbZAPalAACgAAC4AABGAPgZAPflAAEgAAB8AACkAQDhAPkVAACUAP8XAPxZAPubAPpnAAAoAPrjAAAcAPtlAACgAAC4APwpAACiAAB-AP1bAP0jAAAcAABGAP7LAP6dAP5jAAAkAABGAAGCAAASAQCZAQBdAQAlAADyAAB8AAF4AACkAQjVAQWjAQNnAQIXAAAkAQMlAQLZAAAmAACkAAB8AQVlAQUpAQRXAAAkAQTdAADsAAF4AACGAAIyAQilAQbnAQaZAAEgAABGAQhpAQgNAQfZAAEgAABGAACaAACGAAC4AQrXAQmjAAAkAQqZAQplAACgAAC4AABGAQvlAQuZAAEgAACkAAB8AY4JAT1hAQ0VAACUATSDASnBARIXAQ5lAAB8AQ7NAABWAQ9RAAEuAQ_pAAEsARBnAAAoARDjAAAkARFLAAEqARHPAAEoAACmARYjARLRAADQARNNAACaARPLAABsARRPAACqARTZAAAmARVdAADOARXbAAAcAACoARonARbLAADSARdRAAD-ARfdAAA0ARhNAAE6ARjPAADWARlZAAEYARnbAACSAACoAR4lARrLAAB6ARtbAAD2ARvNAADcARxPAAD6ARzRAAEGAR1ZAAEgAR3dAADyAACoASIpAR7bAAB-AR9LAAEQAR_NAAFKASBPAACCASDRAAEAASFZAAEiASHdAADsAACoASSbASLRAABaASNNAAE2ASPLAAEKASRPAADmAACmAScZASVLAAEcASXNAAI8ASZPAAEaASbRAAEkAACmASmdASfLAAEWAShNAAE4ASjPAADwASlRAAEEAACmAABoATFRAS0XASrlAACgAStnAAAoASvjAAAkASxpAAEAASzNAAFOAACMATENAS3ZAAEkAS5lAADcAS7bAAFCAS9dAAEEAS_jAACaATBnAAFEATDpAAEAAABoAAA8ATLXATIjAAAkATKlAACgAAF0ATRNATOjAACaATQlAADcAAF0AAA8ATsBATrNATWlAADcATYjAACaATqPATbnAADWATpRATeZAAEkAToLAThXAAEoATjbAADmATldAAEEATnpAAEAAABoAAFuAABMAAFwAAAeAT0NATzRATwlAADcATyjAACaAAC4AABMAAAeAW5VAWQDAVtBAUOXAT7ZAACkAT9NAABWAT_RAAEwAUBlAAB8AUDdAAF4AUFpAAEsAUHLAAEmAUJPAAAOAULjAAAkAUNnAAAoAACmAUenAURLAAEMAUTRAAD-AUVdAAA0AUXNAAFAAUZPAADuAUbZAAEYAUdbAACSAACoAUujAUhZAAAmAUjbAAAcAUldAADOAUnLAADeAUpNAAHkAUrPAADgAUtRAADiAACoAU8bAUxLAAASAUzRAABaAU1NAAE-AU3PAAAUAU5lAAD2AU7pAAB-AACmAVKZAU_LAAAuAVBNAAAyAVDPAAEeAVFRAABEAVHlAAEgAVJpAAEiAACmAVYdAVNLAAEUAVPNAABuAVRPAADwAVTRAAECAVVlAADyAVXpAADsAACmAVilAVbLAAB6AVdNAAE8AVfPAAD4AVhRAAEIAACoAVspAVlLAAESAVnNAAFMAVpPAACCAVrRAAD8AACoAABoAWHRAVwZAABEAVynAAFIAWCNAV1XAAFQAV3bAAFGAV5dAABuAV7lAAEIAV9pAAD8AWBjAWALAADeAABQAABoAWGXAWFLAAEmAABQAAA8AWPLAWKXAAEmAWMZAAAuAWObAAASAAA-AABQAWwBAWrLAWUZAAAuAWoPAWXnAADuAWZXAAAOAWbbAAASAWnNAWedAABuAWgjAADeAWmRAWjlAAEIAWlpAAD8AABoAABMAAAeAWqjAADeAAFiAWvNAWuZAAAyAAHsAAACAW4LAWzXAAEmAW3NAW2ZAAAuAACkAAAeAABQAX7DAXIBAXBXAW-ZAACkAXAlAAB8AAF-AXHjAXEZAAAmAXGlAAC4AADIAABUAXiXAXfZAXMjAAAkAXOlAACgAXQnAAAoAXSpAACiAXebAXddAXcLAXbNAXaPAXZRAACoAAF0AAAGAACMAABQAAGkAACcAXhjAAAkAACeAXmZAXljAAAmAABUAX6jAX5pAX4lAX3nAXsdAAA0AXubAAAcAX2LAX1NAX0PAXzRAACmAAA-AAAGAAA8AABQAABYAADIAAGUAABUAYrBAYUZAX_lAAEgAYTXAYCjAAAkAYEpAACiAYGnAAAoAYSPAYRbAYQdAYPLAYONAYNRAACoAABMAAAeAAFuAAGkAACcAAFwAADIAYqjAYXXAAAkAYplAYopAYbdAADsAYdbAAAcAYnnAYmLAYlNAYkPAYjRAACmAABMAAHaAAAeAAHsAABYAAGUAADIAACeAYzZAYulAAEgAYyXAYxjAAAkAAC4AAB8AY3jAY2XAAAkAACkAABGAbGDAaHBAZQXAY9lAAB8AZHhAZAVAACUAZCZAACkAZEdAAF4AZGNAABWAAAyAZJjAAAkAZLnAAAoAZPRAZOLAABcAABsAACyAZuVAZThAACUAZfnAZWlAAIyAZcjAZZpAACGAZbNAAHkAADcAZeRAAD-AACyAZljAZilAAC4AZkNAAHkAADYAZplAZoLAAB6AABsAZtRAZsLAABcAABsAACyAaChAZ1ZAZyjAAAmAZ0LAAEcAAEmAZ9bAZ4dAAGCAZ8NAZ7LAAAAAAAuAAAyAaBLAaANAAAAAAAyAAASAaGjAaFlAAC4AADIAABUAanhAaKVAACUAamXAahZAagbAaPjAAAcAaRlAACgAaTnAAAoAaVpAACiAafdAaeLAadNAacPAabRAACoAAF0AAAGAACMAABQAAF2AAFeAalbAakjAAAcAAFgAAFeAAFaAbBVAbAjAa_nAasXAAAkAa-lAavZAAAmAa9pAaydAAA0Aa0bAAAcAa8LAa7NAa6PAa5RAACmAAA-AAAGAAA8AABQAAJOAAI2AAICAAFSAbFXAbEjAAAkAAFSAAFaAcIBAbnhAbKVAACUAbmZAbhXAbgdAbPlAACgAbRjAAAkAbfbAbUnAAAoAbWpAACiAbePAbdLAbcNAbbRAACoAABMAAAeAAFuAAFwAAFsAAFyAbldAbklAADyAAFqAAFyAAFmAcDVAcClAbrZAAEgAcBjAb-nAb9pAbwdAAA0AbyXAAAkAb0bAAAcAb8LAb7NAb6PAb5RAACmAABMAAHaAAAeAAHsAAHqAcAXAAAkAAHmAAFWAAHoAcHZAcGlAAEgAAHoAAFmAcYhAcLVAACUAcXZAcWXAcVbAcUdAcRlAACgAcTjAAAcAAC4AAFyAAFeAAFaAAFmAcmjAcbXAAAkAclVAcklAcjnAcipAchZAAAmAACkAAHqAAICAAB8AAFaAAFSAxrHAl0FAgtDAdyBAdPJAcuhAABSAdCVAcxjAABqAczLAABQAc1XAAFaAc3nAACQAc5pAADkAc7bAAFeAc9lAADoAc_dAAFyAdBZAAFmAABoAdEjAABqAdGlAADoAdIpAADkAdKnAACQAdOXAdNZAACkAACeAABUAdRNAAAeAdTlAADoAdxhAdmVAdXZAAGSAdZpAADkAdbdAAHeAddRAABMAdfLAABQAdhPAAAGAdjXAAGOAdlbAAIAAACoAdoRAABMAdqPAAAGAdwZAdtLAABQAdvXAACkAAAOAAAyAADcAfMJAd1hAABSAetVAd4NAAAeAd6ZAAFmAd8lAADoAeKPAd_dAAFyAeBbAAAUAeDXAAAOAeFpAADkAeHnAACKAeJjAAJCAABoAeMRAABMAeaLAePnAAA2AeRjAAJMAeTdAAFyAeVXAAEmAeXbAAASAeZpAADkAABoAecdAAFyAekXAefjAAIgAehnAAHwAejpAADkAACmAesbAenjAAJEAepnAAHuAerpAADkAACmAACoAevlAADoAe1jAeyNAAAeAe0ZAAIkAAF-Ae3pAADkAfLZAe8nAe7dAAHcAAGkAfKXAfJdAfIbAfBLAAHsAfDNAAAeAfFPAAHaAfHRAABMAACmAACcAAGkAABUAACeAgohAgFVAfQNAAAeAfSZAAGSAfUlAADoAfiPAfXdAAHaAfZnAACKAfbjAAJCAfdpAADkAffXAAH2AfhbAAGoAABoAfkRAABMAfyLAfnnAAA2AfpjAAJMAfrdAAHeAftXAAH8AfvbAAGsAfxpAADkAABoAf0dAAHeAf8XAf3jAABUAf5nAABYAf7pAADkAACmAgEbAf_jAACcAgBnAAGmAgDpAADkAACmAACoAgHNAAAeAgPLAgKlAAA6AgMRAABMAgOZAAHsAAAyAgRRAABMAgnZAgYPAgVjAAFiAgXdAAHaAABuAgmbAglXAgkdAgdjAAIkAgflAADoAghnAAHcAgjpAADkAACmAABuAAAOAAASAAAuAgqNAAAeAgslAADoAADcAkLBAiKJAgxhAABSAhrVAg0jAABqAg2XAAFaAg4bAAFeAhGlAg7LAAA6Ag9NAABCAg_RAABIAhBPAAAGAhDZAAGiAhFdAAI-AACoAhInAACQAhWpAhLZAAGeAhNPAAAGAhPdAAHyAhRLAABQAhTNAAGyAhVRAABKAACoAhgZAhZLAAAuAhbNAAAyAhdRAABEAhfPAAAGAACmAhqdAhjLAABQAhlNAABuAhnPAAAGAhpRAAECAACmAABoAhtjAABqAhzlAhwnAACQAhyXAAIaAABUAh1nAACQAiJXAh6pAh5bAAH-AACcAiIZAiHbAiGdAh_LAABQAiBNAAA8AiDPAAAGAiFRAAA-AACmAAGkAACcAACeAABUAjwhAjJVAiOXAAGOAiQLAABQAigRAiTbAAA-AiVZAABiAiXnAAA4AiZdAABmAibjAABqAidpAABKAiflAABIAABoAiwNAijpAAGyAiljAABAAinbAAIAAiplAABCAirnAACQAitZAABgAivdAABkAABoAiyPAAAGAi0bAAIAAi-ZAi3jAABqAi5lAAF-Ai7pAAGaAi9nAACQAACmAjIdAjBjAABqAjDlAAG0AjFnAACQAjHpAAGkAACmAACoAjLLAABQAjZNAjURAjPpAABKAjRjAABAAjTXAAA8AAEmAjWPAAAGAjYXAAA8AAAOAjdRAjcbAAA-AAASAjfPAAAGAjvbAjuXAjtZAjkpAAGMAjsdAjnjAABqAjplAAIaAjrnAACQAACmAABuAAAuAAAOAAASAjyjAABqAj-VAj3lAj2LAAA6AABsAj9RAj6nAAA4Aj8LAABQAABsAACyAkClAkBLAAA6AABsAkKRAkJNAkGnAAA4AkIXAAA8AABUAACaAACyAkzVAkaJAkPhAABSAkVNAkSjAABAAkUlAABCAAC4AkZLAkYXAAEmAABWAAAAAkmhAkhjAkeXAABUAkgNAABAAABWAkllAkkNAABCAAHkAAC4AksNAkplAABCAkrjAABAAAC4AkyjAkxnAkwLAAA2AAAAAAE6AACaAlRJAk2hAABSAlKjAlBnAk-lAk7LAAA2Ak9NAABAAAAAAlALAAA2AAB6AlJlAlIpAlFNAABAAlHLAAA6AAAAAACGAAIyAlQlAlPpAlONAABCAAHkAAF6AAC4AlphAliNAldLAlaRAlXlAAA6AlZnAAA2AAIyAlcnAAA2AAD-AlhRAlglAABCAAB6AABcAloLAlnXAlmjAAJMAAHkAABWAAAAAlvNAlslAABCAlujAABAAAC4AlzjAlyLAAJMAAAAAACaAtqVAorJAl4hAABSAoMBAnvDAmONAl9jAABAAl_nAACIAmBXAABWAmDLAAAAAmFbAAE-AmHZAAAyAmJdAABuAmLlAABCAmNpAAGyAABoAmiLAmRlAAA6AmTRAABcAmVZAAAuAmXdAAEUAmZpAAGuAmbXAAEmAmdbAAASAmfjAAJMAmhnAAA2AABoAm0RAmlnAAA4AmnbAABaAmpXAAEwAmrjAABeAmtZAABEAmvdAAECAmxlAABIAmzpAABKAABoAnGPAm3XAAAOAm5bAAAUAm7ZAAEeAm9dAADwAm_jAAJCAnBnAACKAnDlAAG4AnFpAACCAABoAnQXAnJjAAIgAnLnAAHwAnNlAAB8AnPpAAH0AACmAnabAnTjAAJEAnVnAAHuAnXlAAJAAnZpAAB-AACmAnkZAndjAABGAnfnAAGgAnhlAAGiAnjpAAGeAACmAnudAnnjAAJGAnpnAAGEAnrlAAI-AntpAAHyAACmAACoAnzNAnyZAAAyAAAiAn3LAn2XAAEmAAAMAoLbAn6RAAFGAoKXAn9PAAAOAn_jAAIgAoBnAAHuAoJZAoIdAoFlAAGiAoHpAAGeAACmAACsAAAiAAAMAAAQAokDAojbAoQjAAJEAoiZAoTRAABEAoVLAAASAoXNAAAyAoZPAAAUAohdAoclAAGiAoepAAGeAognAAHuAACmAAAsAADGAAAWAoqXAonLAAEmAopNAAFQAAAAAAAKArjhArCBAqnDApEjAoxNAABAAozlAAC4Ao1ZAABGAo3RAABeAo5dAAHgAo7pAAF6Ao9LAAJMAo_PAAJCApBXAABUApDbAACcAACoApanApHlAAIyApJpAACGApLRAAA4ApNNAACIApPLAAA2ApRPAACKApTXAABYApVbAAGmApXZAAGYApZdAAGEAACoApslApdXAAB8ApfLAAA6AphNAABCApjPAAG4AplRAABIApnbAAG2AppZAAF-AprdAAG0AACoAp-pApvXAAH6ApxLAAGuApzNAAGyAp1PAACCAp3RAABKAp5bAAB-Ap7ZAAGaAp9dAAGkAACoAqILAqBXAAH8AqDbAAGsAqFZAAEcAqHdAAGqAABoAqSNAqLXAABWAqNbAAGwAqPZAABgAqRdAABkAABoAqcPAqVXAAH2AqXbAAGoAqZZAAGcAqbdAADwAABoAqmRAqfXAAH4AqhbAABaAqjZAABiAqldAABmAABoAACmAq9XAq8ZAqrjAABUAqtlAADIAqvpAAGUAqxnAABYAq7bAq0LAAGsAq2PAAGoAq4NAABgAq6RAABiAACmAACuAAAiArBNArAlAABCAABwAAAMAraDArZXArGjAABUArYZArJlAADIArLnAABYArXdArOpAAGUArQNAABgArSRAABiArULAAH8ArWPAAH2AACmAACwAADGAAAKAriXArdjAABUArhZArglAADIAAC4AAAiAAAKAsjBAr0DArtNArojAABAArqnAACIArsLAAAAAABsArzlArwnAAIyAryjAAC4AACaAADcAsMNAr3lAABCAr5jAABAAsLRAr8nAAA4AsKLAsJPAsApAABKAsIXAsHZAsGbAsFdAACoAACsAACuAAAiAABwAACqAABsAACyAsilAsPLAAA6AshnAsSRAAA4AsgjAsVPAACKAsfpAseXAsdZAscbAsbdAABoAACsAAAQAAAiAAAMAAEAAABsAADSAADcAtbDAs-jAs7nAsoLAAA2AsqNAABAAs6lAstRAAA4AsvPAACKAs5pAs4XAs3ZAs2bAs1dAABoAAAsAAAWAAAqAAAKAAEAAADUAs9LAAJMAADSAtGlAtDnAtCLAAA2AABsAtFLAAA6AABsAtaRAtJnAAA4AtZLAtYNAtXPAtWdAtPpAABKAtVXAtUZAtTbAACoAAAWAADGAAAKAACwAACqAACaAABsAACyAtljAtinAtfLAAA2AthNAABAAAAAAtkNAABAAAE6AtplAtoNAABCAACaAAC4AvyBAuzDAt-NAtvjAABAAt5hAtyJAABSAt0LAAAAAt2nAACIAt4XAABWAAEmAt7nAACIAt9XAABWAABUAucJAuBhAABSAuJlAuEjAAC4AuGnAAIyAuIXAAB8AABUAuTpAuMjAAF6AuOnAACGAuSXAuRbAAB-AACcAABUAubZAuadAuXnAAGEAuZXAACkAABYAAGkAAF-AuuhAujLAugRAABcAuiZAAEcAAAyAupRAuoXAunbAABaAAASAAEmAutXAusZAACkAAAuAAEmAuyjAuxlAAC4AADcAACaAvPhAu2JAABSAvONAvNRAu6lAABCAvMLAu9jAABAAu_nAAA2AvLPAvCpAABKAvKXAvJZAvIbAvHdAACoAACsAACuAAAiAABwAADAAADEAADCAAE0AvtJAvslAvpjAvopAvVNAABAAvlnAvYLAAA2AvaRAAA4AvcPAACKAvkXAvjZAvibAvhdAABoAACsAAAQAAAiAAAMAvnRAABIAAIYAAIKAvrNAABCAAIcAAIiAvxlAvwNAABCAAE0AAIiAxKDAwPJAv2hAABSAwOjAwNnAv6LAAA2AwMlAv9NAABAAwLpAwARAAA4AwCPAACKAwKXAwJZAwIbAwHdAABoAAAsAAAWAAAqAAAKAAIeAAImAAIEAAC2AxDhAxCLAwrNAwmRAwlPAwWnAAA2AwYjAABAAwalAAA6AwkdAwdpAABKAwjXAwiZAwhbAACoAAAWAADGAAAKAACwAAC8AwojAABAAwqlAAA6AAC6Aw_RAwunAAA2Aw-PAwxjAAJCAw9dAw8XAw7ZAw6bAw3lAAA6Aw5pAABKAAISAAAWAAAyAAAKAABuAAC8AxBnAAA2AAIWAAC-AxJjAxInAxHLAAA2AAC-AAIEAAC2AxaJAxNhAABSAxZjAxYnAxXlAxWpAxTNAABAAxVLAAA2AAAAAAIKAAIiAAIEAAC2AxmhAxlNAxkLAxjRAxglAAA6AxijAABAAAC4AADCAAC-AAE0AxqlAxpNAABCAAE0AAIiA9FFA1KhAzTDAySBAyDJAx2VAxzNAAEyAx1ZAAGSAAAgAx4NAAEyAx6LAAEOAx8RAADMAx-PAAD0AyCbAyBdAAGCAAB0AAByAyRVAyGXAAGOAyIbAAIAAyKZAAGSAyMdAAHeAyQNAyPLAAAAAAAEAAAgAACWAy2JAyZVAyWNAAEyAyYZAAGSAAAgAybNAAEyAydRAADMAyhLAygZAAGWAAAgAy1dAy0bAyzZAyoPAynXAAJWAAAEAyyXAyrjAAIkAytlAADoAyvnAAHcAyxpAADkAACmAAAEAAAgAAByAAB0AzSVAy5ZAAGSAy7dAAHeAzRNAy-XAAIQAzCbAzBLAAIwAAAEAzQRAzPLAzOPAzHjAAIoAzJlAADoAzLnAAFUAzNpAADkAABoAAAIAAAEAAB4AAAgAACWA0XBAz6JAzbVAzYXAAGOAzaLAAEOAAAEAzdLAAEOAzhNAzgXAAIUAAAEAzjPAAD0AzpRAzoXAznZAAJUAAAgAAAEAz5bAz4dAz3XAz2ZAzvpAAGMAzxjAABqAzzlAAIaAz1nAACQAACmAAAgAAAEAAB0AAByA0WVAz9XAAGOAz_bAAIAA0VLA0CZAAGAA0GdA0FNAAI4AAAgA0URA0TNA0SPA0LjAABqA0NlAAFYA0PnAACQA0RpAADqAABoAAAIAAAgAAB4AAAEAACWA0xJA0sNA0hVA0cXAAFQA0gRA0fZAAAyAACkAAIsA0nRA0klAADcA0mjAACaAAC4A0rLA0qnAADSAAD-AABcA0wLA0vjAABsAAHkAAAAA1JVA1CXA09bA06ZA03jAABUA05lAADIAAC4A08jAABUAABGA1BdA1ApAAGkAAB-AAGCA1IdA1HZA1GlAAF-AAB8AACkAAF4AACWA6KJA3ZVA2SBA1dDA1UNA1RXAABWA1TLAAAAAAAEA1YLA1XZAAAuAAAgA1cbA1bdAAGCAAB0AAByA13bA10XA1hNAAFQA1jLAAASA1lRAAFGA1zdA1oPAAAOA1yZA1rpAAGMA1tjAABqA1vlAAIaA1xnAACQAACmAAAgAAB0A12LAAASAAAEA19XA16NAAFQA18LAAEmAAByA2RLA2AZAAAuA2QRA2PNA2OPA2FdAABuA2HjAABqA2JlAAFYA2LnAACQA2NpAADqAABoAAAIAAAgAAB4AAAEA3KDA2vNA2abA2XLAAASA2ZXAAFQAAAEA2uLA2dZAAAuA2tRA2gXAAEmA2idAABuA2sPA2ljAAIoA2nlAADoA2pnAAFUA2rpAADkAABoAAAIAAB4AAByA3FbA2yLAAASA3EdA21RAAECA3DZA24PAAAUA3CXA27jAAIkA29lAADoA2_nAAHcA3BpAADkAACmAAAEAAAgAAB0A3JLA3IZAAAuAAAgAAByA3UNA3RRA3OXAAFQA3QZAAAyAACkA3TXAAFQAAIsA3YLA3XbAAASAACAAAAAA39BA3mDA3djAABqA3flAADoA3hpAADkA3ldA3kXAAF4AABUAAGkA3ojAABqA38XA37bA3spAAH-A36ZA3vlAAIaA35dA34NA33RA32LA31PAACoAAIMAAJKAAHAAAHMAAGkAACeAACcAABUA4ZDA4EjA4BlAADKA4DNAAIoAAHMA4GlAADoA4YXA4XNA4WRA4VLA4UZA4NnAAFUA4TPA4SbA4RdAACoAAG0AACcAAHCAACeAAJKAAHGAAHMAABUA55XA5obA5XZA5GdA49LA40NA4rPA4iRAACoA4qjA4pnA4olA4npAABoAAHAAAHGAAD-AAJIA4zjA4ynA4xlA4wpAABoAACCAAHIAAHCAAIMA48jA47nA46lA45pAABoAAHUAAHMAAHWAAHkA5FjA5EnA5DlA5CpAABoAAHQAAB6AAHSAAJKA5WLA5VNA5UPA5TRA5SjA5RnA5QlA5PpAACmAAGkAAG0AAGEAAHgAAG8AADwAAHYAAHOA5njA5mnA5lLA5kNA5jPA5iRA5hlA5gpAACmAAGaAAF-AAIqAAJQAAAgAAEcAAGYAABGA54jA53RA52NA51nA50LA5zPA5ylA5xpAACmAAB-AAG2AAB2AAByAAGmAACAAABaAACcA6JlA6IpA6HjA6GnA6FLA6ENA6DRA6CPAACmAAAIAAIsAABWAAAEAABYAABUAAH6AAB8A9EVA6vBA6YDA6PjAABqA6RlAADoA6XRA6WNA6VLAAAAAABsAACaAACyA6ajAABqA6elA6dXAAIaAAF8A6uRA6tNA6sLA6rPA6qZA6pdA6oXA6nbAACoAAGIAAF8AAGKAAIuAACqAABsAACaAACyA7LDA62jA6zlAADKA61NAAIoAADcA64lAADoA7KRA7JNA7ILA7HdA6-nAAFUA7GPA7FZA7EXA7DbAACoAAGIAAF8AAIuAACqAAGKAABsAACaAACyA8vjA8anA8JlA74pA7vLA7mNA7dRA7UPAACmA7cXA7bbA7aZA7ZdAABoAADwAAJQAAB2AAAIA7lbA7kXA7jZA7idAABoAAG8AAIqAAIsAABaA7uXA7tbA7sZA7rdAABoAAHYAAAgAACAAABWA73dA72XA71bA70ZAABoAAEcAAByAAAEAAHOA8ILA8HNA8GRA8FPA8EXA8DbA8CZA8BdAACoAAG6AAI6AAB-AAIOAACCAAEAAAFKAAEQA8ZLA8YPA8XRA8WNA8VXA8UbA8TZA8SdAACoAAHKAAI0AAHEAAB8AADcAAEGAAD6AAB6A8uRA8tNA8slA8rpA8qLA8pPA8oXA8nbA8mZA8ldAACoAAGEAAJSAAG-AAIIAADWAADSAACGAAIyAAE6AAD-A9DNA9CRA9BlA9AZA8_dA8-pA89LA88PA87XA86bAACoAAGIAAF8AACqAABsAAF6AAGGAABGAAC4AADQAACaAACWBChDA_EBA-ZhA96JA9fVA9SNA9NXAABWA9PjAACaA9RLAAAAAAAEA9YRA9VLAABcA9XXAAEwAAAEA9eZA9bLAAAuA9dXAACkAAAEAAAgA9nNA9iLAAAAA9kjAACaA9mXAABWAAAEA9vRA9qLAABcA9sjAADQA9ubAABaAAAYA91LA9ylAAB6A90ZAAEcAAAgA95dA94bAAGCAAByAAB0A-YVA-DXA9-ZAACkA-AdAAF4A-CNAABWAAAgA-RbA-GdAAGCA-MZA-JjAABGA-LLAAEcAAAEA-QNA-PRAABaAAG8AAAgA-XLA-UZAAEcA-WNAAAAAAAgAAAEAACWA-3JA-sVA-jNA-eXAABWA-gbAAE-A-iLAAAAAAAEA-nLA-mZAAAuAAAgA-rbA-qdAAGCAAB0AAByA-yXA-vNAABWA-xdAAF4AAHYA-2jA-1lAAC4AADIAABUA_DVA--jA-7lAAC4A-9NAAHkAADcA_CNA_BLAAAAAABsAACaAACWBBCJBAHhA_WVA_VXA_SZA_RbA_MjAABUA_OlAADIA_QRAABEAAF0AAAWA_UNAAFQAAAgAAAKA_8RA_7LA_ajAABsA_sNA_dlAADUA_fnAADSA_rdA_qPA_jpAAEAA_pXA_oZA_nbAACoAAAWAADGAAAKAAAGAACwA_unAADSA_6dA_5XA_4bA_zlAADUA_3ZA_2pAAEAAACMAAAgAAAWAAAKAAHYAABQBAGLA__jAABsBAFbBAEZBADlAADUAAF0AABOAAAWAABQBANVBAMbBALLAAASAABQAAAWBBBjBBALBA_nBAyRBAxXBAmNBAlPBAelBAXpAACmBAdZBAcbBAbdAACoAAGkAAAWAAGaBAkZBAjdBAibAACoAAAWAAG0AAF-AAAGBAwdBAvZBAubBAtlBAspAABoAAHUAAHMAAAWAAAgAAHYAAAKBA-bBA9dBA8XBA7ZBA6lBA5pAABoAAHAAAHGAAIqAAAKAAG8AAAWAAIEAABQAAC2BBmhBBlVBBkXBBfZBBebBBZdBBKjAABUBBMlAADIBBOpAAGUBBQnAABYBBYLBBXNBBWPBBVRAACoAAF0AAAGAACMAABQBBbjAABUBBdlAADIAACwAAAWBBjbBBijAABUAADGAAAWAAAKAACWBCgVBCfjBCenBCdXBCcbBCPdBCCZBB5lBBwpAABoBB4LBB3NBB2PBB1RAACoAAEAAAAGAAFKAABQBCBLBCANBB_RBB-PAACoAAAGAAEGAADcAABQBCOLBCNNBCMRBCLPBCKlBCJpAACmAAI6AAI0AAAGAAIqAAAgAAAqBCbNBCaRBCZLBCYPBCXlBCWpAACmAAG6AAHKAAAGAABQAAG8AAHYAAAWAAAKAAICAAFSAACWBFbBBECJBDDhBDCNBCpVBCoZAAAyAAAiBDBRBCslAADcBC-PBC9LBCwjAABsBCynAADSBC0pAAEABC8XBC7ZBC6bBC5dAACoAACsAACuAAAiAABwAAFuBDAjAACaAAFwAABMAAAeBDJVBDINBDHZAAAyAAAiAAAeBEBlBEANBD_RBDwPBDvZBDiLBDhdBDaXBDTbAACoBDZjBDYnBDXpAACmAAIKAAGmAACcBDgjBDfnBDepAACmAAIKAABYAABUAACsBDuXBDtbBDsdBDrjBDqnBDppAABoAAIKAAHSAAJKAACsAAByAAAEAAAiBD-jBD9pBD8nBD7dBD6XBD5ZBD4bAABoAAB2AAAiAAAIAACsAAHCAAIGAAIMAABMAAAeAAIiBEihBEhVBEgZBEbXBEadBEJlAADIBELjAABUBEZbBEOpAAGUBEYPBERnAABYBEXLBEWNBEVRAACoAABMAAAeAAFuAAFwAACuAACsBEfNBEelAAF-AABwAAAMAAAiAACWBFaVBFZlBFYNBFXZBFKPBFJRBE8LBE7dBE0XBEtbAACoBEzjBEynBExpAACmAAHqAAG-AAGIBE6jBE5nBE4pAACmAAHqAAIIAAF8AACsBFIXBFHbBFGdBFFjBFEnBFDpAABoAAHqAADSAABsAACsAAByAAAEAABMBFWbBFVdBFUXBFTpBFSnBFRjAABoAACqAADWAAHqAAAIAACsAAB2AAAiAAAeAAHoAACWBF_JBF-NBFnhBFmRBFhlAADcBFlLBFkjAABsAAC4AABQAABMBFrVBFqZAAAyAAAiBF9lBF8ZBF7dBF6RBF5pBF4LBF3PBF2XBF1bAACoAAAWAAAKAAAGAABQAAIKAABMAACsAAAiAAIiAAAeBGhVBGOhBGNXBGMZBGLdBGKbBGHlAADIBGJjAABUAAC4AAAWAACsAAAiAAAKBGgjBGfLBGeXBGdnBGcPBGbRBGaNBGZlBGYpAACmAAHqAAHoAAAeAABMAAAGAAICAAAKAABQAAFSAACWBweTBbbHBQCFBKnDBHuBBHLJBGqVAACWBG-hBGtjAAFSBGvLAABQBGxXAAAKBGznAAICBG1PAAAGBG3RAABMBG5NAAAeBG7lAAHoBG9pAAHqAACmBHAXAAAKBHCZAAAiBHEdAACsBHGbAAAWBHKlBHJjAAC4AABUAADIBHNNAAAeBHlhBHiVBHRlAAIiBHTZAAAiBHVdAACsBHXRAABMBHZpAAIKBHbLAABQBHdPAAAGBHfXAAAKBHhbAAAWAACoBHkZAAAiAAAyBHnRAABMBHtlBHqLAABQBHsjAAC4AABsAADcBJIJBIphBHyVAACWBH0lAAHoBH2NAAAeBH4ZAAAiBIGPBH7bAAB2BH9dAACsBH_XAAAIBIBpAAHqBIDnAADWBIFjAACqAABoBIIRAABMBIWLBILXAAAEBINbAAByBIPdAACsBIRjAABsBITnAADSBIVpAAHqAABoBIYdAACsBIgXBIbjAAF8BIdnAAIIBIfpAAHqAACmBIobBIjjAAGIBIlnAAG-BInpAAHqAACmAACoBIrVAACWBItZAAAiBIzXBIwNAAAMBIylAABwAAF-BI1dAACsBJHlBJGjBI5bAACuBJFpBI8PAAFwBJEnBI_LAAFuBJBNAAAeBJDRAABMAACoAABYAAGUAABUAADIBKIhBKDVBJMlAAIiBJONAAAeBJQRAABMBJgPBJTjAAIMBJVpAAIGBJXnAAHCBJZdAACsBJbXAAAIBJdZAAAiBJfbAAB2AABoBJiZAAAiBJwLBJlXAAAEBJnbAAByBJpdAACsBJrjAAJKBJtnAAHSBJvpAAIKAABoBJydAACsBJ6XBJ1jAABUBJ3nAABYBJ5pAAIKAACmBKCbBJ9jAACcBJ_nAAGmBKBpAAIKAACmAACoBKFNAAAeBKHZAAAiAAAyBKKNAAAeBKkVBKNRAABMBKjlBKSPBKRjAAFwAACaBKULAAFuBKijBKhnBKgpBKZXAABwBKbZAAAiBKdbAACuBKfdAACsAACoAAEAAADSAABsAADcBKmZAAAiAAAyBOFBBMIJBLlhBKsVAACWBKujAAFSBKwnAAICBKyXAAAKBK0bAAAWBLCdBK3NAAHYBK5RAAG8BK7LAABQBK9PAAAGBK_lAAHKBLBpAAG6AACmBLQZBLFLAAAqBLHNAAAgBLJRAAIqBLLPAAAGBLNlAAI0BLPpAAI6AACmBLalBLTLAABQBLVNAADcBLXRAAEGBLZPAAAGAACoBLkpBLdLAABQBLfNAAFKBLhPAAAGBLjRAAEAAACoAABoBLnVAACWBLpXAAAKBLvZBLsbAAAWBLujAADGAABUBLxbAAAWBL3dBL2jBL1lAACwAADIAABUBMHjBMGlBMFpBMEnBL9LAABQBL_NAACMBMBPAAAGBMDRAAF0AACoAABYAAGUAADIAABUBNEhBM_VBMMjAAC2BMOLAABQBMQnAAIEBMeRBMTbAAAWBMVdAAG8BMXXAAAKBMZZAAIqBMblAAHGBMdpAAHAAABoBMgXAAAKBMsNBMjdAAHYBMlZAAAgBMnbAAAWBMplAAHMBMrpAAHUAABoBMuPAAAGBM2lBMxZAAF-BMzdAAG0BM1bAAAWAACoBM-pBM5ZAAGaBM7bAAAWBM9dAAGkAACoAACmBNBbAAAWBNDLAABQAAASBN2VBNRRBNILAABQBNQjBNLbAAAWBNNZAABOBNPlAAF0AADUAABsBNTLAABQBN1jBNkNBNjnBNYdAAHYBNaXAAAKBNcbAAAWBNilBNfZAAAgBNhpAACMAAEAAADUAADSBN0lBNznBNodAACwBNqPAAAGBNypBNtXAAAKBNvZAADGBNxbAAAWAACoAAEAAADSAADUAABsBN4XAAAKBN8ZBN7NAAAgAAFQBN-bAAAWBOEjBODlBOCRAAF0AABEAADIAABUBOxhBOUJBOJVAACWBOPjBOMNAACaBOOLAABsAAAABOTlBOSNAADcAAHkAAC4BOgVBObXBOYjAABUBOalAADIAAC4BOfNBOedAAHYAAF4AABWBOqNBOnLBOkbAAByBOmdAAB0AAGCBOpZAAAgAAAuBOwXBOvbBOuLAAAEAAAAAAE-AABWBPRJBO0VAACWBPKXBO9bBO4LAAAEBO8ZBO7NAAAgAAAAAAEcBPJdBPEZBPBNAAAgBPDRAAG8AABaBPIjBPHLAAAEAAEcAABGAAGCBPQZBPPdBPONAAAgAABWAAF4AACkBPtVBPmNBPfRBPaLBPXdAAB0BPZbAAByAAGCBPelBPdZAAAgAAEcAAB6BPlLBPkjBPjbAAAYAABaAADQAABcBPsLBPrjBPqXAAAEAABWAACaAAAABP7NBP2RBPxZAAAgBP1LBP0XAAAEAACkAAAuBP6LBP5XAAAEAAEwAABcBQBXBQAjBP_LAAAEAAAAAACaAABWBX-hBS_JBQGVAACWBScBBSBDBQejBQLNAACaBQNRAADQBQPlAAC4BQRZAABGBQTdAAGGBQVpAAF6BQXLAABsBQZPAACqBQbXAAF8BQdbAAGIAACoBQ0nBQhRAAD-BQjNAAE6BQllAAIyBQnpAACGBQpLAADSBQrPAADWBQtXAAIIBQvbAAG-BQxZAAJSBQzdAAGEAACoBRGlBQ3LAAB6BQ5PAAD6BQ7RAAEGBQ9NAADcBQ_XAAB8BRBbAAHEBRDZAAI0BRFdAAHKAACoBRYpBRJLAAEQBRLNAAFKBRNRAAEABRPPAACCBRRXAAIOBRTbAAB-BRVZAAI6BRXdAAG6AACoBRiLBRbdAAHOBRdXAAAEBRfbAAByBRhZAAEcAABoBRsNBRlXAABWBRnbAACABRpZAAAgBRrdAAHYAABoBR2RBRvbAABaBRxXAAIsBRzZAAIqBR1dAAG8AABoBSAPBR5XAAAIBR7bAAB2BR9ZAAJQBR_dAADwAABoAACmBSXjBSWlBSFRAACyBSHNAACaBSJLAABsBSLdAAGKBSVnBSOPAACqBSQZAAIuBSSXAAF8BSUbAAGIAACoAAFUAADoBSblBSaNAADcAAIoAADKBS0DBSzjBSwlBShRAACyBSjNAACaBSlLAABsBSnPAACqBSpZAAIuBSrdAAGKBStXAAF8BSvbAAGIAACoBSyXAAF8AAIaAABqBS-jBS9lBS4RAACyBS6NAACaBS8LAABsAAAAAADoAABqBVxVBVOBBUzDBTUXBTFlAAB8BTHpAAH6BTJjAABUBTLnAABYBTNLAAAEBTPNAABWBTRRAAIsBTTPAAAIAACmBTmbBTXjAACcBTZRAABaBTbNAACABTdnAAGmBTfLAAByBThPAAB2BTjlAAG2BTlpAAB-AACmBT4ZBTpjAABGBTrnAAGYBTtLAAEcBTvNAAAgBTxPAAJQBTzRAAIqBT1lAAF-BT3pAAGaAACmBUKdBT7LAAHOBT9NAAHYBT_PAADwBUBRAAG8BUDjAAHgBUFnAAGEBUHlAAG0BUJpAAGkAACmBUULBUNjAAJKBUPnAAHSBURlAAB6BUTpAAHQAABoBUeNBUXjAAHkBUZnAAHWBUblAAHMBUdpAAHUAABoBUoPBUhjAAIMBUjnAAHCBUllAAHIBUnpAACCAABoBUyRBUrjAAJIBUtnAAD-BUvlAAHGBUxpAAHAAABoAACoBVJjBVIlBU3XAABUBU5NAAHMBU7RAAHGBU9LAAJKBU_ZAACeBVHnBVCPAAHCBVEbAACcBVGdAAG0AACoAAFUAADoBVNlBVMNAAHMAAIoAADKBVmDBVljBVSXAABUBVUbAACcBVkpBVXZAACeBVjlBVadAAGkBVcNAAHMBVeRAAHABVgLAAJKBViPAAIMAACoAAIaAAH-AABqBVwjBVvlBVupBVrdAAGkBVtXAABUAAF4AADkAADoAABqBW5BBWCDBV5NBV2LAAAABV4bAACAAAASBV9RBV8XAAIsAAFQBWBXBWAZAACkAAAyAAFQBWeNBWJbBWGLAAByBWIZAAAgAAAuBWdLBWMdAAB0BWcRBWPZAAAgBWbPBWSXAAAEBWajBWZlBWYnBWXpAACmAADkAAHcAADoAAIkAAAUAAECAAASBW0bBWhLAAByBWzZBWkRAAB4BWyXBWxdBWoPAAAIBWwjBWvlBWunBWtpAABoAADkAAFUAADoAAIoAABuAAEmAAAuBW4LBW3XAAAEAAFQAAASBXvDBXWbBXRXBW-LAAAEBXQZBXBRAAB4BXDNAAAgBXFPAAAIBXPdBXOjBXNlBXMnBXLpAABoAADqAACQAAFYAABqAABuAAAuBXVNBXULAAByAAEmAAFQBXaXBXZLAAAEAAASBXuNBXtLBXsRBXfdAAB0BXrPBXiZAAAgBXqpBXpjBXolBXnnAACmAACQAAIaAABqAAGMAAAOAAFGAAASAAFQBX5NBX2LBXzbAAByBX1dAAB0AAGCBX4ZAAAgAAAuBX9XBX8LAAAEAAAAAABWBZ2DBYzBBYaJBYDVAACWBYLXBYGdAAF4BYIZAACkBYKlAAB8AAF-BYRbBYOdAAGCBYQpAAB-AAGkBYVZBYUjAABGAABUBYZjBYYlAAC4AADIAABUBYgNBYdLAAAABYfjAAHkAABsBYsVBYnRBYkLAABcBYmnAAD-AADSBYrlBYqjAAC4AACaAADcBYyXBYvRAAIsBYxZAACkAAAyAAFQBZRJBY2VAACWBZQXBZPbBY6LAAAEBZOZBZLdBY-RAAB4BZANAAAgBZCPAAAIBZKjBZJlBZInBZHpAABoAADqAACQAAFYAABqBZNNAAAgAAI4AAGAAAIAAAGOBZxVBZwLBZtNBZsPBZnRBZYbAAByBZadAAB0BZcXAAAEBZeZAAAgBZmpBZljBZklBZjnAACmAACQAAIaAABqAAGMBZpXAAAEBZrZAAAgAAJUAAD0BZvXAAAEAAIUAAEOBZ1XBZ0LAAAEAAEOAAGOBa4BBaVJBZ6VAACWBaUZBaTdBZ-NAAAgBaSXBaPbBaCRAAB4BaELAAAEBaGPAAAIBaOjBaNlBaMnBaLpAABoAADkAAFUAADoAAIoBaRLAAAEAAIwAAIQAAHeAAGSBazVBayNBaxRBauLBabdAAB0BadbAAByBafZAAAgBarPBaiXAAAEBaqjBaplBaonBanpAACmAADkAAHcAADoAAIkBatXAAAEAAJWBawZAAAgAAGWAADMAAEyBa3NBa2ZAAAgAAGSAAEyBbIJBa7VAACWBbHXBbGbBbFZBbEdBbBNAAAgBbDLAAAEAAAAAAHeAAGSAAIAAAGOBbWVBbVNBbULBbTRBbSPBbPbAAByBbRdAAB0AAGCAAD0AADMAAEOAAEyBbaNBbZZAAAgAAGSAAEyBnTFBfeVBdXBBcADBbxJBbmhBbjlAAIiBblNAAE0AABCBboNAAE0BbqLAAC-BbsRAADCBbwlBbvjAAC4AABAAAA6Bb_hBb0jAAC2Bb2nAAIEBb4lAAIiBb6pAAIKBb-NBb9LAAAAAAA2AABAAABSBc8JBcJhBcEjAAC2BcGnAAIEBcILAAC-AAA2BcLLAAC-BcjNBcQRBcPnAAIWAAA2BcinBcTPAAC8BchjBcWdAABuBcYXAAAKBcaZAAAyBccbAAAWBcglBcfpAAISAABKAAA6AAJCAAA2BcpRBcojBcnlAAC6AAA6AABABcrPAAC8Bc7nBc6jBc5lBcwdAACwBc4pBczXAAAKBc1ZAADGBc3bAAAWAACoAABKAAA6AABAAAA2BdWhBc_jAAC2BdBnAAIEBdVLBdElAAImBdUNBdHpAAIeBdTRBdSPBdLXAAAKBdNZAAAqBdPbAAAWBdRdAAAsAABoAACKAAA4AABAAAA2AABSBeXDBd8hBdfJBdclAAIiBdeNAAE0AABCBdhlAAIiBdljBdkNAAIcAABCBdnpAAIKBd7NBdsnBdrRAAIYAABIBd6LBd5RBd4PBdxXAAAMBdzZAAAiBd1bAAAQBd3dAACsAABoAACKAAA4AAA2AABABeWJBd_NAAE0BeBRAADCBeVlBeELAADEBeUjBeTnBeIPAADABeSpBeLXAABwBeNZAAAiBePbAACuBeRdAACsAACoAABKAAA2AABAAABCAABSBfNNBewJBefhBecjAACaBeelAADcAAC4BerLBemRBejXAAEmBelZAAAuAACkBeoXAAEmBeqbAAASAABaBevRBeuZAAAyAAEcAABcBfMhBfFlBe8pBe1ZAAF-Be3dAAGkBe7nBe6XAABYAACkAAGEBfEjBfDnBfAXAABUBfCbAACcAAB-AACGAAF6BfLjBfKnBfJXAABUAAB8AAIyAAC4AABSBfdjBfUhBfTnBfSXAABUAABWAACIBfcJBfbLBfanBfZXAAEmAABWAACIAAAAAABSAABABkeJBhnhBgoBBfxDBfojBfllAAC4BfnNAACaAABCBfsnBfrNAAE6AABABfwLBfvNAAAAAABAAAA2BgPjBgIlBf1RAACyBgHnBf4LAABsBf6NAACaBf8PAACqBf-dAACwBgGpBgBXAAAKBgDZAADGBgFbAAAWAACoAABKAAA4BgMnBgLLAABsAAA6BgOLAABsAAA2BgTnBgSLAADSAAJMBgnLBgmNBgXlAADUBglRBgkPBgbpAAEABgdXAAAKBgfZAAAqBghbAAAWBgjdAAAsAABoAACKAAA4AABAAAA2BhYDBhBNBgslAADcBhALBgvnAADSBg_RBgyjAABsBg-PBg1pAAEABg3XAAAMBg5ZAAAiBg7bAAAQBg9dAACsAABoAACKAAA4AAA6BhXlBhWjBhFRAACyBhVnBhILAABsBhKPAACqBhUpBhNXAABwBhPZAAAiBhRbAACuBhTdAACsAACoAABKAAA4AABAAABCBhgNBhblAADcBhfnBhejAACaAAC4AAIyBhmjBhlnBhkLAABsAAAAAACIAABABiJBBhyDBhrXAAAKBhxjBhuZAAAiBhwlAAC4AADIAABUBh0XAAAKBiIjBh3ZAADGBiHlBiGnBh7dAACwBiFpBiENBiDRBiCLBiBPAACmAAH2AAH8AABiAABgAAGUAABYAADIAABUBilDBiQXBiNNAAAMBiPlAABwAABCBiSZAAAiBikjBijlBiipBihnBiYbAACuBigLBifPBieNBidRAACmAABiAABgAAGoAAGsAABYAAGUAADIAABUBkJjBj0nBjjlBjSpBjJLBjANBi3PBiuRAACmBi2XBi1bBi0ZBizdAABoAABmAABiAABaAAH4Bi_XBi-bBi9ZBi8dAABoAADwAAGcAAGoAAH2BjIXBjHbBjGZBjFdAABoAABkAABgAAGwAABWBjRXBjQbBjPZBjOdAABoAAGqAAEcAAGsAAH8BjiXBjhLBjgNBjfPBjeRBjdbBjcZBjbdAACoAAGkAAGaAAB-AABKAACCAAGyAAGuAAH6BjzXBjyLBjxNBjwPBjvRBjubBjtZBjsdAACoAAG0AAF-AAG2AABIAAG4AABCAAA6AAB8BkIlBkHpBkGRBkFNBkELBkDPBkCXBkBbBkAZBj_dAACoAAGEAAGYAAGmAABYAACKAAA2AACIAAA4AACGAAIyBkdNBkclBkbZBkaRBkZdBkYpBkXLBkWPBkVXBkUbAACoAACcAABUAAJCAAJMAAF6AAHgAABeAABGAAC4AABABnShBk_BBkoDBkjXAAAKBknLBkmNAAAAAAFQAAEmBkqbAAAWBk-jBktZAADGBk9RBk8LBk7NBk6PBkzdAAAsBk5lBk4pBk3nAACmAAHuAAGeAAGiAAAUAAAyAAASAABEAAJEBldDBlaNBlXLBlEbAAAQBlWRBlHXAAAMBlVPBlUjBlTnBlMZAAAiBlOdAACsBlSlBlRpAACmAAGeAAGiAAHuAAIgAAAOAAFGBlZXAAAMAAEmBlcZAAAiAAAyBm_NBmsLBmbRBmKPBmBXBl4bBlvZBlmdAACoBlujBltnBlslBlrpAACmAAHyAAI-AAGEAAJGBl3jBl2nBl1lBl0pAACmAAGeAAGiAAGgAABGBmAjBl_nBl-lBl9pAACmAAB-AAJAAAHuAAJEBmJjBmInBmHlBmGpAACmAAH0AAB8AAHwAAIgBmaXBmZbBmYZBmXdBmWjBmVnBmUlBmTpAABoAACCAAG4AACKAAJCAADwAAEeAAAUAAAOBmrnBmqbBmpXBmojBmnZBmmdBmllBmkpAABoAABKAABIAAECAABEAABeAAEwAABaAAA4Bm-lBm9RBm8ZBm7dBm6pBm5XBm4bBm3jBm2nAABoAAA2AAJMAAASAAEmAAGuAAEUAAAuAABcAAA6BnRjBnQnBnPXBnOLBnNbBnMZBnLdBnKlBnJpAABoAAGyAABCAABuAAAyAAE-AAAAAABWAACIAABAAABSBsbDBo-BBoXVBn6JBnjhBneNBnbjAACaBndLAAAAAAJMBnilBnhjAAC4AABAAABCBnrNBnmLAAAABnoXAABWBnqjAAHkAAJMBnxLBnuRAABcBnwlAAB6AABCBn1RBn0nAAD-AAA2Bn5lBn4nAAIyAAA2AAA6BoWhBoDjBn-lAAC4BoApAAF6BoCNAAHkAABCBoNnBoGlAAIyBoIpAACGBoMNBoLLAAAAAAA6AABABoRlBoQLAAB6AAA2BoVLBoUNAAAAAABAAAA2AABSBoxJBomhBohNBocjAACaBoenAAE6BogLAAAAAAA2BollBokjAAC4AABAAABCBosjBoplAAC4BorNAAHkAABCBowXBovNAABWAABAAABUBo9hBo4NBo1LAAAABo3XAABWAAEmBo8jBo7lAAC4AABCAABAAABSBrAJBpbhBpajBpPVBpMlBpFRAACyBpHNAACaBpLnBpKXAABUAAA8AAA4BpOLAABsAAA6BpXlBpSRAACyBpWnBpVLAABsAABQAAA4BpZLAABsAAA6AABqBqDVBqCLBp1NBpyRBpxPBpibAAASBpkXAAAOBpmZAAAuBpwpBppdAABuBpvjBpulBptnAACmAACQAAIaAABqAAGMAAAGBp0bAAASAAA-Bp7RBp6PBp5XAAAOAAA8AAAGBqBpBqAjBp_XAAEmAAA8AABAAABKAABQBq_XBq-LBqvRBqgNBqfPBqebBqVZBqMdAACoBqUjBqTlBqSnBqRpAACmAAGkAACQAAG0AABqBqdjBqclBqbpBqanAACmAACQAAGaAAF-AABqAAIAAAAGBqupBqtjBqsbBqrlBqqnBqpZBqodAABoAABkAABgAACQAABCAAIAAABAAAGyBq9bBq8ZBq7nBq6dBq5jBq4pBq3lAABoAABIAABKAABqAABmAAA4AABiAAA-AABQAAGOBsahBrhVBrgjBrblBranBrHXAABUBrXpBrKZAACeBrMbAACcBrOdAAGkBrWLBrVNBrUPBrTRAACmAAA-AAAGAAA8AABQBrZbAACcAAH-AACQBrfnBreXAABUAAIaAACQAABqBsZjBsYXBsXbBsKlBsJnBr8pBrzZBrqdAABoBryLBrxNBrwPBrvRAACmAAECAAAGAABuAABQBr7LBr6NBr5RBr4PAACmAAAGAABEAAAyAAAuBsIZBsHPBsGdBsFLBsENBsDRAACoAABKAAGyAABQAAHyAAAGAAGeAACQBsWLBsVNBsURBsTPBsSZBsRdAACoAAI-AAGiAAAGAABIAABCAAA6AAFeAAFaAABqAABSBvXBBt-JBsjhBsiNBshlAADcAADoAAAeBtHVBtGNBs_LBs-RBspZAAAuBs5PBssbAAASBsuXAAAOBswdAABuBs4jBs3lBs2nBs1pAACmAADkAAHcAADoAAIkBs9jBs8dAABuAAHaAAFiAABMBtFlBtERBtDZAAAyAAHsAABMAAA6AAAeBt9NBt8ZBt7lBtuPBttRBtgLBtfdBtYXBtRbAACoBtXjBtWnBtVpAACmAADkAAGmAACcBtejBtdnBtcpAACmAADkAABYAABUAAHeBtsnBtrjBtqdBtpXBtobBtnpAABoAADkAAGsAAH8AAHeAAJMAAA2AABMBt6dBt5nBt4jBt3pBt2XBt1bAABoAAGoAAH2AADkAAJCAACKAAHaAADoAAGSAAAeBvWhBufVBuelBuZjBuYpBuFZAACeBuVnBuIXAABUBuKdAAGkBuMbAACcBuULBuTNBuSPBuRRAACmAABMAAHaAAAeAAHsBuXdAAGkAAHcAADkBudNBucZAAF-AAIkAAAeAADoBvVNBvUZBvTlBvGPBvFRBu4LBu3dBuwXBupbAACoBuvjBuunButpAACmAADkAAHuAAJEBu2jBu1nBu0pAACmAADkAAHwAAIgAAFyBvEnBvDjBvCdBvBXBvAbBu_pAABoAADkAAASAAEmAAFyAAJMAAA2AABMBvSdBvRbBvQXBvPpBvOnBvNjAABoAAJCAACKAADkAAAOAAAUAAFyAADoAAFmAAAeAABSBv7JBv6NBv5lBvchAADcBvoVBvnRBvmPBvhZAAAyBvlLBvkXAAAOAACkAABQAAAGAABMBv4ZBv3pBv2dBv1RBv0LBvzPBvyXBvxbAACoAAIAAAGOAAAGAABQAABMAAHeAADkAAGSAADoAAAeBwdhBwKVBwJjBwIlBwHpBwGnBwDXAABUBwFZAACeAACkAACQAADkAADoAABqBwcjBwbLBwaXBwZnBwYpBwXbBwWlBwVdBwUZAABoAAFmAAFyAADoAAFeAADkAACQAAFaAABQAABqAABSCFkHB8XFB0QJByDDBxCBBwzhBwmjAAFSBwyXBwpVAAFaBwrlAAB8BwtnAAICBwvpAAHqBwxZAACkAAAmAAAkBxBVBw2ZAAFmBw4XAAFaBw6bAAFeBw8dAAFyBxAlBw_jAAC4AAAcAACgAACUBxkhBxJVBxGZAAFmBxIlAAHoAAEgBxLlAAHoBxjZBxOjAAFWBxSnBxRXAAHmAAAkBxUpAAHqBxidBxhXBxgbBxZLAAHsBxbNAAAeBxdPAAHaBxfRAABMAACmAAAcAAAkAAA0AAEgByCVBxnZAAFmBxtXBxqdAAFyBxslAAFqAADyBxvdAAFyByBlByAjBxzbAAFsBx_nBx-pBx3PAAFwBx5LAAFuBx7NAAAeBx9RAABMAACoAACiAAAoAAAkAACgAACUBzDBBykhByLVByIXAAFaByKjAAFSAAAkByNjAAFSByPnAAICByjXBySlAAI2ByiZByVpAAJOByhdBygbByZLAABQBybNAAA8BydPAAAGByfRAAA-AACmAAAcAAA0AAAmAAAkBzCVBynXAAFaBytZByqbAAFeBysjAAFgAAAcByvbAAFeBzBjBzAlBy_nBy-pBy1dAAF2By3LAABQBy5NAACMBy7PAAAGBy9RAAF0AACoAACiAAAoAACgAAAcAACUBz7XBzeVBzLhBzIjAABUBzKlAADIAAC4BzZZBzSbBzPLAAASBzRNAAAyAAAABzYdBzVNAAAyBzXLAAAuAAAAAAGCBzdjBzcLAAEmAAEcAAAmBz6hBzvnBzqjBznlBzkRAACyBzmLAABsAABcBzpLAABsAAB6BzulBztNAADYAAHkAAC4Bz5lBz0jBzzRAACyAAD-Bz4pBz3NAADcAAHkAACGAAIyAACUB0PlB0GhB0FjB0EnB0BRAACyB0DLAABsAABcAAAoAAAkB0OVB0NZB0MdB0LNAAAyAABWAAF4AACkAACUAAB8B5UhB2RVB1QDB0hBB0aZB0XjAABGB0ZXAACkAAAkB0glB0dXAAB8B0fjAAC4AAAkAAEgB05ZB0kjAACeB04XB0nlAADIB0ppAAGUB03dB02bB0tnAABYB0vLAAHsB0xNAAAeB0zPAAHaB01RAABMAACmAAAcAADsAAAkB1PlB08XAADIB1OjB1NpB1MnB1BPAAFwB1DbAACcB1FdAAGkB1HLAAFuB1JNAAAeB1LRAABMAACoAAAoAACiAAAkAAEgB2EBB1rXB1oZB1VjAABUB1XpAAGUB1ZlAADIB1bnAABYB1ndB1mbB1fLAABQB1hNAAA8B1jPAAAGB1lRAAA-AACmAAAcAAA0B1qjAABUAAAmB1vZB1ujAACeAAAkB2DjB2ClB2BnB2ApB11bAACcB13dAAGkB15LAABQB17NAACMB19PAAAGB1_RAAF0AACoAACiAAAoAACgAAAkB2MXB2HjAABUB2LZB2KlAADIAAC4AAAmB2QZB2PlAAF-AAB8AACkB27DB2cBB2VLAABQB2bXB2YNAAAeB2aZAACkAAAuAAEmB2iLB2fNAAACB2hZAAHsAAAyB26ZB2nPB2mjAAFiAADeB25nB24XB23bB2sNAAAeB22dB21jB2wRAABMB20lB2zpAABoAAD8AAEIAADeAABuAAASAAAOAADuAAAuB3fBB3GRB2_LAABQB3FXB3EZB3DbAAA-AAASAAAuAAEmB3eZB3dnB3ONB3LXAAA8B3NLAABQAAEmB3cXB3bbB3adB3ZlB3YpB3VjAABoB3XLAABQAADeAAD8AAEIAABuAAFGAAFQAAFIAABEB4_XB4wnB4hjB4UbB4HZB36dB3xlB3opAABoB3wLB3vNB3uPB3tRAACoAAD8AACCAAFMAAESB35LB34NB33PB32RAACoAAEIAAD4AAE8AAB6B4GLB4FNB4EPB4DRB4ClB4BpAACmAADsAADyAAECAADwAABuAAEUB4TLB4SNB4RPB4QRB4PlB4OpAACmAAEiAAEgAABEAAEeAAAyAAAuB4gLB4fRB4eNB4dPB4clB4bpAACmAAB-AAD2AAAUAAE-AABaAAASB4vZB4ubB4tdB4sLB4rNB4qPB4pRAACoAADiAADgAAHkAADeAADOAAAcAAAmB4-LB49RB48dB47NB46PB45ZB44bAACoAACSAAEYAADuAAFAAAA0AAD-AAEMB5TZB5SNB5RRB5QlB5PdB5OpB5NLB5MPB5LjB5KnAACmAAAoAAAkAAAOAAEmAAEsAAF4AAB8AAEwAABWAACkB8WVB55DB5gBB5ZNAAAeB5bRAABMB5flB5ejAAC4AACaAADcB5iNAAAeB54lB53jB5mPAAFwB52nB5pRAABMB51ZB5sLAAFuB50XB5zbB5ydB5xpAABoAAEAAAEEAADmAAEoAAEkAADWAACaAADcB6lBB6IRB6DXB5-NAAA8B6CjB6BlAAF0AADcAACaB6HjB6GlAAF0AACgAAAkB6aXB6LNAAA8B6ZZB6YlB6XbB6WdB6VjB6UnB6TpAABoAAEAAAFEAACaAAEEAAFCAADcAAEkB6klB6jnB6ijB6hpB6gNAACMAAFOAAEAAAAkAAAoAACgB8FXB72jB7nnB7YlB7JpB7AbB63ZB6udAABoB62LB61NB60PB6zRAACmAAEEAADwAAE4AAEWB6_LB6-NB69PB68RAACmAAEkAAEaAAI8AAEcB7IRB7HNB7GLB7FPAACmAADmAAEKAAE2AABaB7XbB7WLB7VNB7UPB7TRB7SZB7RdAACoAADsAAEiAAEAAACCAAFKAAEQAAB-B7mLB7lbB7kNB7jPB7iRB7hZB7gdAACoAADyAAEgAAEGAAD6AADcAAD2AAB6B71LB70RB7zdB7yNB7xPB7wZB7vbAACoAACSAAEYAADWAAE6AAA0AAD-AADSB8ERB8DNB8CLB8BPB8AZB7_dB7-bAACoAAAcAADOAAAmAACqAABsAACaAADQB8VlB8UNB8TRB8SpB8RnB8QjB8PLB8OPAACmAAEoAAEqAAAkAAAoAAEsAAEuAABWAAB8AACUCBRBB-UDB9pJB9IhB8pVB8iXB8flAAB8B8hZAACkAAEgB8ojB8lZAABGB8nlAAC4AACgAAAkB83jB8slAAC4B80nB8vpAACGB8xNAACaB8zZAABGAAEgB82ZAABGAAEgB9BnB86lAAIyB88pAACGB9AXB8_dAAF4AADsAAAkB9HXB9ElAAB8B9GZAACkAAAmAAAkB9oVB9RXB9MZAACkB9OdAAF4B9QlAAB8AADyB9dZB9abB9VLAAASB9XdAAGCB9ZjAABGAAAkB9cjAABGAAAcB9hbB9gpAAB-AACiB9nnB9mjB9llAAC4AACgAAAcAAAoAACUB-FhB94VB9xXB9uZAACkB9wlAAB8AAEgB93jB90ZAABGB92lAAC4AACgAAAkB9-XB97ZAACkB99NAABWAAAyB-EnB-DjB-ClAAC4AACgAAAkAAAoB-TVB-OXB-JlAAB8B-NRB-MNAABWAADcAAEGB-SnB-RlAAIyAACgAAAoAACUB_6hB-_JB--lB-bVB-aZAAF-AAAiB-1jB-wnB-fRAACyB-hNAACaB-jLAABsB-lPAACqB-vpB-uXB-tZB-sbB-rdAABoAACsAAAQAAAiAAAMAADkB-yNAACaB-0LAABsAAFUB-5nB-4NAADcAAIoB-9ZB-8NAADcAAIoAAAiAADoB_FVB_EZB_DlAAF-AADoAAAiB_5lB_4NB_3ZB_qnB_pRB_ejB_dpB_WLB_PPAACmB_VXB_UbB_TdAABoAACsAAAUAAAOB_cXB_bbB_adAABoAACsAAASAAEmAADkB_oLB_nPB_mdB_lXB_kbAACoAAAcAAAkAACsAADgAADeAADCB_2dB_1RB_0LB_zPB_yXB_xbAACoAACSAAAoAADuAAEMAADCAAA0AAAiAAE0AADoCAaJCAZVCAYZCATXCASdCABNAAAyCADLAAAuCARbCAGRAABECAIPAAAOCAQjCAPlCAOnCANpAABoAADkAAFUAADoAAIoAAAQAACsCAXlCAWNAAAyAAAMAABwAAAiAACUCBQVCBPNCBOlCBNZCBAnCA_RCA0jCAzpCAsLCAlPAACmCArXCAqbCApdAABoAACsAADmAAEoCAyXCAxbCAwdAABoAACsAAEKAAEqAADkCA-LCA9PCA8dCA7XCA6bAACoAAAcAAAkAACsAACqAABsAADMCBMdCBLRCBKLCBJPCBIXCBHbAACoAACSAAAoAADWAADSAADMAAA0AAAiAADoAAEyAACUCEbDCCYJCB1hCB0jCBZVCBYXAABUAAAKCBznCBulCBdRAACyCBfLAABsCBhPAACqCBtpCBkNAACaCBsXCBrZCBqbCBpdAABoAAAsAAAWAAAqAAAKAADqCByXCBxLAABsAAFYAAAKAACQAABqCCXVCCWXCCRZCCQbCCLdCB8LAAASCB-NAAAyCCARAABECCCPAAAOCCKjCCJlCCInCCHpAABoAADqAACQAAFYAABqCCNLAAASCCPPAAAOAAAsAAAWCCVbCCULAAASAAAqAAAWAAAKAACUCDchCCjVCCiXCCfZCCejAABUAABqCChjAABUAAAmAAAKCDbnCDajCDZXCDKpCDJLCC8lCC7PCC0RCCtNAACmCCzZCCybCCxdAABoAABuAAAWAAAyCC6bCC5ZCC4dAABoAAECAABEAAAWAAC8CDIRCDHNCDGPCDFZCDEbCDDdAACoAADyAAAWAAEgAAC8AAE8AAEIAAC-CDYZCDXbCDWdCDVPCDULCDTNCDSRAACoAAD8AAFMAAC-AAC8AADsAAAWAAEiAAAKAABqAACQCEaVCEZXCEYjCEXnCEIlCD5pCD4bCDvZCDmdAABoCDuPCDtLCDsNCDrRAACmAAEEAAE4AAEOAAAsCD3LCD2NCD1PCD0RAACmAAEkAAD0AAI8AAAqAAAWCEHbCEGPCEFZCEEdCEDLCECNCEBRAACoAAEAAAFKAAEOAADsAAEiAADqAAAWCEWLCEVRCEUNCETPCESZCERbCEQdAACoAADyAAAWAAEgAAD0AADcAAEGAADUAACQAABqAAAKAACUCFBhCFAlCEtJCEsjCErnCEkVCEjXAABUAAAKCEqpCEnNAACaCEpLAABsAAAAAADkAACQAABqCExVCEwZAAF-AAAiCE_nCE-jCE9pCE8LCE7NCE6PCE5RAACmAADCAAC8AAE0AAC-AADkAABqAACQAADoCFjVCFQJCFPXCFOZCFNdCFMbCFJNAAAyCFLLAAASAAAAAAAWAACsAAAiAAAKCFiXCFhjCFgnCFfLCFepCFdlCFcPCFbRCFaNAACmAAEyAADMAAD0AADoAADkAAEOAACQAABqAAAKAACUCKmJCIFDCGIBCF3hCFujCFrlAAC4CFtNAACaAABCCFynCFxNAAE6AABACF2LCF1NAAAAAABAAAA2CGHVCF-NCF7XAABWCF9LAAAAAAAECGCLCGBZAAAuAAAgCGGdCGFnAAGEAAA2AAB0AACUCHMhCGvjCGsnCGTVCGOXAABUCGQRAAFECGSLAABsAAAECGplCGWRAACyCGYLAABsCGaNAACaCGoFCGndCGePAACqCGmbCGlZCGkXCGjpAABoAABKAAAEAAAgAAByAAB0AABQCGrLAABsAAA6CGuLAABsAAA2CHLFCHKNCG1nCG0XAADYAAAkCG3lAADcCHJXCHIRCG7VAAFQCHHLCG-pAAEACHGZCHFdCHEPCHDbAACoAAAcAACKAAA0AAAmAAA2AAA4AAAkAABAAABqCIEVCH_FCHmNCHRXAAFQCHTZAAAyCHXbCHWRAAFGAAIqCHlnCHkRCHjjCHilCHhpCHgLCHfPAACmAAAIAAAEAACiAACgAAAcAAB4AAAoCHqLCHpZAAAuAAAgCHuRCHtbAAFGAAByCH-nCH9jCH8lCH7dCH6bCH5ZCH4XCH3pAABoAABKAAAEAAAgAAByAAB0AAA6AABAAAA2CIDLCICXAAEmAAAKAABQAACUCJ9BCJGhCIlNCIKlAADcCIMjAACaCIkFCIRnCIQXAADYAAAkCIjXCIiRCIVVAAFQCIhLCIYpAAEACIgZCIfdCIePCIdbAACoAAAcAACKAAA0AAAmAAA2AAA4AAAkAADKCJFFCJEjCIrRCIqlAACyAABCCJDnCJClCIzVCIwXAABUCIyLAABsAAAECI1LAABsCJBdCI4PAACqCJAbCI_ZCI-XCI9pAABoAABKAAAEAAAgAAByAAB0AABCAAA4AABAAAAeCJ8VCJhNCJKZAAAyCJgFCJNXAAFQCJRbCJQRAAFGAAIqCJfnCJeRCJdjCJclCJbpCJaLCJZPAACmAAAIAAAEAACiAACgAAAcAAB4AAAoAAAiCJ7FCJmLCJlZAAAuAAAgCJqRCJpbAAFGAAByCJ6nCJ5jCJ4lCJ3dCJ2bCJ1ZCJ0XCJzpAABoAABKAAAEAAAgAAByAAB0AAA6AABAAAA2AAAeAACUCKbFCKMNCKFhCKClAADcCKEjAACaAAC4CKLVCKIXAAFQCKKZAAAyAACkAACUCKajCKThCKSnCKRLAABsAAAAAACICKZVCKYLCKXXAAEmAABWAAAAAACUAABACKljCKkLCKfhAABsCKjVCKiXAAEmAAAKAACUAABQAABqCNChCNBVCLyDCK7BCKwjCKtlAAC4CKvZAABGAAEgCK0nCKzXAABYAAAkCK6XCK3lAAB8CK5NAABWAABAAAAkCLtFCLUZCK_jAACeCLTXCLClAADICLEnAABYCLGpAAGUCLSNCLRRCLQLCLPdCLOPCLNbAACoAAAcAACKAAA0AAA2AAA4AABAAAAkCLsjCLpnCLolCLZXAABUCLnpCLcbAACcCLedAAGkCLmRCLlLCLkNCLjPAACmAAAIAAAgAAAEAAB4AACiAAEgCLrXAABUAAAoAAAmCLxjCLwXAABUAAAKAABqCMqBCMlFCMMZCL3jAACeCMLXCL6lAADICL8nAABYCL-pAAGUCMKNCMJRCMILCMHdCMGPCMFbAACoAAAcAACKAAA0AAA2AAA4AABAAAAkCMkjCMhnCMglCMRXAABUCMfpCMUbAACcCMWdAAGkCMeRCMdLCMcNCMbPAACmAAAIAAAgAAAEAAB4AACiAAEgCMjXAABUAAAoAAAmCMplCMoZAAF-AAAiAADoCM8FCM3jCM0nCMvXAABUCMzlCMyZAACeAACkAAB8CM2XAABUAAAoCM7lCM6ZAAF-AAAmAAC4CNAjCM_XAABUAAAKAABqAACWAABS"⟩

def fixedEdgeWeights : List (List Nat) := [[17, 34, 130, 144, 258, 272, 514, 528], [129, 130, 144, 160], [65], [257, 258, 272, 288], [132], [260]]


end FiniteTopology.R865TenTargetReplay.SplitMixed012_073
