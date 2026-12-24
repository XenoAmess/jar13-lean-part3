module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel01125MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1664, 1920, 1920, 1728, 1856, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 260, 264, 288, 513, 514, 516, 520, 592, 608, 1025, 1026, 1028, 1032, 1104, 1120]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[132], [80, 544, 576, 1056, 1088], [257], [130], [260], [513], [136], [516], [514], [520]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨12492, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨13209, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528554, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529305, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1328, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨530089, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1539, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2565, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨13472, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529568, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨2384, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨530624, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨4617, ⟨[(1,7), (4,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6156, ⟨[(3,7), (4,7), (3,9), (4,9)], [136]⟩⟩,
  .edge ⟨51461, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨94624, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528784, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨577955, ⟨[(4,6), (5,6), (1,7), (2,7), (2,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨610720, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨14502, ⟨[(4,6), (5,6), (2,7), (3,7), (2,8), (5,8), (3,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨63637, ⟨[(4,6), (5,6), (1,7), (3,7), (0,8), (5,8), (3,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨62096, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨578192, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨61593, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨1366, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨626857, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨727200, ⟨[(4,6), (5,6), (2,8), (5,8), (3,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨53513, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨149760, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨694435, ⟨[(4,6), (5,6), (1,7), (2,7), (2,8), (5,8), (3,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82006, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨5130, ⟨[(2,7), (4,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨599040, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨91280, ⟨[(0,8), (5,8), (2,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨2358, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨100661, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨99120, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166400, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨102713, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨169993, ⟨[(1,7), (4,7), (3,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨399360, ⟨[(3,9), (4,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨9414, ⟨[(2,7), (3,7), (3,8), (5,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196614, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨83200, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨147536, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54329, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨49203, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨81968, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8592, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786602, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨789676, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (5,8), (2,9), (3,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨101381, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4444, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [136]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨884905, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨397648, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨99840, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨853, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨659792, ⟨[(4,6), (5,6), (0,8), (3,8), (0,9), (4,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨663888, ⟨[(0,8), (3,8), (0,9), (5,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨788137, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164688, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163845, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨199680, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨49237, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨469002, ⟨[(4,6), (5,6), (2,7), (4,7), (3,9), (5,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨12997, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨283221, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨202762, ⟨[(2,7), (4,7), (3,9), (4,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨278620, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [136]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨545365, ⟨[(4,6), (5,6), (1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (5,10)], [130]⟩⟩,
  .edge ⟨1637, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨561493, ⟨[(4,6), (5,6), (1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨299349, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨294921, ⟨[(1,7), (4,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨86282, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨3078, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨102922, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352522, ⟨[(4,6), (5,6), (2,7), (4,7), (0,9), (5,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨14528, ⟨[(4,6), (5,6), (3,8), (5,8), (3,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨563205, ⟨[(4,6), (5,6), (1,7), (3,7), (3,9), (4,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨301061, ⟨[(1,7), (3,7), (3,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨369162, ⟨[(4,6), (5,6), (2,7), (4,7), (1,9), (5,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨546896, ⟨[(4,6), (5,6), (0,8), (3,8), (3,9), (4,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨284752, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8867, ⟨[(1,7), (2,7), (2,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82691, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨57763, ⟨[(1,7), (2,7), (2,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨299520, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨98307, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨819, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨561664, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨270857, ⟨[(4,6), (5,6), (1,7), (4,7), (1,9), (5,9)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨869289, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (0,9), (1,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨148229, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨661504, ⟨[(4,6), (5,6), (3,9), (4,9), (3,10), (5,10)], [520]⟩⟩,
  .edge ⟨787353, ⟨[(4,6), (5,6), (1,7), (4,7), (0,8), (5,8), (0,9), (1,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨198149, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197429, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨983212, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (5,8), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨6250, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨418060, ⟨[(4,6), (5,6), (3,7), (4,7), (0,9), (5,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨984476, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,9), (2,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨51792, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨467260, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (2,8), (0,9), (5,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨934044, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786636, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨197968, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨53818, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50736, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨98405, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨99669, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨153658, ⟨[(2,7), (4,7), (0,8), (2,8), (3,9), (4,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨4410, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨272396, ⟨[(4,6), (5,6), (3,7), (4,7), (3,9), (5,9)], [136]⟩⟩,
  .edge ⟨84320, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨10432, ⟨[(3,8), (5,8), (3,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84230, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨283696, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨282880, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨85072, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨111264, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨594435, ⟨[(4,6), (5,6), (1,7), (2,7), (1,9), (4,9), (2,10), (5,10)], [130]⟩⟩,
  .edge ⟨332291, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨332080, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332800, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨545331, ⟨[(4,6), (5,6), (1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (5,10)], [130]⟩⟩,
  .edge ⟨283187, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨545840, ⟨[(4,6), (5,6), (0,8), (2,8), (2,9), (4,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨545024, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨100870, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨270506, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨320058, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (2,8), (1,9), (5,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨271370, ⟨[(4,6), (5,6), (2,7), (4,7), (2,9), (5,9)], [132]⟩⟩,
  .edge ⟨333830, ⟨[(2,7), (3,7), (3,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨50435, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨279305, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨280121, ⟨[(1,7), (4,7), (0,8), (2,8), (1,9), (2,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨270650, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (2,8), (0,9), (5,9)], [132]⟩⟩,
  .edge ⟨561459, ⟨[(4,6), (5,6), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨299315, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163939, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨871580, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (5,8), (2,9), (3,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨660067, ⟨[(4,6), (5,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9), (3,10), (5,10)], [130]⟩⟩,
  .edge ⟨397923, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨788892, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,9), (3,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨148323, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨160192, ⟨[(4,6), (5,6), (3,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨176832, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434794, ⟨[(4,6), (5,6), (2,7), (4,7), (2,8), (3,8), (1,9), (5,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨168554, ⟨[(2,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨168281, ⟨[(1,7), (4,7), (0,8), (3,8), (0,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨594224, ⟨[(4,6), (5,6), (0,8), (2,8), (0,9), (4,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨789706, ⟨[(4,6), (5,6), (2,7), (4,7), (3,8), (5,8), (2,9), (3,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨201020, ⟨[(3,7), (4,7), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨103433, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨201740, ⟨[(3,7), (4,7), (2,9), (4,9), (2,10), (3,10)], [136]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨151820, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨50774, ⟨[(2,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨165382, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨198960, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨9376, ⟨[(2,8), (5,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165472, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨271468, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (2,9), (5,9)], [136]⟩⟩,
  .edge ⟨161936, ⟨[(4,6), (5,6), (0,8), (5,8), (3,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434700, ⟨[(4,6), (5,6), (3,7), (4,7), (1,9), (5,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨802960, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨403456, ⟨[(4,6), (5,6), (3,9), (5,9), (3,10), (4,10)], [520]⟩⟩,
  .edge ⟨919952, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (3,9), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨853392, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (2,9), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨870828, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (5,8), (0,9), (3,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨852128, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨286976, ⟨[(4,6), (5,6), (0,9), (5,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨952010, ⟨[(4,6), (5,6), (2,7), (4,7), (3,8), (5,8), (1,9), (2,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨336176, ⟨[(4,6), (5,6), (0,8), (2,8), (0,9), (5,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨270684, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (3,8), (0,9), (5,9)], [136]⟩⟩,
  .edge ⟨787866, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (5,8), (0,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨211104, ⟨[(4,6), (5,6), (2,8), (5,8), (3,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨178339, ⟨[(4,6), (5,6), (1,7), (2,7), (2,8), (5,8), (3,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨112805, ⟨[(4,6), (5,6), (1,7), (3,7), (2,8), (5,8), (3,9), (4,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165203, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595974, ⟨[(4,6), (5,6), (2,7), (3,7), (3,9), (4,9), (2,10), (5,10)], [132]⟩⟩,
  .edge ⟨562179, ⟨[(4,6), (5,6), (1,7), (2,7), (2,9), (4,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨166915, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨300035, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨199171, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨338016, ⟨[(4,6), (5,6), (2,8), (3,8), (3,9), (5,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨951196, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,9), (1,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨596064, ⟨[(4,6), (5,6), (2,8), (3,8), (3,9), (4,9), (2,10), (5,10)], [260]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333920, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨855232, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (3,9), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨983242, ⟨[(4,6), (5,6), (2,7), (4,7), (3,8), (5,8), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨210112, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164662, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨660576, ⟨[(4,6), (5,6), (2,8), (3,8), (2,9), (4,9), (3,10), (5,10)], [260]⟩⟩,
  .edge ⟨885658, ⟨[(4,6), (5,6), (2,7), (4,7), (0,8), (5,8), (0,9), (1,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5228, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [136]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398432, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨300133, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨147510, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨398342, ⟨[(2,7), (3,7), (2,9), (4,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨418876, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (2,8), (2,9), (5,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨393228, ⟨[(3,7), (4,7), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨283734, ⟨[(2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨2659, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(2,7), (4,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨303616, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨852166, ⟨[(4,6), (5,6), (2,7), (3,7), (3,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨336387, ⟨[(4,6), (5,6), (1,7), (2,7), (1,9), (5,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨83541, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨984777, ⟨[(4,6), (5,6), (1,7), (4,7), (3,8), (5,8), (1,9), (2,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨284726, ⟨[(2,7), (3,7), (0,8), (2,8), (3,9), (4,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨52277, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨177347, ⟨[(4,6), (5,6), (1,7), (2,7), (3,8), (5,8), (2,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨169065, ⟨[(1,7), (4,7), (2,8), (3,8), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨197459, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨149045, ⟨[(1,7), (3,7), (0,8), (2,8), (1,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨332118, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨150576, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨397622, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (4,9), (3,10), (4,10)], [132]⟩⟩,
  .edge ⟨332389, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨397829, ⟨[(1,7), (3,7), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨52307, ⟨[(1,7), (2,7), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨100960, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨84563, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨301155, ⟨[(1,7), (2,7), (2,8), (3,8), (3,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨148742, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨594533, ⟨[(4,6), (5,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (5,10)], [130]⟩⟩,
  .edge ⟨104553, ⟨[(1,7), (4,7), (2,8), (3,8), (3,9), (4,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82789, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨61893, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨53852, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨148832, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨935370, ⟨[(4,6), (5,6), (2,7), (4,7), (3,8), (5,8), (0,9), (2,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨55385, ⟨[(1,7), (4,7), (0,8), (3,8), (3,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨281177, ⟨[(1,7), (4,7), (0,8), (3,8), (1,9), (3,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨659973, ⟨[(4,6), (5,6), (1,7), (3,7), (1,9), (4,9), (3,10), (5,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789193, ⟨[(4,6), (5,6), (1,7), (4,7), (3,8), (5,8), (1,9), (3,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨168460, ⟨[(3,7), (4,7), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨209573, ⟨[(4,6), (5,6), (1,7), (3,7), (2,8), (5,8), (1,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨328505, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨330345, ⟨[(1,7), (4,7), (2,8), (3,8), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨327788, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [136]⟩⟩,
  .edge ⟨395785, ⟨[(1,7), (4,7), (1,9), (3,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨395578, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (3,9), (3,10), (4,10)], [132]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨920227, ⟨[(4,6), (5,6), (1,7), (2,7), (2,8), (5,8), (1,9), (3,9), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨278586, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨819363, ⟨[(4,6), (5,6), (1,7), (2,7), (2,8), (5,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨821952, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (3,9), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨854723, ⟨[(4,6), (5,6), (1,7), (2,7), (3,8), (5,8), (1,9), (3,9), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨88154, ⟨[(2,7), (4,7), (0,8), (3,8), (3,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨201050, ⟨[(2,7), (4,7), (0,8), (3,8), (0,9), (4,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨209603, ⟨[(4,6), (5,6), (1,7), (2,7), (3,8), (5,8), (1,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659766, ⟨[(4,6), (5,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9), (3,10), (5,10)], [132]⟩⟩,
  .edge ⟨160166, ⟨[(4,6), (5,6), (2,7), (3,7), (2,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨920736, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (3,9), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨394857, ⟨[(1,7), (4,7), (2,8), (3,8), (1,9), (2,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨917696, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨546870, ⟨[(4,6), (5,6), (2,7), (3,7), (0,8), (2,8), (3,9), (4,9), (0,10), (5,10)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BeIZAnzXANOjAAFlAABWAE9hACOLAAJNAACiAALVAACCAArDAAOFAABaAAQHAACMAASnAADEAAiJAAVRAAFGAAXdAABkAAdTAAaBAAF4AAcfAABQAACYAAhBAAgfAAC4AAAeAAEWAAqdAAlRAAA-AApbAAoPAAFoAADaAAFkAACOABRRAAuJAAFGAAwdAAA-ABEFAA9BAA0fAACAAA2TAAASAA8bAA5PAAFoAA7nAADEAAFSAAGiABDTABAfAABQABCHAAAgAACYAAAOABQHABLfABITAABQABKBAABUAAAOABPTABOBAAAcAACEAAFCAACOABrTABUfAABQABaFABXBAAASABZHAAAgAACYABqJABnbABePAAFoABkBABhHAAAcABjnAADEAADaABmdAABkAAEUABpdAABkAAFeAAA2ACNBACGbABvPAAFoAB7FAByfAACAAB6dAB1HAAAgAB3JAABkAB5nAADEAAFmAAAeACFJAB-dAABkACEfACBHAABUACDnAADEAADaAAAeAAA2ACMfACJFAACAACLHAABUAAEQAAGiAAAOADMDACRVAACCACZTACUBAAF4ACWfAABQACYHAACMAACYACbHAACMACvdACeRAAA-ACgFAABaACkNACjJAABeAAAKACubACtBACsJACpPAAFOACrnAADEAADaAAAKAACSAAFMADBBACyfAAC4ADAbAC_JAC-RAC3NAAAYAC5nAADEAC7FAABaAC9PAABmAADaAAAeAADgAAGiADLJADKbADJRADGNAAAYADIFAABaAACSAAEWAAC-AAEYADOVAACCAEaHADzTADSfAABQADoRADVFAAAgADnNADYJAAAYADiPADbbAACkADdnAAAaADfBAAAcADhdAAA-AABiADkdAAA-ADmBAAAcAABiAAAAADqBAAAcADydADxJADuNAABeADwFAAAgAAAAAAAKAAEUAEJRAD2dAAA-AEGNAD5JAAAYAEBPAD8bAACkAEAfAD_BAABUAAAOAADgAEFBAEEfAABUAADgAAAOAEIFAAAgAAAAAEZBAEMfAABUAEYbAEVNAEQPAACkAEUJAETdAABeAAAeAAAKAEXFAAAgAAAAAAGiAAAOAE8bAE3JAEiNAEfPAACkAEhnAADEAABoAEknAADEAE2PAEndAAFOAExBAEwFAErTAAASAEtRAABmAEvfAACAAAAeAAAAAE1TAE0fAABQAACYAAAOAABoAE7dAE6RAAA-AAAKAAHyAAEQAI5fAHAdAFBRAAA-AF7JAFENAABeAFcLAFHVAAG6AFVDAFKBAABiAFMnAADEAFOHAADmAFUbAFRPAAFOAFTFAAGUAADaAABGAFXTAABQAFbBAFaHAABUAAGgAAAOAFwFAFfBAACAAFhTAABQAFrDAFkHAAAgAFqbAFnPAAFOAFpnAADEAAFcAAC-AFvbAFuHAAAgAAGgAAGmAF6HAFzTAABQAF5DAF2VAABEAF4BAABUAACSAAAAAAHqAF9TAABQAGpLAGWVAGBNAAAQAGHBAGEDAAF0AGGHAABUAAGgAGRbAGKPAAAUAGQFAGNHAAAgAGPDAACcAAGgAAB2AGVHAGUDAABEAAGmAAC-AGkDAGZnAADEAGjPAGibAGdNAACkAGfBAAFqAGhFAAAsAAB2AABGAAFYAGoBAGnHAABUAAGgAAAOAG3BAGsHAABUAG2bAGvnAADEAG1PAGyNAACkAG0FAACAAAHqAAFcAAFiAG_bAG-HAG9VAG8DAABEAAC6AAAKAAHmAAFiAH0HAHDBAABUAHFTAABQAHdDAHIVAABEAHcRAHTJAHMNAAAYAHOLAADoAHQnAADEAHSFAAAgAACSAHbLAHWNAADOAHYnAADEAHaFAAAgAAGoAABkAABcAHzRAHqNAHhJAAAYAHlPAHkbAACkAAGmAHpLAHoVAAAQAAAOAABkAHsFAAAgAHyVAHxLAHwJAAAKAABCAAAAAAAOAACyAI4DAH3nAADEAIVVAIILAH7NAAAQAH9FAACcAIHPAIAbAAAUAICBAAF0AIGRAIFJAAAKAACOAAFeAADaAIKFAACcAIUNAITPAIObAACkAISRAIRJAAAYAABkAAFeAAFcAAHqAItLAIsbAIjPAIaNAACkAIcBAAFqAIiRAIfFAAAsAIhJAABmAACOAABcAIrJAIqRAInFAABKAIpNAAAYAADaAABcAAFSAABGAI3JAI2bAI1PAIyNAACkAI0RAABmAABcAAFcAABGAABkAAGgALJdAI8nAADEAKIHAI_FAAAgAJvLAJOVAJDNAAAQAJFDAABEAJNPAJIbAAAUAJMBAJLTAAAcAAGiAAC4AAGkAJaDAJRJAADmAJZTAJUNAADOAJWRAAA-AJYBAAAcAADkAAB0AJubAJlNAJePAACkAJkBAJhJAABeAJjRAAA-AAFYAAC4AJtBAJsPAJpJAAFOAJrRAAA-AAA2AAGkAAC4AABGAKHPAJ8bAJzNAACkAJ7BAJ2JAAFOAJ4RAAA-AJ6TAAAcAABOAADiAKGTAJ_BAAAcAKFNAKCJAABeAKERAAA-AAFiAADiAAGiAAFcALIDAKvLAKaVAKNNAAAQAKPFAACcAKZPAKSbAAAUAKYBAKVJAAG6AKXRAAA-AAFkAACYAADaAKubAKlPAKeNAACkAKgFAAAsAKkBAKjTAACwAAB0AACYAKnRAAA-AKtJAKqFAAGUAKsNAABeAADaAAFYAABGALHPAK-bAKzNAACkAK9FAK2RAAA-AK4JAAFOAK8TAK7BAAASAACYAABOAAHqALGVALBRAAA-ALFTALEBAAAOAACYAAGiAABGAAFcAAGgAMPHALsVALdLALONAAAQALQDAABEALcBALTTAAAcALbbALWPAAAUALYFAAAgALanAADEAAGkAAGiAAC4ALfDAABEALrBALiTAAAcALqJALpRALmNAAAYALoFAAAgAAAAAAAeAABkAAC4AMORAL9JALwNAAAYAL8TALzBAAAcAL1nAADEAL7DAL4LAADoAL6FAAAgAADiAAC4AAB0AMNTAMABAAAcAMMLAMDnAADEAMFFAAAgAMLNAMKPAMJbAACkAABGAAFSAACEAABkAAB0AABcANNDAM2LAMfVAMUNAAAQAMWFAACcAMeJAMZRAAAKAMdTAMcBAAAOAACYAAAeAACOAM1RAMsJAMjnAADEAMrbAMmNAAAYAMoFAABKAMqPAABmAADaAABGAM0TAMzBAMwNAAGeAMyFAAASAACOAACYAAB0AABcANMJANFRAM6NAAAYANEFAM9nAADEANDBANAVAACcANCTAAASAAB0AACYAAHqANLTANKBANJVAAAOAABcAACYAAAeAABkAAGgAbcNAUNFAOkLAOHhANUlAAGAANWDAAAAANYVAAAQANyBANbfAADiANdTAAASANxbANgPAACkANoRANjJAAAYANldAADsANnnAAF-AAFSANwdANrJAABkANtHAAAgANvnAAF-AAFmAAAeAAGiAOARAN1JAAAYAN3nAAF-AN9bAN6PAACkAN8dAADsAAFSAN_HAAAgAAEQAOGTAODfAAHEAOFHAAAgAACYAAAOAOJVAAAQAOLDAAAAAOVBAOOHAAAgAOUlAORfAACoAOTTAAASAAB0AAGgAOXHAAAgAOjlAOedAOdTAOcfAAC2AAC4AAAOAOiTAOhfAAC2AAC4AAAOAAGgAQ4JAPddAOolAACuAO-BAOrfAACEAOtTAAASAO9bAOwPAACkAO6hAOzDAABCAO1RAAAYAO3nAACsAO5HAAAgAABoAO8nAACsAAFcAAGiAPODAPBhAABCAPJPAPEbAACkAPGnAAAaAPIVAACcAABGAPLHAAAgAPNnAACsAAFcAPYPAPRbAACkAPTHAAAgAPXTAPWfAADUAACYAAC-APaHAAAgAPcnAACsAABoAPfRAAAYAQNlAP4fAPjBAACoAPlTAAC2APrDAPoVAACcAPqhAAESAABcAPzPAPubAACkAPyVAPxhAAEAAACyAAAOAP3VAP2hAAEAAACyAAAOAP-DAP7hAAESAP9VAACcAABcAQCBAQBTAAASAAAeAQMVAQJPAQGbAACkAQIhAAEAAAC4AQLhAAEAAAC4AAEUAQ3bAQQPAACkAQSHAAAgAQmBAQhhAQaDAQXfAAC4AQZTAAASAAAeAQgnAQdfAACmAQfTAAASAAAeAABoAQlDAQkVAACcAABcAAGgAQwhAQvTAQufAQrDAAEKAQtnAAC8AABoAACYAAEWAQ2DAQ1TAQ0VAACcAABcAAEWAAGgAAFeASqlARthAQ8DAAESARWBAQ_fAACoARNbARCPAACkAREHAAAgARGVAAEAARMRARJdAAD0ARLTAAASAADgAAAKARPVAAEAARVRARSTAAASARUdAAD0AADgAAAKARYVAAEAARkbARbPAACkARjRARedAAD0ARiTARhfAAC2AABiAAAOAAAKARsRARrTARofAAC2ARqdAAD0AABiAAAOAAAKASPbARwHAAAgASAfARzTAAC2AR_dAR2RAAD0AR4PAACkAR6BAACoAR-DAR9VAACcAAAKAAC6AABkASOdASDRAAD0ASFPAACkASNTASIBAAASASMDASLVAACcAAAKAAC4AABOAABkASlVASaBASTfAACoASVTAAASASZRASYdAAD0AABkAABOAScDAACcASkfASfTAAC2ASjRASidAAD0AABkAAC6AAC4ASpRASodAAD0AABkAAAKASsHAAAgATiDATLhASwVAACcAS-BASzTAAASAS1fAAC4AS9bAS4PAACkAS8dAS7RAADwAAAKAADgAAGiATCTATBfAAEKAACYATKbATFPAACkATJdATIRAADwAAAKAAEYAAC-ATNVAACcATbPATQbAACkATaRATVTATUnAAAaAABGATZfATYnAAAaAABGAAB0AAAKAThRATgdATfnAAEIAAFcAABkAAAKAT8bATlPAACkAT7nATyBATxdATqfAACmATwhATtRAAEIATvVAABGAAAKAAGgAAHyAT6dAT1RAAEIAT5TAT4fAAC8AACYAAC6AAHyAABoAUMRAULdAUGBAUBfAAAiAUFPAUETAAASAAGiAAEMAUKTAUJfAAAeAACYAAC-AAHyAAEaAWNLAVWhAURlAAGAAU7dAUUJAABkAU6HAUpfAUYRAADsAUaTAAHEAUcVAAAQAUkPAUfnAAAaAUhBAAHOAUjDAADOAAAOAUmBAAHOAUoDAADOAAAOAUrVAAAQAUtDAADOAU5TAU2PAUxnAAAaAUzbAACkAU1BAAAcAACAAU4BAAAcAACAAAFEAAGaAVVHAVIfAU_TAAHEAVBVAAAQAVDBAAHOAVHRAVGDAADOAAAOAADCAVKVAAAQAVMDAADOAVURAVTTAVQnAAF-AVSBAAAcAACAAAFEAAHKAAGaAVYVAAAQAWMDAVlTAVcBAAGeAVkfAVflAAC2AVhnAAC8AVjHAADOAAGaAACAAWBRAVoJAAAYAV2bAVrPAACkAVzlAVudAAD0AVyBAVxfAAHIAAB0AADIAV1HAADOAAGaAWAfAV_nAV6HAADOAV-lAV9BAAHIAADIAAGaAABGAAB0AWLdAWEHAADOAWKlAWJBAWIfAAHIAAB0AADIAAGaAABcAABaAX7lAWwdAWRRAAD0AWTJAACuAWlTAWWfAAC2AWkBAWjVAWaDAAAOAWgPAWdbAACkAWfhAAEAAABaAWihAAEAAABaAAAKAACAAWvVAWohAAEAAWuDAWtBAWsfAAF2AABOAADKAABaAAAKAXYTAWzfAAC2AXXBAXEDAW3hAAD8AW5VAAAOAW_PAW8bAACkAW-nAAAaAABGAXDJAXCRAAAYAABcAABkAXWJAXPPAXIRAAAYAXKbAACkAXOVAXNhAAEAAABaAAHKAXTVAXShAAEAAABaAXVRAAAYAAHKAAGUAACAAXmVAXbhAAEAAXlDAXkJAXfRAAAYAXjBAXifAAF2AAAeAADCAABkAABaAXyRAXpJAAAYAXxhAXwDAXvBAXufAAC4AADgAAG2AAGUAABkAX6BAX5fAX4hAX3DAAC4AAHKAABcAAAeAADCAbbHAZoJAYzdAYYfAYBTAADUAYDBAAHaAYJhAYGVAAD2AYIDAAH6AAAOAYTPAYMbAACkAYOnAAAaAYSDAYRVAABEAABGAABaAYXDAYWVAABEAADIAABaAYohAYbRAAAYAYdVAAD2AYnBAYgTAAAcAYmbAYjPAACkAYlDAAH6AAFEAAGiAACAAYqnAACsAYyBAYxPAYubAACkAYwTAAAcAAGiAAFcAACAAY1RAAAYAZNTAZAVAY5BAAAcAY_fAY8hAAB0AY-DAABEAABaAACAAZMbAZDPAACkAZLhAZGBAAAcAZKfAZJDAACeAAHKAACAAABcAAFeAZbVAZabAZRPAACkAZZBAZWhAZVfAAE8AAAeAZYDAABEAABaAADCAAFeAZnbAZmBAZfPAACkAZlhAZkDAZjfAAC4AAAeAAHKAABcAADCAAFeAawhAZ9VAZsDAABEAZ8dAZ1fAZwRAABcAZyTAAB0AZ0BAAE8AAC6AZ3RAABcAZ7TAZ6BAAAcAACAAAGIAAGUAavRAaSdAaHfAaCTAAAeAaEBAAA8AaGDAACaAAAOAaRBAaKTAAAcAaQbAaNPAACkAaPDAACaAAFEAAGiAACAAaiTAabPAaWBAAAcAaafAaZDAACeAAGUAACAAadBAAAcAahfAagDAACeAAGUAACAAaufAapPAaoBAanDAAC4AAGUAAG2AatBAasDAAC4AAGUAAG2AADgAAAKAbadAbJRAbAfAa1nAAEIAa3BAAA8Aa_PAa6bAACkAa-DAa9VAABEAABGAABaAAFcAbIBAbDTAAAcAbHVAbGDAABEAABaAAB0AACAAbTTAbOPAbNbAACkAAFiAbSVAbRDAABEAABaAAAKAbZbAbYDAbXVAABEAAAKAABaAAFiAABkAAGaAhkFAdNDAcihAbhlAAESAcBfAbkBAAC4AbmTAAEKAboHAAAgAb4dAbrnAAFwAbtVAACcAb3LAbwRAADwAbyJAABkAb2PAb1bAAAsAAB6AADGAAIGAb6VAACcAcALAb_RAb-JAABKAABeAAEWAAIGAcRRAcEdAADwAcQJAcHLAABKAcJVAACcAcPTAcMBAAASAcOHAAAgAACYAAFKAABeAcZTAcUVAACcAcWBAAASAcYHAAAgAACYAcbVAACcAchLAcgdAcfJAABkAAB-AAAeAAFKAckVAACcAdMLAczJAcoRAABKAcydAcrlAAGsActnAAIKAcxbAcwPAAAsAAIIAABGAABcAdLRAdKdAdBfAc4BAAAiAc6lAAD0Ac8nAAEIAdAPAc_bAAAsAABGAAIIAdDlAAD0AdJTAdGBAAASAdIHAAAgAACYAAB0AABeAADcAACiAe9BAdqfAdRlAACoAdTHAAAgAdphAdWnAACmAdoPAdZVAABsAdnbAdcLAAFsAdidAdfJAAAuAdhRAAAiAAAKAdmJAdlRAABmAAHWAABeAAEQAAIIAAGgAdsTAAASAeQlAd9RAdwdAAD0Ad8JAd3LAd0hAAD-Ad2VAAAKAAB0Ad7VAd6hAAEAAACiAAFKAABeAeHVAeGJAeDLAeCdAADyAAAeAeFhAAEAAACiAAB-AePJAeOLAeNhAeMdAABkAAAeAAB0AAFKAAB-AeSHAAAgAe8bAe7hAemVAejPAeYLAAAUAeeJAebRAABmAeddAABIAAAeAeidAehRAABcAAB-AABeAelnAABGAAIIAe6LAe1RAeuPAerJAABmAetdAAAkAABeAe0nAexJAAE2AezdAAEIAABeAAFgAe5JAe4dAABkAAAeAAB-AAFKAAGgAAGiAf_lAfgRAfBdAAD0AfNLAfMJAfFhAAD-AfHVAAAKAfLTAfKfAAC2AAC4AAAOAABeAfffAfQTAAC2AfeJAfZPAfUHAAAgAfYVAfXhAAEAAACiAAAOAfdVAfchAAEAAACiAAAOAABeAAEgAfwfAfjTAAC2AfvVAfsLAfnhAAEAAfrJAfqdAADyAACyAAG0AfuhAAEAAACiAAAOAf2VAf1LAf0hAAEAAAC4AAEgAf-JAf9LAf8hAf7dAABkAAEUAAC4AAEgAAFuAgBHAAAgAgrLAgqhAgfVAgUdAgHRAABcAgNbAgKPAAAUAgMnAABGAAIIAgPJAABkAgTTAgSfAAB0AACYAAC-AgabAgXPAAAUAgZnAABGAAIIAgeRAgdJAAAKAABeAAFeAgpTAgofAgjnAAC8AgnPAgmbAAD4AAEQAAIIAACYAAAOAAGgAhJTAhIfAhHhAgwnAAC8AhGPAg9dAg0RAAAeAg6JAg3VAAB0Ag5bAAAwAAEQAg8VAAB0AAAKAhFJAhAVAAB0AhERAhDbAABmAAEQAAHWAABeAABoAACiAACYAhjfAhihAhhVAhgbAhXdAhQnAABGAhWPAhTJAABIAhVRAABcAAC6AABoAhfJAheRAhbPAABmAhdnAABGAABoAAEWAABeAAC-AAAOAACiAACYAnCLAkvJAi6lAh9RAhqhAAD-Ah8DAhtdAAD0AhvVAAAKAh3BAhyHAADoAh0fAAEeAh2TAAC6AAB0Ah7TAh6fAAC2AACAAADIAABaAiTVAiAdAADyAiKTAiDfAAC2AiJBAiGDAAAOAiIhAAEAAABaAACAAiMhAAEAAiSDAiRBAiQfAAF2AAAeAADCAABaAitDAieTAiXfAAC2AidBAiahAAD8AicdAAEEAABcAACAAimhAihdAABkAilBAikfAAC4AAAeAADCAisdAirBAiqfAABiAAB0AADIAABcAi1TAiwfAAC2Ai0hAizdAABkAAHKAABaAi5hAi4dAABkAAHKAABaAkuHAjTRAi-DAADoAjShAjBVAAAKAjJfAjETAABOAjGnAAE2AjIBAABSAAAOAjLnAAE2AjRTAjQPAjPBAAAcAACAAAIIAAFEAABaAkDVAjodAjdfAjYTAADgAjahAABkAjcDAABEAABaAjfnAAEGAjnPAjibAAAUAjmBAjlTAAAcAAGiAACAAAIIAj2TAjrDAABEAjvPAjubAAAUAAFeAj1hAjyfAAB0Aj0BAAAcAACAAABaAkCbAj5PAAAUAkBBAj8DAABEAkAhAj_fAAE8AAAeAABaAADCAAFeAkbTAkSdAkPfAkIDAADeAkMPAkLhAABkAABaAkOhAABkAABaAkRBAAAcAACAAkaDAkZhAkWBAAAcAkYfAACeAACAAABcAAHKAkldAkehAABkAkkDAkjfAkiBAABiAADIAAB0AABaAktDAksfAkrhAkqBAAC4AADCAABcAAAeAAHKAAGaAnBdAlaRAkzlAAD0AlZHAlIhAk_fAk4VAABcAk6DAACaAk8TAAAeAk-BAAA8AAAOAlBVAABcAlDDAACaAlHTAlGBAAAcAACAAAFEAlYDAlLVAABEAlNnAAEIAlTTAlQBAAAcAlSfAAAeAACAAlXfAlWBAAA8AADIAAB0AABaAAGaAmkVAl9lAluTAlffAAC2AltBAliDAAAOAloPAllbAAAUAlnnAAAWAAB6AlsbAlrhAAEAAABaAABmAACAAlwhAAEAAl8DAl3PAl0bAAAUAl2nAAAWAAB6Al7BAl6fAAF2AAB-AAB2AABaAmjHAmQPAmFTAmCnAAAWAmEbAAAUAAB6AmHbAAAUAmPfAmKDAABEAmOBAmNhAAE8AABaAAB2AAB-AmaTAmTDAABEAmZhAmWfAAB0AmYBAAAcAACAAABaAmifAmdDAABEAmhhAmgBAAE8AAB2AABaAAB-AAGaAnADAm_hAmylAmtTAmqBAAD8AmsfAAC2AACAAmxBAmwfAAC4AAB-AAB2Am-HAm5TAm2BAAAcAm4fAACeAACAAm9fAm8BAAC4AAB2AAB-AAGaAADcAAA2AABeAnyhAnxDAnclAnHVAAEAAnNTAnKBAAD8AnMfAAC2AACAAnVRAnQdAAD0AnUBAnTfAAC4AAFKAACSAnbJAnaBAnZfAAC4AAFKAACSAAAKAnwHAnfVAABEAnlTAniBAAAcAnkfAACeAACAAnvfAnsRAnpdAACaAnrBAAC4AACSAnuBAAC4AACSAAFKAAGaAAAAAACiBENVAuglAn3hAAEAArXLApsDAn7HAABEAozRAn-JAAAKAoAdAAD0AoSNAoDjAAGQAoLfAoGBAAF2AoITAAC2AoKFAAAAAAASAoNFAAAAAoRBAoQTAAAOAABQAACAAokfAoVTAAC2AoXBAAF2AofPAoabAAAUAoeFAodjAAGWAABeAAASAojFAoijAAGWAABeAAASAoyTAonBAAAOAoxFAouPAorbAAAUAotjAAGWAABeAowjAAGWAABeAACEAADUApNTAo2fAAC2Ao4BAAAOAo-NAo7jAAGQAo9FAAAAAACAApMJApBdAADyApLFApIPApFbAAAUApHjAAGWAAA-ApKjAAGWAAA-AAAiAAAYApZNApQjAAGQApYdApTFAAAAApXBApWfAAF2AABQAAASAAA-AprJApcdAADyApqfApfBAAF2AppFApmPApjbAAAUApljAAGWAAA-ApojAAGWAAA-AAASAAAeAAAYAqWTApvfAAC2AqVBApyHAAAcAp-dAp1JAADyAp3RAAD0Ap9NAp6jAAGQAp8FAACSAABaAAAYAqMjAqBNAAGQAqDFAAHAAqLJAqIPAqHRAAAKAADwAqKRAAAKAADwAABCAqURAqPJAAAKAqTNAqSFAACSAABaAABeAAA-AAC4AqudAqZRAAD0AqbJAADyAqtNAqejAAGQAqsFAqnPAqibAAAUAqmBAqlfAAGSAABQAAF4AqrBAqqfAAGSAABQAAF4AABaAAAYArIjAqxNAAGQArDFAq-BAq1fAACAAq9JAq6PAq5RAAAKAAAeAq8RAAAKAAAeAADUArCJArBRAAAKAACyAAHGArHJArGRAAAKAADwAABCArWRArVFArMJAAAKArUNArTBArQHAAGOArSfAAGSAABQAAF4AABeAABaAAA-AsvTArafAAC2AsARArddAAD0ArxBArwJArhHAAAcArpNArkjAAByArmFAAB2AroDAAAOAABaArvjArsFAAHAAruDAAAOAAAAAACiAABkAr_DAr-JAr5NAr2FAAA2Ar4jAAByAACAAr9FAr8jAAGWAACiAADiAABkAAC4AsYBAsNjAsEFAAHAAsGDAAAOAsMNAsLJAsKdAABeAADwAABKAAAAAsXNAsQDAAAOAsWFAsVJAsUdAACKAAA-AAFGAABaAACiAskFAsjDAscjAAGWAsiNAshJAsgdAAGcAAA-AAFGAACiAAC4AsuDAstJAssNAsrdAsqjAABeAACAAAAiAADiAABMAAC4AtZRAsydAAD0AtGNAtFJAs2jAAByAs-DAs5FAAA2As9BAs8fAAF2AABQAAASAtEFAtDBAtCfAACWAABQAAF4AABaAABkAtQDAtPfAtKBAAF2AtOjAtNFAAGWAAASAACiAAHEAtYBAtXFAtWfAtVjAACAAACiAAHEAAAAAAGeAtzDAtofAtdBAAF2AtnFAtgjAAGWAtmNAtlJAtkdAAGcAAA-AAFGAACiAAASAtyNAtxjAtsFAAGWAtwJAtvdAABeAAAeAABOAABQAAHEAuVBAuOJAuHNAuAdAt9FAt6jAABeAt8fAACEAABQAt_jAABeAABaAuGFAuFjAuEfAACAAAAeAAA-AADwAuNfAuMFAuLjAACAAACiAAAAAAHEAuUjAuTFAuSfAACAAABOAABKAAFGAufNAueFAudJAucdAubjAABeAAF4AACyAAC6AAASAAGeA56HAzrTAw-RAulBAAAcAv7LAuoJAAAKAvkjAu7NAusfAAFKAuudAAHWAu2PAuxbAAAUAuzDAABEAu1hAACiAAC4Au4hAACiAu6DAABEAAC4AvDdAu-hAABcAvADAABEAvCfAAAeAAC4AvVPAvMfAvHhAAB0AvJDAABEAvLFAAHiAABCAvODAABEAvQbAAAUAvUFAvThAAE-AAC4AACEAvdfAvYhAAB0AvaDAABEAvcFAAHiAABCAvfDAABEAvjhAviFAAE-AACEAAC4AvoPAvnbAAAUAAFUAvwdAvrhAABcAvtfAAAeAvvDAABEAAC4Av6NAvzDAABEAv1FAAGOAv5fAv4hAAB0AABaAACAAABeAwXhAv-fAAB0AwMjAwBdAABcAwJJAwENAADcAwGDAABEAwIFAAE-AAAAAwLDAABEAABiAwODAABEAwQdAABcAwWJAwVNAwUFAABuAACAAAEgAABiAwxNAwqJAwhjAwcfAAB-AwenAAB4AwgDAABEAAC4AwjFAABuAwpfAwmnAAC8AwoDAABEAABaAACAAwwdAwtfAAAeAwvDAABEAAC4AABkAw9jAw6fAw1dAAAeAw3DAABEAw5FAAHiAAAAAw8DAABEAAC4AACiAyeLAxBBAAAcAxnfAxcjAxFNAAFKAxHhAAB0AxTPAxKnAAAWAxMbAAAUAxODAABEAxSdAxRJAADgAAAYAAFeAxbJAxWdAADgAxYDAABEAxaFAAHiAADwAAAYAxmbAxfPAAAUAxldAxiJAADgAxknAAC8AAFWAAA-AAFUAyHbAxqPAAAUAx8jAxxNAxuhAACiAxwDAABEAAC4Ax5hAx0FAAE-Ax4JAx3dAABkAAAiAAAYAx7DAABEAAC4AyGFAx_NAAGOAyFJAyEdAyDnAAEGAAIIAAA-AAAYAACAAydjAyUNAyLFAAGOAyTdAyOJAABeAyQDAABEAyShAACiAAC4AAAiAycdAybJAyYDAABEAyahAABkAAC4AAAYAAFeAAFUAy-hAyhfAAB0AyjBAAAcAyvjAymFAAE-AyoDAABEAyuJAytdAysNAABeAAAAAAAiAABKAy9dAy8bAyzDAABEAy7NAy6FAy3PAAACAy5nAABGAAH0AACAAAEgAAFUAAA-AzgNAzVJAzCDAABEAzMdAzJfAzGFAAHUAzIjAABeAABaAzLBAAAcAAC4AzUFAzTjAzQBAAAcAzSfAAHiAAC4AAA-AADwAzXDAABEAzfjAzeFAzbBAAAcAzdfAAHiAAC4AABKAAFGAzqjAzjDAABEAzpFAzmfAAHiAzoBAAAcAAC4AAAAAACiA2vRA1aLAzvJAAAKA0VdA0IjAzzhAABcAz1DAABEAz3NAAHWAz_PAz6bAAAUAz-BAz9fAAA8AAGiAAGmA0FBA0CfAAA8A0EFAAFAAAEKA0HFAAFAAAASA0UbA0LPAAAUA0NhAABcA0PDAABEA0TBA0SfAAA8AABQAAF4AAFUA0zNA0kjA0ZFAAGOA0bnAAGKA0jBA0efAAGyA0iPA0hbAAAUAAGiAAFSAAASA0ybA0nPAAAUA0pFAAGOA0xBA0sDAABEA0whA0vfAAE8AABQAABaAAASAAFUA1JPA02bAAAUA1IfA05DAABEA1BhA1AjA09BAAE8A0_FAAE-AAASAABeA1HBA1GjA1FFAACAAABCAABeAAGmAADUA1ZfA1YjA1NDAABEA1ThA1QBAAE8A1SFAAE-AAASA1XBA1WFAACAAABCAAHGAABeAADUA2ChA1dDAABEA1zjA1wNA1hJAADcA1jdAABcA1tBA1mfAAE8A1sbA1pPAAGGA1rnAABGAAFSAAGiA1vFAAE-AAASA1yFAAE-AAAAA2BfA12BAAE8A2AbA15nAABGA1_NA1-PA19FAAACAAASAAHwAAGeAAFUAABQA2kNA2FDAABEA2ZjA2OJA2JFAABuA2NBA2MfAAE0AAEKAAASA2YdA2VBA2SfAAA8A2UFAAFAAAEKA2XFAAFAAAASAABkA2jBA2ifA2ddAAA8A2hJA2gFAABuAABaAABkAABQAAF4A2mDAABEA2uBA2tfA2sjA2rFAACAAAAAAACiAAHEAAGeA5LbA3-LA2zPAAAUA3ljA3CNA23FAAGOA3BBA26fAAGyA3AdA29hAACiA2_DAABEAAEKAAAeAAASA3kJA3NhA3GdAABkA3MfA3JBAAE8A3LFAAE-AAASAAAeA3PDAABEA3dBA3WfA3TFAACAA3VdAABgAADwA3cFA3bdA3anAAEGAAH2AAAeAAEKA3jFA3idA3hnAAEGAAH4AACyAAASAAAYA39dA3wJA3vfA3qBAABgA3shAABkA3uDAABEAAF4AABQA38NA3zFAAGOA37BA32DAABEA36hA35fAAE8AABQAABaAAASAAAYAAA-A4chA4BDAABEA4RBA4EfAAE8A4QjA4NNA4IFAAE-A4MJA4LdAABeAAAeAABKA4PFAAE-AAAAAABQA4bFA4UjAAE-A4aNA4XPAAACA4ZnAABGAAHwAAGeAAASA4eDAABEA5ANA45FA4yBA4tJA4odA4lfAACEA4njAABeAABQA4sfA4rjAACAAAA-AAAeA4xjA4wfAACAAABOAAFGA44JA43jA42dAABeAACyAAF4AAC6A4_jA4-JA49dAABeAADwAABKAABaA5KBA5JJA5IfA5HFA5GjAACAAACiAAAAAAHEAAAYAAGeA55jA5oLA5VNA5QFAAGOA5UfA5TBAAGyAAASAAGiA5nfA5eBA5ZDAABEA5dJA5cdAABgAAFeAAAYA5mJA5hDAABEA5lhA5kdAABkAAFeAAGmAAAYAAGiA5yhA5rDAABEA5vBA5ufAAE8AAGiA5xFAAE-AAASA54NA53JA52dAABeAAFeAAFiAAF6AAFUBCKbA8_LA5-PAAAUA6ynA6BhAABGA6xDA6WBA6FTAAAOA6HfAAFyA6VjA6KNAAGKA6QJA6NRAAAKA6PdAAEGAAAeA6UdA6TRAAEIAAAYAADUAABQA6sjA6ZNAAGKA6jJA6cdAAEGA6eRAAAKA6iTA6hfAAC8AACYAAEWA6ndA6mRAAEIAAAYA6rTA6qfAAC8AACYAAHcA6wTA6vfAAC8AACYAAHsAAGgA8INA7fjA7MJA63hAACiA7LDA66FAAAAA7EBA69RAAAKA6_fAAEgA7BTAAAOA7DdAABeAAAeA7GRAAAKA7KTA7JfAAFKAACYAAASAAGgA7OhAACiA7eDA7XBA7SFAAAAA7WRA7VdAAHWAAFSAAEoA7ZFAAAAA7dRA7cdAAHWAAFSAAEoAAGgA8HFA72BA7rJA7kTAACSA7qfA7nDAAAAA7phAADiAAGgAABQA7tTAACSA71RA7wDAAAAA70hA7zdAABcAAFSAAGgAAFWA8GTA7_JA7-fA77dAADgA79RAAAKAAA-AACYA8FRA8EfA8DdAAAeAAFSAACYAAFWAAHsAAGaA8oJA8fTA8UhA8NfAAB0A8TjA8SBA8RFAADIAADaAACYAAIIA8eDA8djA8cFA8ZBAAAOA8bfAAFEAACYAADaAAIIAAGgA8nBA8mjA8lFA8kfAACAAAH2AADaAAIIAAHgA8-jA89FA84TA8xBA8uDAAAOA8whAADIAAGgA83fA80DAAFEA82hAAB0AAGgAACYA88BA87fAACAAAH2AAHgAADaAAIIBADhA9oTA9DfAAB0A9nBA9GDAAAOA9YFA9JjAADIA9TJA9QPA9NRAABmA9PdAABIAAA-A9SnAABGAABoA9XRA9WdAABcAAHyAAHuA9iJA9bnAABGA9hPA9gjA9fNAAGGAAAAAAGaAABoA9mdA9lRAABcAABKAAHyAACYA_ajA-fNA96RA9tJAADcA9vdAABcA95DA92BA9zPAAGGA91nAABGAAFSA94FAABaAAASAAHyA-WBA-JDA9-fAAC4A-IdA-BFAABaA-DJAABeA-FPAAGGA-HnAABGAAEoAAAeA-RJA-MdAABeA-OPAAGGA-QnAABGAABoA-TPAAGGA-VnAABGAABoA-edA-ZJAABeA-dDA-cFAABaAAASAAC6AAEWA_JBA-2DA-jfAAC4A-tdA-mRAABcA-onAABGA-sPA-rJAABIAAAYAAH2A-1JA-wnAABGA-0PA-zRAABmAAAeAAH2AADUA_EJA-5nAABGA_DPA-8RAABmA_CFA-_dAABIA_BfAACAAAAeAAAAAABoA_IdA_HRAABcAAAYAAHyA_RdA_MRAABcA_QDA_PFAABaAAASAAGeA_ZJA_UnAABGA_YPA_XRAABmAAEWAAHgAAHcBACBA_vRA_edAABcA_qJA_hnAABGA_jPAABmA_pNA_oDA_nFAAA2AAGaAABoAAIIA_uDA_tfAAC4AABQAAHyA_9JA_8fA_zDAAC4A_7FA_6dA_3PAABIA_5nAABGAABoAAA-AAGaAABQBABDBAAfAAC4AABQAAHuAAHsBCJDBB2NBBJjBAuBBAVfBAKTAAAOBAQRBANJAAFuBAPdAAEUAABkBASPAAGwBAUnAAFyAAFcBAhJBAcRBAZnAAB4BAbPAABmAAFcBAeTAAAOBAgdAABeAAAeBAtdBAqRBAlFAAHKBAnPAAEsBApnAAEIAAFcBAsTAAAOAABOAABkBA8RBA1JBAynAAB4BA0PAABmAAFcBA7dBA4PAAEsBA6nAAEIAAFcAABkBBETBBDfBBAPAAEuBBCnAAC8AAFcAACYBBIJBBHdAABeAAEWAAHmBBfBBBeFBBVRBBOJAAA2BBUdBBRfAAEUBBTTAAAOAABQAABkBBXTAAAOBBdfBBcJBBbdAACEAAA-AAFGAABQAAGaBB1FBBsRBBjPAABYBBrfBBqTBBndAAAeBBpJAAA2AABkAAHsAACYBB0TBBzJBByfBBxdAAFCAAA-AACYAAFGAAHsAAGaBCATBB_FBB-jBB7fAAFEBB9BAAAOAACYAACiAAHqBCIBBCHjBCGfBCFFAACAAAHqAAHEAACiAAHoAAGgBDaTBC9RBC8jBCrLBCQJAAAKBCYNBCVBBCUFAACSAADqBCXfAAFKAACYBCqFBCfBBCcDAAAOBCehAADIAAGgBCpfBCidAAAeBCkDAAFEBCoPBCnhAAB0AAGgAADuAACYAADqBCzhBCyFBCvBAADIBCxfAAB0AACYAADqBC7DBC6FBC3fAAFEBC5BAAAOAACYAADqAAGgAAFUBDZjBDYFBDFDBDCBAAAOBDEfAAFEAACYBDPLBDOhBDJNAACiBDNJBDMdAABkAAFeAAAYAAGgBDXhBDWJBDTBAADIBDVfAAB0AACYAAEaAAGgAADqAAFUBEMjBELBBEGRBD5NBDoLBDhJAAAKBDnfBDkDAAEgBDmhAACiAAGgAAGiBDyDBDxfBDsJAAFuBDudAAEUBDwhAAC4AABkAAGiBD4hBD1JAADcBD3dAABcAAHyAAGgBEFfBD-DBD9FAACAAADqBECLBEBFAACAAADqBEEFAACAAAAAAAGiBEKfBEJFAACAAADqAAGiAAC-AAFUBTFRBLgTBF_lBESdAAD0BFAJBEphBEWLAAD-BEoNBEZjAAByBEhBBEcHAAAcBEeDAAD8BEgFAAB2AACcBEjfAAC2BEnFBEmDAAG4AAF0AACAAAAQBE_jBEsNAAByBEufAAC2BE4BBExHAAAcBEzFAAHABE3DBE2LAAC6AAAQAACcBE-FBE9LBE8DAAG8AAC4AAAQAABsAACCBFohBFDfAAC2BFPBBFGDAAD8BFOFBFJjAAHABFNNBFMLAAG-AAG6AABeAACcBFhDBFcLBFXNBFUFAAAABFWjAACiAACABFbFBFajAABaAABeAACEBFgFBFfjAABaAAG6AAGuBFnLBFmNBFljAACiAAF0AAHCAABiBF-jBFrfAAC2BF1BBFuFAAHABF0NBFzLBFyDAAEmAACcAABkAAD2BF9FBF8NBF7LBF6DAAAAAAC4AABkAAD2AABsAACCBILHBHSjBGdJBGQNBGFFAABuBGHfAAB-BGJnAAB4BGPDBGMhAAH8BGOBAAAcAABsAACcBGcLBGTDAADoBGbFBGWhAAE6BGYBAAAcBGafAAHiAAC4AACcAAAQBGpdBGgFAAFABGoDBGjhAACaBGlfAAAeBGnBAAAcAABsAACcBG_hBGsBAAAcBGyfBGvDAACeBGxFAAHiAACcBG6LBG1NAACiBG5DBG4FAABaAACEAAHCBG-DBG9FAABaAAGuAABiBHRNBHCBAAAcBHKfBHJLBHGDAAEyBHIFAAHiAACcAABkBHQLBHPDBHOFAAAAAABsAAC4AABkAAD2BIKhBHVBAAAcBHxfBHYdAAAeBHmJBHbLAABOBHfPBHebAABmAAFUBHlNBHkbBHjnAAC8AAIEAAFIAAAQBHwLBHpDAACeBHvbBHsPAAD4BHunAAC8AAFSAAFUAAG6BIJDBH8LBH1JAADoBH3dAACaBH7NBH6FAAAAAACAAABeBH-dAACaBIIJBIDPBICbAABmAAFUBIHNBIGFAABuAACAAAAQAAG6AAF0AACCBJVnBI4jBIjNBIQJAAB4BIcDBIZBBIULAAEkBIWdAAEIBIYhAAD6AABkBIbfAAC8AACYBIedAAEIBIiLBIhhAACiAAGgAAHyBI3LBImdAAEIBIwJBItDBIqBAAC6BIsfAAC8AACYBIvhAAE2AAGgBI2FBIzBAAHeBI1fAAC8AACYAACOAAAQBJUhBI7dAAEIBJJJBJIbBI_fAAC8BJHBBJGFBJDLAAE2BJFNAAB2AAAQAAGaAACYAAFUBJTFBJSLBJRNBJOBAAHMBJQfAAC8AACYAABeAAG6AAGaAACCBKnPBKebBKBhBJqLBJbfAAD4BJpBBJmFBJfjAAHkBJhJAABmBJjNAACIBJldAAAkAABeBJoDAACwAACcAACYBKANBJ1jBJufAAEuBJ0BBJxDAAH-BJzFAACIAACcAACYBJ_FBJ4BAACIBJ6JAABmBJ-dBJ9fAAAeAACYAAG6AAGaAAAQBKdjBKQNBKFfAAEuBKPBBKODBKJLAACwBKLJAABmBKNdAAEsAABkAAGgAACYBKcDBKbLBKUBAACwBKWJAABmBKadBKZfAAAeAACYAAD2AAAQAAGgAACCBKmhBKlFBKkjBKjDAABaAAEQAAFUAADqAABGBLVLBLMNBK7hBKsjAACiBK6FBKzBBKwJAAB2BKydAAHQAAFSBK5fBK2JAABOBK4dAAAeAAFSAACYAAGaBLLDBLKjBLDJBLABAAC6BLCfAAB-AACYBLJdBLGBAAEqBLIfAAAeAACYAAFSAACCAAGgBLUhBLTFBLSjBLRDAABaAAE4AAIIAADaAAGCBLfNBLejBLdDBLchBLbFAABaAABqAAFcAABoAAIEAAAQBQqhBOHLBMOlBLlJAAD-BLndAAD0BL9DBLyNBLrFAAAABLxBBLufAAC4BLwjAACiAABQAAASBL8fBL1HAAGgBL3BAAC4BL7FBL6jAABaAABeAAASAADUBMNFBMGNBMBjAACiBMFBBMEfAADiAABQAAAOBMMfBMLBBMKjAACAAABeAAAOAADUAACcBNSjBMtJBMgDBMTFAABaBMVHAADoBMXnAAE2BMfBBMaNAACiBMePBMdbAABmAADqAADaAAASBMiNAACiBMsFBMlHAAE6BMrbBMoPAABmBMqnAAE2AAE4AAEQAACcBM_FBMwDAABaBM-BBMzfAACABM1NAACiBM9dBM8bBM5PAAAkBM7nAAEIAAH2AAGiAADUAAAOBNRBBNQDBNDfAAC4BNNdBNMbBNHPAAAkBNJNAACiBNLnAAEIAAH2AAGiBNPNAACiAADUAACcAAASBOGfBN5BBNkJBNXDAAC4BNZHAABSBNjFBNcnAAE2BNibBNfNAADiBNhPAABmAAE4AAEQAACcBNydBNnDAAC4BNxbBNqPAAAkBNwFBNtNAADiBNvnAAEIAAIIAACcAAFUBN4NBN1FAADiBN3DAAC4AACcAABeBOFHBOEDBN9JAADoBN_dAACaBODNBOCFAAAAAAASAABeAAAOAAHsAABQBQpNBOulBOLdAAD0BOdJBOOjAAByBOWFBORDAAG4BOVBBOUfAACWAABQAAAOBOcDBObBBOafAAC4AABQAAASAACcBOtjBOmDBOhFAABaBOlBBOkfAAC4AADgAAASBOsBBOrFBOqfAACAAADgAACcAAAOAAG6BQAjBPNJBO-FBOzHAABuBO7bBO2nAAB4BO4DAABaBO6PAABmAABoBO9DAABaAAEQBPIbBPBnAAB4BPHDBPEHAAH8BPGPAABmAABqAACcBPMHBPLDAAH8AACcAADqBPnDBPgdBPRHAACaBPbBBPUFAABaBPabBPXPAAEsBPZnAAEIAABqAADqBPfbBPeFAABaAAASAAC-BPmfBPjBAAC4BPlFAABaAAASAADgBP_BBP4dBPzbBPyFBPtHAAFABPvPAAEsBPxnAAEIAABoAACcBP3HBP2FAAFAAACcAAEQBP-HBP9fBP8FAACAAACcAADgAAHyAAAOBQeBBQdbBQcfBQRdBQOFBQHJAACEBQJHAAA8BQLPAAHSBQNnAAEIAAIEBQQHAAA8AAGaBQbJBQUPAABmBQYFBQXnAACUAAIEBQaDAAC4AACcAAG6AABQAAFUBQoHBQnDBQidAACaBQmJBQlFAABuAAASAAG6AAAOAAHsAAAQBTEjBSFNBRSJBQvlAAByBRHbBQynAAB4BQ8FBQ1HAABuBQ7DBQ4LAAAABQ6PAABmAAFcAAGgBRGBBRFDBREfBRBLAAEgBRDPAABmAAFcAAB0AACcAAASBRLDBRKnAAB4AABGBRRHBRQBBRPfAAE0AAB0AAAOAAEQBR0dBRVlAAD0BRzfBRkBBRZFAACABRjDBRcLAAEgBRenAAEIBRiPBRhbAAEsAABGAAFcAACcBRyDBRxFBRubBRpPAAEsBRrLAAAABRtnAAEIAAFcBRwnAAEIAABGAAASAAAOAAB0BSEfBR9BBR8LBR5DAAEgBR7FAACAAACcAABkBSDDBSCLBSBFAAAAAAASAABkAAAOAAB0BTDLBS0DBSbdBSKlAAD0BSMnAAEIBSafBSTBBSSPBSRbAAC0AABGAAGCBSZFBSYPBSXbAAICAABGAAGCAAASAAB0BSzJBSklBSfFAAG8BSjBBSifAAEeAAB0AAASBSunBStfBSoPAAAmBSqBAAEcBSsFAAIAAAASAAB0BSyPBSxbAABmAABGAAGCAAD2BTCFBS9lBS4dAAD0BS8BBS7fAACAAAB0AAAOBTBBBTAfAACAAAB0AAAOAACcAAAQAACCBalTBYkhBV3DBT8lBTLBAAD8BTNfAAC2BTrLBTaFBTRNAAAABTZJBTUHAAGgBTWdAABkBTYjAABaAAA-AAAYBTqdBTdJAABkBTlPBTgHAAGgBTkNBTjjAACiAACAAAAYBTpNBTojAACiAACAAAAYAAAiBT7NBT0FBTvjAABaBTzJBTydAABCAAA-AAAKBT6dBT5JBT4jAABeAACAAAAKAAAiAAAQBVKjBUjLBUANAACiBUQBBUDfAAC4BUFFAABaBUPJBUIHAAAcBUObBULnAAD6BUNPAACwAADaAADqAAAYBUiJBUTdAABkBUffBUebBUXHAACeBUZFAABaBUbPAAD4BUdnAAC8AADaAAFeBUhFAABaAAAiAAAYBUlFAABaBVJNBU2fBUzbBUqBAAC4BUyJBUtPAAEuBUvHAACeBUxnAAC8AABqAAAKBU1HAACeAADqBVEBBVBbBVAJBU7HAAAcBU9PAAH-BU_nAAD6AABqAAAKBVDHAAAcAADqBVIdBVHJAABeAAAKAAAiAAAQBV2dBVhJBVOLAABkBVYfBVRnAAC8BVXPBVUHAACeBVWbAAAwAAFUAAIEBVgNBVbFAABCBVfHBVeBAAAcAACAAAGaAAAQBV1bBV0LBVpBBVmPAACwBVonAAD6AAFWBVvfBVsPAAD4BVunAAC8AAFWBVzFBVyNAAAAAAAYAACAAAAKAAFUAAA-BYjFBWglBV7fAAC2BWPBBWGNBV_LAAG-BWBjAAHABWFJBWEdAACKAAA-AAAKBWIjAAHABWOJBWNLBWMdAABkAAA-AAAQAAAYBWfjBWYNBWTLAACiBWXJBWWdAABeAAEUAAAKBWeJBWdLBWcdAABkAAEUAAAQAAAYAAF0BX0jBXHLBWkNAACiBW0fBWxbBWoBAACABWwJBWrPAAD4BWtHAAHiBWvnAAC8AAE4AAAYBWzHAAHiAAEQBXCBBW_bBW-JBW5HAAAcBW7PAAHkBW9nAAHeAAE4AAAYBXBHAAAcAAEQBXGdBXFJAABkAAAYAAEUBXzJBXWfBXLHAAHiBXVbBXUNBXPBAACABXRPAAEuBXTnAAC8AABoAAAQAAEQBXkBBXjNBXgbBXbHAAAcBXdnAAHeBXfPAACIAABoBXiHAAAcAAEQAAAQBXqbBXpNBXodAABeAAEUAAAQBXyPBXxdBXwHBXvNAABeAAAQAACYAAEUAAFIAAAKBYQJBYPdBX4LAABkBYEPBX9fBX8bAAAwAAFUBYDBBYCNBYBbAACIAAFUAAAQAAF0BYObBYNnBYIfAAC8BYMBBYLNAACQAAAQAAF0AAIEAAFIAAA-BYiLBYhNBYgbBYZBBYWPAACIBYYnAAHMAAFWBYffBYcPAAD4BYenAAC8AAFWAAF0AAFUAAAYAAAKAACcBakjBZpFBY8lBYpfAAC2BYrBAAHABY7dBY0JBYvNAABeBYzLBYyDAAGUAAC4AAAQBY6NBY5LBY4DAAAAAAC4AAAKAAAYAABcBZodBZLNBZAJAABeBZKLBZDDAAAABZJHBZGBAAAcBZIfAAHiAAC4AAGgAAAKBZnLBZWnBZPfAAC8BZRBAAHeBZVDBZUJAAGUAAAYAAC4BZmPBZhHBZafAAHiBZcBAAAcBZgDBZfJAAGUAAAYAAC4BZlDBZkJAAGUAAAYAAGgAAGCAAAQAABcBaHNBaGdBZtJAABeBaFLBaEDBZ5fBZylAAC2BZ0nAAC8BZ4PBZ3bAAEuAABGAAFYBaDBBZ8nAAEkBaCbBZ_lAAEmBaBPAACwAAFYAABGAABsAACcAAAKAABcBajJBaiLBahDBagdBaVfBaOlAAC2BaQnAAC8BaUPBaTbAAAwAABGAAGCBafBBaYlAAEEBaanAAECBaePBadbAACwAABGAAGCAABsAABcAACcAAAQAAAYAACCBdLhBcMLBbbDBbAjBarNAACiBa_JBaudAABkBa4lBaxHAAGgBa3fBa0BAAC4Ba2FAABaAAASAAAeBa-fBa7BAAC4Ba9FAABaAAASAAAeAAAYBbOlBbNfBbEBAAC4BbMFBbHNAAAABbLJBbKdAABkAAA-AAAYAAASAABQBbadBbZfBbSBAAC4BbYFBbVNAAAABbXJAABkAAAYAAASAABQAAA-BcLFBb0jBbfNAACiBbplBboJBbnBBbkfAACABbmdAABkAAAeAAAOAAAYBbzBBbsfAACABbybBbxJBbwdAABkAAAeAAAYAAGiAAAOBcKfBb_lBb6NBb5BAADiAAAOBb-JBb9dAABkAAA-AAAYBcJbBcIBBcDNAADiBcHJBcGdAABkAAA-AAAYAAAOAAFUAABQAACcBc2DBcbjBcaNBcRFAABaBcZBBcUfAAC4BcYJBcXdAABeAAAeAAAKAAASAAAQBc1NBc0dBcnlBcmJBchFAABCBclBBckfAAC4AABQAAASAAAKBczbBcsBBcrfAAC4AABQBcyFBcxHBcwJAABCAAAKAAHsAAASAAFUAAA-AAAQBdKBBdJJBdINBdBjBdAFBc9dAABeBc_fAACAAAAeAACcBdHFBdGdBdFfAACEAABQAAA-AACcAAAQAAAKAAAOBeHjBeGdBdtNBdQJAABeBdsLBdZDBdUFAAAABdYfBdXBAAEgAAASAAB0BdrFBdglBdfBBdefAACAAAB0AAAOBdmbBdlBBdkfAACAAAB0AAAOBdqBBdpfAACAAAB0AAAOAACcAAAKBeFLBd4DBd3JBd2fBdzBAABiBd1FAAGUAAASAAB0AAAYBeEFBd_lBd-BBd9fAACAAAB0AAAOBeDBBeCfAACAAAB0AAAOAACcAAAQAABcAACCCUeXB4FVBpORBhvTBfKhBePjAACCBeRdAABcBerNBeULAAAQBeiDBeXFAACcBedlBeaBAAAOBecfAAB0AACABefBAAAOBehfAAB0AACABekJAAAYBemfAAB0BeqBBepFAAASAAGUAABiBfJJBeuLAAAKBfCDBexFAACcBe9lBe4bBe1BAAAOBe3fAAB0AACABe6BAAAOBe8fAAB0AACABe_BAAAOBfBfAAB0AACABfIFBfFfAAB0BfHBAAASAAEgAAAAAABeBgKLBfhDBfOBAAAOBfQJAAAKBfSNAAAQBfajBfVFAACcBfXdAAA-BfZfAABQAACEBfcFAACcBfgdBfffAAAeAACAAABeBf9jBfkNAAAQBfmdAAA-Bf0lBfpbAAFUBfxBBfsFAAASBfuHAAHsBfwJAAAKAABCBfzfAABQAAC4Bf2JAAAKBf8FBf5BAAASBf7fAABQAAC4AABCBf_NAAAQBgJFBgCBAAASBgIfBgFJAAAKBgHdAAAeAABeAAC4AABaBg8DBgNFAACcBgljBgQfAABQBgclBgTbAAFUBgVBAAAOBgbNBgYJAAAYBgadAAA-AABkAADiBgiNBgfJAAAYBghdAAA-AABkBgkBAAAOAADiBg7NBgylBgpBAAAOBgxfBgsbAAGiBguJAAAYBgwdAAAeAABkAACABg0JAAAYBg2BAAAOBg6fBg5dAAAeAABkAACAAACiBhYjBhLlBhAdAAA-BhCfAABQBhKBBhFFAAASBhJNBhIJAAAYAABkAAAAAAC4BhNfAABQBhXBBhQFAAASBhWNBhTJAAAYBhVdAAA-AABkAAAAAAC4BhuNBhbJAAAYBhtdBhklBhffAAAeBhjBBhiFAAASAABaAAC4BhsHBhnfAAAeBhrBBhqFAAASAABaAAC4AAGgAABkAACiBjxhBhyjAACCBiuFBiRNBh2JAAAYBh4LAAAQBh6DAACcBh8dAABcBiIfBh_BAABsBiHlBiGnBiDPAAGCBiFbAABGAACwAAECAAEEBiQlBiPnBiMPAAGCBiObAABGAAAwAAC8AAC2BiTdAABcBitJBiWLAAAKBiYDAACcBikfBibBAABsBijnBiebAABGBiilBihPAAFYAACwAAEmAAEkBislBirnBioPAAFYBiqbAABGAAEuAAC8AAC2AABeBjclBixdAABcBjPNBi0LAAAQBjGnBi3PAAGCBi9HBi6DAAGgBi8JAAAYAAGUBjFfBjEBBjBDAAC4BjDJAAAYAAGUAAAcAAHiBjOfBjNBBjKDAAC4BjMJAAAYAAGUAAHeAAC8BjbJBjSLAAAKBjaDBjVHAAGgBjZBBjYfAAC4AAHiAAAcAAAAAABeBjwfBjvBBjgdAABcBjoJBjjNAAAYBjlLAAAKBjnDAAC4AAAABjuNBjrLAAAQBjtDAAC4AAGUAABeAAHAAAC2BmfDBj0FAACcBl4lBkljBkKJBj5LAAAKBj7NAAAYBj9bAAFUBkFBBkAfAAF0BkEPBkDnAAFWAAC8AAD4BkJPBkInAAFWAAHMAACIBkMdAAA-BkkLBkZPBkQbAAFIBkSnAAIEBkYfBkVBAAF0BkXNAAAQAACQAAC8BkhfBkcBAAF0BkeNAAAQBkgbAAFUAACIBkjbAAFUAAAwAABkBlTLBkoJAAAKBlGfBk5BBk0bBktPAAFIBkvdAAEUBkxHAACYBkzNAAAQAABeBk2NAAAQBk4dAAEUAABeBk7NAAAQBk_bBk-HAAEQAAAcBlFHBlEnBlDPAABoAACIAAHeAAAcBlSHBlJbAAEQBlLNAAAQBlRBBlQPBlPnAABoAAC8AAEuAACAAAHiBl3NBlofBlbBBlYdAAEUBlaJAAAYAABkBlfbBleHAAEQAAAcBlhJAAAYBlnHBlmPBllnAAE4AAHeAAHkAAAcBlsbBlrHAAEQAAHiBl2BBlvJAAAYBl1PBl0HBlznAAE4AAC8AAHiAAD4AACAAACiBmefBmLBBl8jAAF0BmENBl_JAAAYBmBLAAAQBmDdAAEUAABkBmKLBmHJAAAKBmJdAAEUAABeAACiBmVNBmUjBmPJAAAYBmRLAAAQBmTdAAA-AABkAAHABmdLBmcjBmZJAAAKBmbdAAA-AACKAAHAAAG-AAC2BoblBnOjBmjdAAA-Bm5JBmmbAAFUBmoLAAAKBm0BBmvfBmsFAACABmuNAAAYAAAABmzPBmynAAFWAAC8AAD4Bm4PBm3nAAFWAAD6AACwBnNLBnEfBm9NAAAQBnDFBnAHAAGaBnCBAACAAAAcAABCBnMnBnHPAAIEBnLHBnKbAAFUAAAwAACeAAC8AABkBn2LBn1FBnSNAAAQBnmfBnZBBnWdAAAiBnYJAAAKAABeBndbBncHAADqAAAcBnfJAAAKBnlHBnkPBnjnAABqAAD6AAH-AAAcBnqbBnpHAADqAACeBn0BBntJAAAKBnzPBnyHBnxnAABqAAC8AACeAAEuAAC4AABaBoaNBoLBBn6JAAAYBoKdBn_fBn-FAAAiAABaBoBbAAFeBoJHBoIFBoHPBoGnAADaAAC8AAD4AABaAACeAABkBoZfBoYFBoPJAAAYBoXHBoSbAADqBoWnBoVPAADaAACwAAD6AAAcAABaAAC4AACiBpNBBpMfBovLBogNAAAQBooFBojdAAAiBolJAAAKBonjAACAAABeBoujBorJAAAKBotdAAA-AABCAABaBpBFBoydAAAiBpAJBo5PBo2NAAAYBo4jAACAAACiBo_HBo8NAAAYBo-jAACAAACiAAGgAABkBpLNBpEJAAAYBpKHBpJdBpIjAAA-AABaAABkAAGgAAAAAAC2AAD8Bw0TBrrhBpSjAACCBqSNBpVLAAAQBplDBpYFAACcBpelBpbBAAAOBpdfAAB0AACABpkdBphBAAAOBpjfAAB0AACAAAD0Bp_dBpoJAAD2Bp4lBpvnBpsPAAGCBpubAABGAABmBpxfAAB0Bp3PBp2BBp1FAAASAAIAAAEcAAAmBp-FBp7BAAASBp9fAAB0AAEeAAG8BqRlBqQnBqDfAAB0BqLBBqGFAAASBqIPAAGCBqKbAABGAAICBqNPAAGCBqPbAABGAAC0AAEIAAD0BrGJBqldBqWfAAB0BqeBBqZDAAAOBqbLAABkBqdFAAASAAAABqgLAABkBqkDBqjFAACcAACAAAEgBrFlBqofAAB0Bq4BBqrDAAAOBqtFAAASBqxbBqwnAABGAAEIBq3PBq2LBq1nAAFcAAEIAAAAAAEsBrEFBq7DAACcBrDLBrCnBq_PAAFcBrBbAABGAAEsAAEIAAEgAACAAAD0BrqlBrTbBrQDBrLHAAEQBrNBAAAOBrPfAAB0AAE0BrSnAABGAAB4BrpnBrgFBrXBAAASBrZDAACcBrbfAAB0BrfLBrePAAFcAABmAAEgBroHBrjDAAGgBrnLBrmPAAFcAABmAAAAAABuAAB4AAByBuPLBruNAAAQBtqlBsZjBr8BBrzHAAHsBr1DAAAOBr7dBr4JAAG6Br6FAAASAABuAACaBr-bAAFUBsAfAABQBsMdBsDJAAG6BsLPBsIFBsHDAACcAAC4BsKnAAIEAACUAABmBsQFBsPHAAGaAAA8BsYJBsXHBsWPBsVnAAIEAAEIAAHSAAA8AACEBtNJBs0DBsdBAAAOBsldBsgHAAHyBsifAADgBskFAACcAACABsrbBsoHAAEQBsqFAACcAAFABstFAACcBszHBsyPBsxnAABoAAEIAAEsAAFABs8dBs3fAADgBs7BBs6FAAASAABaAAC4BtMHBtDBBtAbAAC-BtCFAAASAABaBtLFBtGbAADqBtKPBtJnAABqAAEIAAEsAABaAACaBtdFBtUbBtRHAADqBtTDAACcAAH8BtcnBtXDAACcBtbHBtaPAABqAABmAAH8AAB4BtpHBtibBthDAAEQAABaBtonBtnDBtmPAABoAABmAABaAAB4AABuBuOdBt9JBtujAAG6Bt2DBtxBAAAOBtzFAACcBt1fAADgAACABt8FBt5BAAASBt7fAADgAAC4AABaBuNjBuGFBuBDAACcBuDBAAASBuFfAABQAAC4BuMDBuJBAAAOBuLfAABQAACWAAG4AAByAAD0BwJlBvGjBuTfAABQBuhBBuWHAAHsBuYDAAAOBugJBufdBucNAABeBueFAAASAAAAAACaAADoBu3JBuqdBulNAABeBupFBuoDAACcAAC4AADiBu2DButbAAFUBu1PBuwFAACcBu0NBuznAAIIAAEIAADiAAAkAAC4BvFDBvEHBu7FAACcBvDnBu-bAAEQBvCNBvBPAAE4AABmAADiAAE2AABSAAC4BvsJBvbFBvKBAAASBvMDAACcBvafBvRdBvQNAADUAACiBvTbAAGiBvZPBvYNBvXnAAH2AAEIAACiAAAkAAC4BvrDBveBAAAOBvqfBvpNBvidAADUBvkbAAGiBvoPBvnnAAH2AAEIAAAkAACiAACAAABaBv6DBv5NBvwFAACcBv4HBvzbAAEQBv3PBv2nAAE4AAE2AABmAAE6AACiBwIFBwHHBwGnBv_BAAASBwFNBwCPAADaBwEbAADqAABmAACiAAE2AADoAABaBwzJBwydBwdDBwOFAACcBwWNBwRfAADUBwTBAAAOBwVjAABeAACABwcjBwZBAAAOBwbfAABQAADiAACiBwpNBwgfAADUBwoHBwnBBwkFAAASBwmjAABeAABaAAC4AAGgBwxFBwsBAAASBwwfBwvjAABQAACiAAC4AAAAAAD0AAD-B2WlB0LHBzCnBxxPBxELBw7NAAAQBw9jAAIEBw_DAABoBxBhAAFcBxDFAABqAABaBxONBxHhAAGCBxJFAADaBxLjAAIIBxNDAAE4AABaBxghBxRDAAGgBxTjAACCBxbJBxWdAAFSBxaBBxZfAACYAAAeAAEqBxfBBxefAACYAAB-AAC6BxwjBxjFAAGaBxrBBxmfAACYBxqJBxpdAAFSAAAeAABOBxvJBxudAAFSAAHQAAB2AACiBx7bBx0hAABGBx2FAADqBx4jAAFUBx6DAAEQAABaByZhBx-jAACCByMNByBDAAGgByDLAAAQByLBByKJByHdAAD2ByJfAACYAAAeAABmAACwByYfByPBAACYByRDAAGgByXLByWJByVdAABkAAEsAABmAACwAAEuByxLBycNAAAQByojByfFAAGaBynBBymJByjdAAG6BylfAACYAAAeAABmAACIBywfByrBAACYByvDByuFAACcAACIAAH-AAEuBzBfBy0BAACYBy4FBy3DAACcAACwBzAjBy_JBy-NBy9dAABeAAAkAACIAABmAAHkAAD4BzgjBzFhAACCBzfdBzSJBzJFAAGaBzLLAAG6BzNNAABeBzRBBzQfAACYAAC8AAHMBzUbAAFUBzefBzXBAACYBzZFAAGaBzdLBzcNAAAQAAB2AAE2AAC8AAEIBz2NBzjLAAAQBz1dBzsJBznFAACOBzrBBzqfAACYAAC8AAHeBzwDBzvhAAGgAAE2Bz0BBzzfAACYAAC8AAC6AAEIB0KJBz_DBz-dBz7LAAHyBz9hAAGgAACiAAEIB0DBB0CfAACYAAC8B0JLB0IdB0HhAABkAAD6AAEIAAEkAAB4B1FjB0OhAACCB1EBB0pfB0SDAAF0B0gLB0fdB0WJAAG6B0cPB0ZNAAAQB0bFAACAAABuB0ebAAFUAABmAACaB0oJB0ndB0kNAABeB0mFAACAAAAAAACaAADoB1DdB02JB0tLAAG6B01DB0wbAAFUB00PB0znAAFSAAC8AAD4AACeB1CLB0_PB06NAAAQB08bAAFIB0-nAAIEAAC8B1BbAAFUAABmAABOAAAeAAAcB17JB1wdB1bhB1KNAAD2B1aBB1TfB1OLAABkB1QDAAC4B1SFAABsAAAAB1VLAABkB1ZDB1YFAACcAAHiAAEyAAAcB1vBB1qfB1jLB1gDAABiB1iFAAGuAABaB1pNB1mDAAHCB1oFAACEAABaAACiB1uDB1tFAACcAAHiAACeAAAcB16FB1zDAACcB15hB14fB13BAABsAAAcAAAeAACaAAFAB2JNB1-LAAAQB2IDB2BFAACcB2HhB2GBB2FfAAC4AAHiAAAcAAE6AADoB2VFB2UfB2TnB2ODAACcB2ShB2RBAABsAAAcAAH8AAB4AAB-AABuB4EdB3XJB2whB2bjAACCB2vfB2mBB2fFAABsB2hNAAD2B2jLAABkB2lDAAC4AAAAB2uFB2pNAAD2B2rLAABkB2tDAACcAAEmAAHAAAC2B3WfB3LBB26DB21LAABiB23NAAHCB25jAAF0AACiB3ALB29FAAGuB2_jAAG6AABaB3GNB3DFAACEB3FjAABeAABaB3KFB3JjAACAAACiAAAAB3VDB3OFAACcB3UjB3RNAABeB3TLAAG6AAG-AAHAAAD8AAC2B3vhB3ajAACCB3uNB3tfB3kBB3fFAABsB3hLAAAQB3jDAAC4AAG8B3sHB3rFB3oDAACcB3qLAAAQAAC6AAHAAAAcAAC2AAByB4DLB3yNAAAQB4CjB37BB36fB33FAACAB35DAAF0AAG4AAC2B4BHB4ADB3_FAACcAAB2AAD8AAAcAAByAAD-AAD0CNzlCCaHB6LbB48TB4LjAAFUB4NBAAC-B4TRB4QfAAGiB4SFAADqAACAB4hNB4WfAAGiB4eDB4bLB4aFAAAAAACAB4dFAADqAACAB4gFAADqAACAB4zLB4qDB4lhAAGgB4pJB4odAAHyAABcAADcB4sfAAGiB4yJB4xdB4whAABkAAC4AAEUAAFuB47JB42fAAGiB46DB45hAAGgAACiAAEgAAAKB5aRB4_jAAFUB5BFAADqB5VDB5MLB5FhAAGgB5HJAAEaB5LBB5KfAACYAAB0AADIB5OhAAGgB5UNB5RJAAAYB5TdAAFeAABkAACiB5ZBB5YfAACYAAFEAAAOB5cjAAFUB5uLB5nhB5gDAAGgB5iFAADqB5mfB5lBAACYAAAOAAFEB5pFAADqB5tBB5sfAACYAAB0AADIB6KJB6DNB5yFAADqB5-BB51fAACYB59dB58DB55PAADuB57hAAGgAAB0AAFEAAAeB6CDB6BhAAGgAADIAAAOB6HBB6GfAACYAAFKB6JFAADqAACSAAAKB_XLB8UhB6PDAAGgB6jNB6aTB6TBAAHoB6VjAACiB6XfAAHEB6ZFAAHqAACAB6cFAAHqB6ejAACiB6ifB6hBAACYAAAOAAFEB7RjB68BB6nFAAGaB6xRB6qTAAHsB6sJAAFGB6ufAACYB6wdAAA-AAFCB67PB60fAACYB62TAAHsB66dB65JAABkAAA2AAAeAABYB6-FAAGaB7IRB7HTB7CfAABQB7EJAAFGB7GdAAA-AACEAAAOB7QJB7LdAABkB7PfB7OTAABQAAAOAAEUAAA2B7tBB7gRB7ZTB7WJAAHmB7YdAAEWAABeB7bfAACYB7fPB7enAAFcAAC8AAEuB7oJB7jdAABkB7nPB7mnAAFcAAEIAAEsB7snB7rPAAFcAABmAAB4B8HfB78JB7xdAABkB71RB70TAABOAAAOB77FB76PB75nAAFcAAEIAAEsAAHKB8CRB8BTB8AdAAAeAABeAAAOB8GnB8FPAAFcAABmAAB4B8TTB8ORB8NPB8MnAAFcAAFyAAGwB8SJB8RdAABkAAEUAAFuAAAOB-wTB8_jB8YBAAHsB8sRB8fJB8cDAAHuB8efAABQAAC4B8hfAABQB8rDB8kFAAGaB8mdAAA-B8qPB8pnAABoAABGAABIAAC4B8-dB8zJB8wDAAHyB8yfAABQAAC4B89nB88PB83NAAIIB85DAABoB87FAAGaAAA2AABmAABGAABcB97NB9SBB9LdB9EJAAHcB9KnB9HPAAHgB9JRAAEWAABmAABGB9RRB9ODAAGeB9QFAAASAABaAABcB9mDB9ZJB9WdAAHyB9YRAAAYAABcB9lnB9cPAABoB9kRB9fFAAAAB9jdB9ifAAAeAACAAABIAABmAABGB96fB9xdB9qJAADUB9wnB9tPAAH2B9vRAAAeAABmAABGB95RB94nB91PAAH2B93JAAAYAABIAABGAABcAAC4B-hRB-GBB9_dAAEWB-FJB-CDAAC6B-EFAAASAABaAABeB-UDB-NJB-MPB-LnAABoAABGAAGGB-TdB-SPB-RnAABoAABGAAGGAABeB-gfB-XdAAAeB-fFB-eJB-dPB-cnAAEoAABGAAGGAABeAABaAAC4B-vJB-udB-lDAAHyB-pBB-oFAAASAABaB-tPB-snAAFSAABGAAGGAABcAADcB_WfB-zBAACYB_VDB_EFB-7JB-4dAAHyB-6RAABKAABcB_DnB--PAABoB_AjAAGaB_CNAAAAAAGGAABGB_UjB_LJB_IRAAHuB_KdAAHyAABcB_PPB_OnAABoAABGB_TRB_SdAAA-AABIAABmAADIAAAOAAB0CCZPCBmnCARNB_yJB_djAAIIB_fFAADaB_lTB_iBAAHgB_kfAAH2AACAB_tBB_ofAACYB_sDB_rhAAGgAAB0AAFEB_xDB_whAAGgAADIAAAOB_8TB_1BAAHgB_3jAAIIB_5FAADaB_7fAAH2AACACAIhB__DAAGgCABjAAIICADFAADaCAHBCAGfAACYAAFEAAAOCAQfCALjAAIICANBAACYCAPFAADaAADIAAB0CA7jCAUFAAGaCAmBCAXTAAHsCAfJCAaRAAFWCAcfAACYCAedAAFSAAAeCAhfAACYCAldCAkRAAA-AAAKAADgCAyJCAxTCAqRAAFWCAwDCAthAAGgCAvdAAFSAABcAAAAAACSCA6TCA1fAABQCA5DCA4hAAGgAADiAAAAAACSCBPJCBOhCA_DAAGgCBHBCBGFCBDRAAEoCBFdAAFSAAHWAAAACBNFCBKRAAEoCBMdAAFSAAHWAAAAAACiCBlhCBSDAAGgCBkFCBbBCBaRCBXTAAASCBZfAACYAAFKAAAKCBjRCBifCBhTCBgdAAAeAABeAAAOAAEgAAAKAAAAAACiCCYhCBpDAAGgCCFBCBwjCBtTAAHsCBvfAACYAAC8CCENCB7JCB4dCB1TAAHcCB3fAACYAAC8CB6RAAAYAAEICCDdCCCRCB_TAAEWCCBfAACYAAC8AAAKAAEGAAGKCCXTCCWfCCJjAABQCCVNCCQJCCNdAADUCCPRAAAYAAEICCURCCTdAAAeAAEGAAAKAAGKAAFyAAAOAABGAAAUCIqTCFnRCDMbCCfjAAFUCCxLCCohCCjNAAF6CClJAAFiCCndAAFeAABeCCwDCCtBCCsFAAASAAE-CCvfAAGiAAE8AABECDFNCC0fAAGiCC-BCC3JAAAYCC9DCC6hAAGmCC8dAAFeAABkAABECDEDCDBJAAAYCDDdAAFeAABgAABECDLFCDIfAAGiCDKBAAASAAGyAAGOCEaLCD9hCD8DCDbNCDSBAAGeCDUJAAAYCDWfAAHECDYFAAAACDajAACiAACACDjFCDejAABaCDgJAABKCDidAADwAABeCDrBCDmJAAC6CDojAAF4CDqdAACyAABeCDxJCDujAAFGCDwfAABOAACACD3dCD0fAAAeCD2jAAA-AACACD7fCD6jAABQAABeAACEAABECEZDCEKBCEBFAAASCEJjCEENAAGeCEIPCEHnAAHwAABGAAACAAE-CEYfCENjAABQCERNCEQFAAAAAAE-CEXFCEUJAABKCEWdAAAeAABeAAE-AAE8AABECFmPCE1jCEedAAA-CEsJCEhNAAAYCErFCEkBAAASCEqDCEnhAABaCEpfAABQAAE8AABEAAGOCEufAABQCE0BCEzhCEyDAAF4AABEAABkAABgCFZNCE4JAAAYCFQhCFPDCFCBCE9FAAASCE_dAACyCFBnAAH4AAEGCFKfCFFFAAEKCFHdAAAeCFJnAAH2AAEGCFOFCFNdAADwAABgAACAAABECFYdCFTfAAAeCFXBCFWFAAASAAE-AAE8AABkCFlFCFcBAAASCFkfCFfdAAAeCFjhCFiDAAEKAABEAACiAAGyAAGOAAAUCG9LCGWhCF1NCF0DCFtBAAGeCFvfAAHECFxjAACiCFzFAAAAAACAAABECGVDCGCjCF5BAAF4CF7fAABQCGBdCF-JAABkCGAFAABaAABuAAA8CGOJCGFdAABkCGJBCGIFAAASAAFACGNfCGMFAAEKAAFAAAA8CGUFCGRBAAASCGTfAAEKAAE0AABuAABECG8DCGnjCGafAABQCGmBCGdbAAFUCGlnCGgNAAGeCGiPAAHwCGkFAAASAAACAABGAAE8CGrNCGqFAAAAAAE-CG7JCG6dCGxBCGwFAAASAAE-CG5fCG0bAAGiCG4PCG3nAAFSAABGAAGGAAE8AABcAADcAABECIpJCIEdCHnNCHSPCHDfAADUCHFjAABeCHRDCHMhCHJBAAHGCHLFAABCAACACHQBCHPFAAASAAE-AAE8AABECHmbCHVfAADUCHlDCHehCHZBAAGmCHbjAABeCHdFAABCAACACHgjAABeCHkBCHjFAAASAAE-AAE8AABEAAAUCH3jCHqbAAFUCH2PCH1FCHuBAAASCH0DCHxhAABaCHzfAABQAAE8AABEAAGOAAAUCIDFCICnCH7BAAASCIBfCH-PAAFSCIAbAAGiAAAUAAGyAAGKAAGOCISjCIHbAAFUCIRPCIQhCIPDCIMBAAF4CIOfAABQAAA8AABEAABcAAAUCIohCInDCImNCIfPCIaBCIZFAAASAAFACIefCIdFAAEKAAFAAAA8CIlbCIiBAAGmCIkfAAGiAAA8AAAUAAHWAABEAABcAAAKCLYRCJ5LCJahCI5NCIwjAACiCI4DCIzFAAAACI3fCI2BAAC4AAAcAAHiAABECJFJCJEDCI9jAAFGCI_FAABKCJDBCJCfAAC4AAHiAAAcAABECJZDCJQdCJJFAADwCJLjAAA-CJPBCJOfAAC4AAHiAAAcCJUfCJTBAAC4AAAcCJYFCJXjAABaAABeAAHUAABECJ4fCJ3BCJsjCJfdAAA-CJhbAAFUCJrDCJkNAAEgCJmFAACACJqPCJpnAAH0AABGAAACAABECJ2FCJ1DCJwJAABKCJydAAAiCJ0NAAAAAABeAABEAAE-AAAcAAB0CLXBCKyfCKTbCJ-jAAFUCKINCKBdAAFeCKDJAAAYCKHDCKGhAAC4AABkAABECKSFCKLdAAAiCKRJCKQDCKPhAAC4AACiAABEAABeAAGOCKxPCKgjCKXFAACACKfNCKaJAAAYCKcdAAA-CKenAAIIAAEGAAGOCKsNCKlhCKkDAAC4AABECKrFCKoJAAAYCKqdAAAiAABkAAE-CKwhCKvDAAC4AABEAACiAAAUCK-jCK1bAAFUCK9PCK4dAAA-CK8JCK7nAAFWAAC8AADgAAAUCLWNCLVhCLKPCLDJAAAYCLJdCLIDCLHFAADwAAHiAABEAADgCLUnCLTbCLSDCLPdAAFeCLRJAAAYAADgAABEAAAUAAAWAAB0AAFKAAAcCNyBCMdLCMChCLpNCLejAACiCLifCLhDAAC4AABECLodCLnDCLmFAAAAAAHiAABEAAAeCLxJCLsdAABkCLwfCLvDAAC4AABEAAAeCL7jCL6FCL1fAACACL5nCL4DAABaAABEAAC8AABuCMBfCMAnCL_DAAC4AABEAAB4AAB-CMcfCMPjCMODCMNdCMIJAABiCMKNAAEgCMMFAACAAABuAABcAABECMbdCMUJCMTDAABiAABECMaNCMZDCMYFAAAAAAE-AABEAADcAABcAAB0CNxJCM2jCMzPCMsdCMjNAABeCMrDCMqFCMnfAACACMphAABaAAB0AAGOAABECMyhCMxfCMwDAAC4AABEAAAeAABcCM1bAAFUAAAUCNgNCNZdCNIPCNBfCNADCM9hAAC4CM_FAACEAAE-AABECNHhCNGDCNFFAABCAAHiAABEAAB0CNSfCNRDCNQbCNNFAACECNPhAAC4AAE-AAAUAABECNYhCNXDCNWFAABCAAHiAABEAAB0CNfhCNeDCNdfAAC4AAAeAABEAABcCNwfCNvdCNoPCNnhCNmDAAC4AABEAACiCNubCNtDCNshAAC4AACiAABEAAAUAAHWAAFKAAAKAAAcCUdhCQ-LCPnTCO-RCOlDCOEBCN7NAAGeCN9FAAASCN_JAAC6COBdAACyCODjAAF4AABeCOMJCOHjAAFGCOJFAABKCOLfAABOAACACOUNCOPfAAHECORFAAAACOTjAACiAACACOcdCOXFAADwCOZjAAA-CObfAAAeAACACOgFCOfjAABaAABeCOkjCOjfAABQAACEAABeCOxfCOoNAAHECOqjAABQCOwFCOtJAABOCOvdAAAeAABeAAGWCO9BCO0FAAASCO8jCO3NAACiCO5JAAFGCO7dAAA-AAGcAAGWAAF2CPmdCPTNCPKDCPDBAAGeCPFFAAAACPHfAAHECPJjAACiAACACPMfAAHECPSBCPPjAACiCPRFAAASAAGWAAF2CPVJAABkCPljCPeDCPZFAABaCPbBAAF4CPdfAABQAACWCPkFCPhBAAASCPjfAABQAAF2AAA2AAByAAD0CQ9fCQYRCQBBCP2FCPtDAAC4CPvJAABMCPxNAADiCPzdAAAiCP1jAACAAABeCP4DAAC4CQAjCP7NAACiCP9JAAFGCP_dAAA-AAGcAAGWCQNjCQENAACiCQMDCQHFAABaCQJJAAFGCQLdAAA-AACKAAAOCQXFCQWDCQRNAAAACQTJAABKCQVdAADwAABeAAAOAAHACQ8dCQpBCQcDAAC4CQeJAABkCQkNCQhFAADiCQjjAACiAAGWCQoFCQnjAACAAAByAAA2CQrJAABkCQ7HCQ0NCQvjAACiCQzFCQyDAAAAAAAOAAHACQ6jCQ5FCQ4DAABaAAAOAAB2AAByAAAcAAD0AAC2CSqDCSBTCRqdCRRjCRERAAA-CRGFAABaCRQJCRJNAABeCRLBAAF4CRPHCROfAABQAAGSAAGOAAAKCRpNCRYFCRVJAABCCRXRAADwAAAKCReBCRbJAAHGCRdRAACyAAAKCRofCRhJAADUCRlPCRkRAAAeAAAKCRnRAAAeAAAKAACAAAGQCSARCR_JCRuNAAAYCR-jCRxFAABaCR3PCR0BAAF4CR2fAABQAAGSCR9bCR6BAAF4CR8fAABQAAGSAAAUAAGQAADyAAD0CSpfCSEBAAC4CSoHCSddCSQjCSJRAAA-CSPJCSMNAABeCSOFAABaAACSAAAKCScNCSbFCSUJAABCCSYPCSXRAADwAAAKCSaRAADwAAAKAAHAAAGQCSnJCSmRCShNAAAYCSljCSkFAABaAACSAAGQAAD0AADyAAAcAAC2CUcHCTlRCTMTCTBNCSwJAAAYCTAdCSzfAAAeCS_BCS2FAAASCS6PCS5jAAA-AAGWCS-bCS9jAAA-AAGWAAAUAAF2AADyCTLjCTEdAAA-CTKFCTHBAAASCTJfAABQAAF2AAAAAAGQCTkfCTjBCTeNCTRJAAAYCTddCTUFAAAiCTYPCTXjAAA-AAGWCTcbCTbjAAA-AAGWAAAUAADyCTijCThFAACAAAAAAAGQAAAOAAC2CUbJCUadCUJNCT4fCTrTAADUCT3BCTuFAACECTyPCTxjAABeAAGWCT2bCT1jAABeAAGWAAAUAAAOCUITCUHBCUAPCT9FAAASCT_jAABeAAGWCUGbCUDFAAASCUFjAABeAAGWAAAUAAF2AAC2CUZjCUSfCURFCUOBAACACUQTAABQAAAOAAAACUYBCUXTCUWFAAASAAAAAAC2AAF2AAGQAAD0AAAKAABEAAEACvEjCg3NCawFCVTLCUkhAACiCUmDAAAACU8lCUpHAAGaCU7VCU2TCUtfAAFKCUxRCUwBAACSAAC4CU1dCU0BAACSAAC4AACaCU6BCU5fAACAAACeAAAcAABECVSVCVNTCVGRCVBJAAAKCVDBAACSCVFfAAFKAAC4CVMdCVJBAACSCVLfAAFKAAC4AAD0CVRBCVQfAACAAAC2AAD8AAEACXnJCVWdAABeCW-RCV1VCVaDAAA2CVchAADcCVqlCVfHAAGaCVlTCVifAAB-CVkBAAB2AAC4CVpBCVofAACAAACeAAAcCVwTCVtBAAB2CVvfAAB-AAC4CV0BCVzfAACAAAC2AAD8CWdlCV4HAAGaCWMPCWDTCV8fAAB-CWCDCV_hAABaCWBBAAB2AAE8AABECWLDCWGhAABaCWKfCWJBAACAAAAcAAB0AABECWYTCWXbCWQfAAB-CWWDCWTBAAB2CWVhAABaAAE8AABEAAAUCWcnCWbbAAB6AAAUAAAWCWtTCWshCWhDAABaCWnPCWkBAAB2CWmfAAB-AAF2CWrbCWqnAAB6AAAWAAAUAAEACW9fCWwBAACACW8DCW3PCW0bAABmCW2hAABaAAEACW7bCW6nAAB6AAAWAAAUAAAOAAC2CXmlCXBHAAGaCXThCXEDAABaCXSVCXRnCXMTCXJfAAB0CXLBAADIAAA8CXQBCXPfAACAAAAeAAAcAAEIAABECXdfCXcVCXbDCXYTAAFECXaBAACAAAAcAACaAABcCXlVCXkDCXjTCXiBAAAOAAA8AAAeAACaAABcAAD0CZdlCXqHAAGaCZGRCYXVCYATCX3dCXwDAAHKCXyfAAAeCX0hAABcCX2BAADCAAC4CX_hCX6DAABaCX8fAAB0CX-BAADIAABiAABkCYKdCYDDAAHKCYFhAABcCYJBCYIfAACAAACeAAAcCYOfCYNBAACAAAAcCYWDCYTPCYShAABaAABkCYVhAABaAABkAADeCYzdCYmTCYbbAAFeCYlPCYeBAADCCYkDCYhhAABaCYjfAAAeAAE8AABEAAAUCYyDCYvPCYqhAABaCYufCYtBAACAAAAcAAB0CYxbAAFeAAAUAABECY_fCY-nCY3PAAIICY9bCY6BAACACY8TAAGiAAAcAAAUAAEGCZFTCZEhCZDDAABaAABEAABkAADgCZcDCZJhAABaCZbVCZUfCZTnCZOTAAFECZQPAAIICZSBAACAAAAcAAE2CZaTCZZnCZYBAAAOAABSAAE2AABOAAAKAADoCabRCaGVCZtDCZmTCZjhAABaCZldAAHKAABkCZsfCZphAABaCZrdAAHKAABkAAC2CZ9TCZ2hCZxdAABcCZzBAADICZ1fAAB0AABiCZ8dCZ5BAADCCZ7fAAAeAAC4AABkCaFfCaABAACACaEhCaDdAABcAAEEAAD8AAC2CaadCaRTCaQhCaLDAABaCaNBAADCCaPfAAAeAAF2AAEACaZfCaUBAACACaYDCaXhAABaAAEAAAAOAAC2AADyCavhCaeDAABaCaudCatVCamBCajTAADICalfAACAAAC2CasHCarfCaqTAAB0AAC6AAEeAADoAAAKAAD0AAD-CfIDCdZBCcYlCcXHCbuLCbRTCa4fAACYCa6hAACiCa8VAAAOCa-bAAC-CbIdCbBJAABeCbDRAAEWCbHPCbGnAABoAABGAABmCbQnCbLPAABoCbPJCbORAAC6AABcAABIAABGCbTfAACYCbVhAACiCbtnCbYPAABoCbidCbbJAABeCbhVCbeRAAHWCbgbAAEQAABmAAB0CbsRCbnJCbmVAAAKAAB0CbrVCbqbAAEQAAAwAAB0AAAeAAC8CbwhAAGgCb8VCbzTAAAOCb1fAACYCb7nCb4PAAIICb6bAAEQAAD4AAC8CcIdCcDbCcARAAFeCcCJAABeAAAKCcHPCcGnAAIIAABGAAAUCcWRCcRbCcQJCcNTAAC-CcPfAACYAAB0AABkCcVPCcUnAAIIAABGAAAUAABcAAAgCc4RCcpfCckVCcdJAAFuCcfLAAEgCchhAAC4CcjdAAEUAABkCcmLAAEgCcohAAC4AAEACc3TCcsVAAAOCcwLCcvhAACiAAEACc2hCczJAAG0Cc1dAACyAADyAAEAAAC2CdYdCdNLCc8fAAEgCdMTCc_JAABeCdFPCdCVAAAOCdEhAACiAAEACdLHCdIVAAAOCdKhAACiAAEAAAAgAAC2CdPJAABeCdXhCdWVCdTTAAAOCdVfAAC4AAC2AAAKAAD-AAD0CetfCesTCeJlCeIHCdfbAAGiCdhhAAGgCd3VCdkLAAFKCdqRCdnJAAB-CdpdAAAeAABkCdyPCdtnAAFgCdxJCdwdAABeAAEIAAE2Cd2JCd1dAABeAAAkAABmCd7PCd6nAAIIAABGCeHLCeCJCd_dAABeCeBRAAB-AABcCeGRCeFdAAAeAABIAABmAAAUAAAgCedRCeUVCeNJAAB-CePLAAFKCeRhAAB0CeTdAAAeAABkCeWJAAB-CeaLCeZhAACiAAEACecdAAAeAADyCerdCegJAABeCemLCejVAAFKCelhAACiAAEACeqhCepVAAB0AAAKAAD-AAD0AAASCfHlCfGHCexhAAGgCfFnCe0PAAIICfEVCe3bAAEQCfDLCe-dCe7JAABeCe9RAAHWAABmCfCJCfBRAAAKAAAiAAAuAAFsAABsAACmAAAgAACoCf0hCfzVCfMLAACiCfmJCfPRAADcCfRdAABeCfbfCfalCfVTAAB0CfZBCfYHAACYAAAgAAASAAD0CflBCfklCfjnCfgPAAIICfibAABGAAAsAAEIAAD0AAAiCfyRCfpdAABcCfxlCfwnCftbAABGCfvPAAIIAAAsAAIKAAGsAABKAACcCg2lCgXfCgIRCgBTCgAVCf7LAAFKCf9dAAAeCf_JAAB-AABkAACcCgHVCgGBCgFHAACYAAAgAAASAACcCgWdCgLJAABeCgVLCgUVCgPTAAFKCgTBCgSHAACYAAAgAAASAACcAABKAADwCg1BCg0TCgzHCgkdCgjVCgeLAAIGCggRAAEWCgiJAABeAABKAACcCgynCgxVCgoLAAIGCgwRCgvJCgsPAADGCgubAAB6AAAsAABkAADwAACcAAFwAAAgAAEKAAC4AAESCoHFCmILCkblCg8HAAGaCiwJChphChAdAABkChSRChJTChEbAAFiChGDAABaChIVAAAKAABEChPPChMVAAAKChODAABaAABEChRbAAFiAACkChcfChVBAACAChbTChYVAAB0ChaDAABaAABEAAAcChonChnBChgPAAFcChmbChjDAABaChlVAABGAABEAACkAAA8AAEICidVChsRAAAKCiKdCh7TChwfAADgCh2PChzBAAG2Ch1DAAGUAAC4Ch4BAAG2Ch6DAAGUAAC4CiDPCiCBCh_fAACACiBDAAGUAACeAAAcCiJBCiGfAACACiIDAAGUAACeAAAcCiWfCiNBAACACiVTCiQbAAGiCiUPCiTDAAFEAACaAACkAAAcCicTCibBCiaDAAAOAACaAAA8AAAeCivDCigdAAGUCiofCinRCikTAAGICimBAACAAAAcAABcCiuRCitTCisBAAC6AAE8AAB0AABcAABECjmdCjlRCjOTCjBVCi2bAAFeCi4BAADCCjAPCi7hAABcCi9DAAHKCi_fAAAeAAC4AACkCjDbAAFeCjNPCjGBAADCCjKhCjJDAABaAABECjMfAAAeAAE8AACkCjcVCjRbAAFeCjbPCjUhAABcCjaBCjXfAACACjZDAAHKAACeAAAcAACkCjkBCjffAACACjjhCjiDAABaAABEAAB0AAAcAAAYCkCfCjzhCjynCjrBAACACjtPAAFcCjxbCjwTAAGiAAAcAACkAACsCkBRCkAVCj3BAACACj_TCj6bAAGiCj-PCj9DAAFEAAH6AACkAAAcAAD2AAAYCkaTCkZBCkUhCkLPCkIDAABaCkKVAADIAABECkTbCkSnCkPDAABaCkRVAABGAABEAAAaAACkCkYVCkXDAAAOAAH6AAD2AAHaAADUClndClATCkzVCkoRCkhBAADCCkjfAAAeCklhAABcCknDAAHKAAC4CkyJCkrhAABkCktDAAGUCkvBAAG2CkxfAADgAAC4AAAYCk_hCk2DAABaCk4JAABkCk-RCk7BAADCCk9fAAAeAAF2AAAYAAEAClmfClDBAACAClXDClGJAAGUClOPClLVClKRAAHKAAAYClNhAABaAAEAClWRClVbClSVAAHKClUhAABaAAEAAACkAAAYCllhClkVClfPClcJAABkCleRAABcAAAYCljbClinAABGAAAaAACkAAAOAAD8AAC2CmHRCmGJCl1TClsVAAAKCl0hClvDAABaClxBAADKClzfAABOAAF2AAEACmFfCl4BAACACl6VAAAKCmEDCl_PCl-hAABaAAEACmDbCmChAABaAAEAAACkAAAOAAC2AACuAAD0CnAhCm_VCmMDAABaCm0TCmZRCmQdAABcCmYHCmTlAAGaCmVBAADICmXfAAB0AAHIAADOCmzJCmmbCmdfAAB0CmfnAABGCmlHCmilAAGaCmkBAADIAAHIAADOCmyPCmrlCmqHAAGaAADOCmxdCmuBAADICmwfAAB0AAHIAAD0AACkAAAYCm-BCm3fAACACm9lCm8nCm7HAAGaAADOAAC8AAC2AAGeAAAQCoGlCnddCnEHAAGaCnSfCnRVCnQDCnJRAAHKCnLTAAFECnPnCnOBAACAAAAcAAF-AADOAAAQCncTCnbVCnaBCnXRAADCCnZDAAAOAADOAAHOAAAQAAHECoFJCngHAAGaCnyfCnxVCnwDCnlTAAFECnpPCnoBAACAAAAcCnvnCnubCntBAACAAAAcAACkAAAaAADOAAAQCoERCoDTCoCVCn7PCn6BCn5DAAAOAADOAAHOCoBnCoABCn_DAAAOAADOAAHOAAAaAAAQAAHEAADsAABkAAGACtxLCreJCptlCpsHCo3DCoebCoPRAAEaCoRdAAHyCoXBCoUTAAC-CoWfAACYAAAeCodfCoaPAAEMCocTAAGiAAASAAAiCo2PCohnAABoCorBCokdAAHyCoqRConTAAC6CopfAACYAAC8AAEICotdAAHyCo1fCowhAAGgCo0RCozVAAAKAABGAAEIAACmAACkCpPhCpOVCpBPCo8RAAAKCo-dAABkCpAnAAFcAAEICpNbCpERAAAKCpKTCpHfAAB0CpJnAABGAAAaCpMnAABGAAAaAACkAACcCprVCpeBCpbTCpUbAAC-CpaPCpXdAAEYCpZRAAAKAADwAACkCpdfAACYAAEKCpqTCppfCpibAAGiCpoPCpldAADgCpnRAAAKAADwAACkAAC4AAASAACcAAAgCqrhCqKbCp1VCpyRAAAKCp0dAABkAAD0CqBBCqADCp5fAAC4Cp_TCp8RAAC6Cp-dAABkAAD0AAC2AACcCqJfCqITCqFRAABOCqHdAABkAAD0AAASAACoCqqHCqbfCqOdAABkCqaRCqZPCqSTAABOCqYBCqVDAAC4CqXVAAAKAACcAAASAACkAAD0CqpTCqedAABkCqoRCqnPCqmBCqjDAAC6CqlVAAAKAACcAACoAACkAAD0AAC2AAAgCrdDCrEBCrDVCq4bCqxRAAAKCqzTAAAOCq3fCq2dAABiAAD0AAC2CrCPCq7RAAAKCrBdCq-TAAAOCrAfAABiAAC2AAD0AACkAAEACrcfCrPbCrOVCrJRAAAKCrNTCrMdAADgAAD0AAASAAEACrbPCraHCrZVCrURAAAKCrYdCrXTAADgAAASAAD0AAEAAAAgAACkAACoAAESCs6dCs5RCsMlCrjbAAFeCsLPCsKHCr3BCruhCrpDAAGgCrrTAAEWCrtVAABcAACcCrwTAAEWCryfAACYCr2DCr1nAABoAAC8AAEKCr9hCr6DAAGgCr8VAABcAACcCsFDCsAnAABoCsEfCsDTAAAeAAASAACmCsJfCsITAAAeAAASAAC4AAAgAACkCsifCsdDCsaBCsRVAAEUCsVPCsUhAAC4AAEACsZbCsYhAAC4AAEAAACkCscTAAAeAAASCshhCsgVAABcAACcAAESCs4BCs3TCsyDCsrPCsoVAAAOCsqhAACyAAEACsxbCsuVAAAOCswhAACyAAEAAACkCs2VCs1hAABcAAESAACcAAC2AACoAAAYCtwlCtbBCtMDCtDPCtCHCtBnAABoAACsAAAgCtLbCtKHCtHTAAC-CtJfAACYAADUAAAgAACkCtahCtTPCtSHCtRnAAFcAACsAAAgCtZbCtYnCtXVAABGAACcAAAaAACkAABCCtvfCtuTCtfbAAGiCttPCtkhCtjnAAFcAACsCtsDCtrRCtqnCtpHAABoAAAgAACsAAAYAABCAACkAAASAACEAACuCuPhCuOVCuNDCuEBCuDHCt4lAAGgCt-dCt7TAAAOCt9fAAC4AAC2CuATAAAOCuCfAAC4AAC2AAAgCuMHCuHlAAGgCuLfCuKTAAB0AAASAACoAAAgAAAAAAAQCvDlCvCDCvBVCuoBCubRCuWTAAAOCuafCuZHAACYAAAgAAHECunJCumnCuhbCugHAAEQAAAgCulPCukdAAFSAADsAACkAAF-AAAYCvAfCu_TCusbAAGiCu-PCu3RCuwdAAAeCu2JCu1HCu0nAAFmAAF-AAAgAABkCu9JCu8dCu7nAAFSAAF-AADsAAAYAACkAAASAADiAAAQAAAAAAGAC8OlC3XhCzcfCxNdCwIHCvLDAAGgCvjLCvOJAABkCvWRCvRTAAAeCvTBAACYCvVVAABcAAAOCviNCvZFAAHqCvhnCvcBAACYCvgVCvfTAAB0AAASAACcAADEAAAYCv7VCvmRAABcCvwJCvpTAAB0CvrBAACYCvvNCvuFAACOAAASAAGeCv6nCvzbAABGCv5NCv4FCv3PAADaAABmAABKAAAYAADECwHNCwGFCv_JAACOCwFRCwCTAAAeCwEBAACYAAAOAAAKAACcAAAQCwsVCwLRAABcCwdJCwOTAAB0CwcBCwRLAABkCwbnCwaFCwVNAACECwXPAAFSCwZbAABGAACkAAAgAADEAAAcCwrNCwgTAAB0CwqBCwpnCwkDAAC4CwoLCwnFAADiAAAgAADoAADEAAAcAAAYCw8LCw7DCwwBAAC4Cw6TCwzJAABkCw1RAAAeCw5NCw4FAAAAAAAgAAAYAAAcAABECxMNCxLDCxABAAC4CxKTCxDbAAGiCxJPCxIFCxHnAAGkAADEAAAgAAAUAAAcAABEAAAQCzbnCyQHCxRDAAGgCxrLCxUPAAFcCxebCxXVAABGCxdRCxaTAAGiCxcBAACYAAAOAAA-CxqNCxhFAAHqCxpRCxoJCxlTAABOCxnBAACYAAASAAFOAAA-AACkCyBVCxubAABGCx4PCx3RCxyJAAFYCx2FCx1NAADaAABeAAGUAAA-CyANCx_FCx8BAACYCx-TAAB0AACwAAAsAACkCyPNCyOFCyFPAADaCyNbCyIBAACYCyMJCyLRAAFkAAA-AAG6AAAUAACcAAAQCzaFCyrLCyUPAAFcCygbCyXTAAGiCyfBCyaNAADiCyeJCydRAAFiAAA-AABeAAAcCyqNCyjBAADiCypJCyoRCynTAABOAAAcAAA-AAFOAACkCzNVCzCDCyvbAABGCy5NCyyBAAC4Cy0PAAGkCy4JCy3RAAA2AAA-AAFOCzBPCy8BAAC4CzAJCy_RAAFYAAA-AABeAACkCzMJCzFTAAB0CzLNCzKRCzJBAADkAAAcAAA-AADOAADmCzZNCzYDCzRPAAGkCzXbCzUBAAC4CzWTAAGiAAAcAAAUAABEAAAQAAAgAADEC1WdC0jHCzgDAAGgC0inC0FVCzuLCzlJAABkCznbAABGCzpPAAFcCztNCzsRAABcAABmAACkCzwbAABGCz6PCzzJAAFSCz1RAABcCz5FCz4NAADaAAAYAABKC0ENC0DBCz-RAABcC0CFC0BJAACOAABmAAAsAAFqAACkC0TLC0SFC0JNAAHqC0LPAAFcC0RbC0ORAAFeC0QJAABkAAAYAACkAACcC0hNC0gFC0XPAADaC0fbC0eBC0bRAAFeC0dJAACOAAAKAAF0AAAUAACcAAAQAADEC1VBC1UTC09DC0oRAACyC0yNC0xFC0sVAAAOC0uLAAAAC0wJAABCAAAKAAAgC08JC05PC02LAABkC04VAAAOAAAQC07bAAGmAACkAAAYC1TVC1ARAABcC1KJC1DLAABkC1JNC1InC1HFAAGoAAAgAADEAADOC1SNC1RLC1QnC1PFAACSAAAgAADEAADoAAAYAABEAABQAABUC3WRC2dJC2cTC1xLC1kBC1dbAAFiC1fHAAHmC1hVAAAKC1jDAAC6AABEC1wHC1nbAAFiC1vnC1qPAAFcC1uNC1tFAAHqAACAAACkAADEAABUC2FVC14DC11BAAAOC13HAAGgAABUC2EnC17PAAFYC19bAABGC2DNC2CBC2BFAAB2AAAsAAFqAACkAADEC2bNC2WBC2NbC2KHAAC-C2MDAAGmAABEC2VPC2QFAAB2C2UHC2TDAAGgAACcAAAgAAAUC2aDC2ZHAAGgAABUAAF0AAAQAABQC3VNC2-LC2rFC2iHAAHqC2qTC2lDAAAAC2pVC2oBAACSAABUAABEAABQC29BC28TC2zDC2wbAAGmC2yHAAGgAAAgC27HC22bAAC-C26PC25nAAFcAADEAAFOAAAgAABQAACAC3UVC3HDC3GTC3DBAAAOC3FHAAGgAABUAABQC3TBC3SnC3RHC3MbAABGC3QPC3PFAADaAAGUAAFOAADmAADEAABiAAG6AABeAAA-C6HLC5KDC5JVC3-HC3dbAAEQC3jJC3gdAAHyC3iRAAAKAAA-C35NC34nC3nPAABoC33dC3uBC3rTAAAOC3tfAACYAABQC3wFAAAAC32TC31RC30fAAAeAACAAABmAAASAAFOAADEC39PC38nAABoAADEAACkC4mTC4RRC4CBAAAOC4QfC4FbAAGiC4JNC4IFAAAAAAAgC4PPC4MJAAAKC4OdAAAeAABeAACkAABUC4ldC4WNC4VFAAAAAAAgC4kJC4dPC4aBAAAOC4cfAADgAABUC4jbC4gfAADgC4iBAAAOAABUAACkAAAYAAA-C5IfC4zRC4yBC4rdAAEUC4tJAAAKC4xNC4wFAAAAAAAgAABeAAAcC5HFC42NAAAAC5GJC49PC48dC47BAABiAAAcAAA-C5FbC5EnC5DBC5CdAABiAAA-AAAcAAAaAACkAAAYAAAgAABQAACCC6GVC5_TC5-HC5rdC5aBC5RJAAEYC5TbAAC-C5VRAAEWC5ZNC5YFAACSAABaAAAYC5qfC5dbAAGiC5fJAADgC5hRAAAeC5pNC5onC5nFC5mPAADaAABmAABaAADEAAAYAAC4C59RC58FC55NC5wbAAFMC5yBAACSC50JAAAKC54PC53nAADaAADEAAFOC57JAAAKAABeAABaAAA-AACMC6FBC6EfC6DHAACYAACMAABQAAF4AACCC8NNC8MVC7tDC7IRC6vTC6OBAAAOC6WbC6RfAAGiC6VFC6UHAAEQAABUAACAC6uPC6jFC6aJAAA2C6idC6dfAAAeC6hHC6gnAADaAADEAABUAABkC6tfC6mdAAAeC6sHC6rJC6qnAAFmAADEAABkAAAgAACAAAFoC7HfC7CFC6zJAAA2C63bC62dAAFeAABkC7BPC68BC67dAAEUAABkC7AHC6_nAADaAADEAAAcAAFoC7GBC7FHAACYAAAgAAASAABQC7sJC7rdC7YFC7NHAACOC7TfC7QTAAFCC7SBAACEAAAcC7XTC7WBAAAOAABUAABQC7gBC7bTAAAOC7ffC7eHAACYAAAgAABQC7qfC7pTC7kbAAGiC7oPC7nnAAFSAADEAAFoAAASAACAAAA-AAFGC8LFC8KHC8JnC76JC7zdAACOC75RC72bAAFkC74PAADaAAFoAAA-C8IRC8HdC8CTC7_BAAEWC8BfAAAeAAC4C8GBC8FfAACYAABQAAF4AABkAAFGAADEAACMAABaAACCAACiAABW"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_030 : witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_031 : witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_032 : witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_030
#print axioms checked_031
#print axioms checked_032

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model01125
