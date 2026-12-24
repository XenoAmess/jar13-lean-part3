module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed010_035
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 0, 7, 7, 31, 127, 127]

def facets : List Nat := [129, 130, 132, 136, 144, 264, 272, 289, 290, 292, 321, 322, 324, 520, 528, 545, 546, 548, 577, 578, 580]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def witnesses000 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨387, ⟨[(5,0), (5,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨774, ⟨[(5,1), (5,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨684, ⟨[(5,0), (5,2), (7,2), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨33285, ⟨[(5,0), (5,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨34348, ⟨[(5,0), (5,2), (7,2), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨120, ⟨[(7,3), (7,4), (8,3), (8,4)], [136]⟩⟩,
  .edge ⟨33027, ⟨[(5,0), (5,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1105, ⟨[(7,0), (7,4), (8,0), (8,4)], [129]⟩⟩,
  .edge ⟨466, ⟨[(5,0), (5,1), (7,1), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨34130, ⟨[(5,0), (5,1), (7,1), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨42016, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨724, ⟨[(5,0), (5,2), (7,2), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨270496, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨3924, ⟨[(5,1), (5,2), (6,0), (6,1), (7,2), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨271392, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨271448, ⟨[(7,3), (7,4), (8,0), (8,4), (9,0), (9,3)], [136]⟩⟩,
  .edge ⟨278720, ⟨[(8,0), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨169, ⟨[(7,0), (7,3), (8,0), (8,3)], [129]⟩⟩]

def witnesses001 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨40969, ⟨[(7,0), (7,3), (9,0), (9,3)], [129]⟩⟩,
  .edge ⟨50240, ⟨[(8,0), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨3154, ⟨[(6,0), (6,1), (7,1), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨533536, ⟨[(6,0), (6,1), (8,0), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨33105, ⟨[(5,0), (5,1), (7,0), (7,4), (8,1), (8,4)], [129]⟩⟩,
  .edge ⟨98307, ⟨[(5,0), (5,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨100433, ⟨[(5,0), (5,1), (7,0), (7,4), (8,1), (8,4)], [129]⟩⟩,
  .edge ⟨264195, ⟨[(6,0), (6,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨264273, ⟨[(6,0), (6,1), (7,0), (7,4), (8,1), (8,4)], [129]⟩⟩,
  .edge ⟨39505, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,4), (8,1), (8,4)], [129]⟩⟩,
  .edge ⟨163845, ⟨[(5,0), (5,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨33361, ⟨[(5,0), (5,2), (7,0), (7,4), (8,2), (8,4)], [129]⟩⟩,
  .edge ⟨786435, ⟨[(6,0), (6,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨169987, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨692227, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨528390, ⟨[(6,1), (6,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨2130, ⟨[(7,1), (7,4), (8,1), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨528466, ⟨[(6,1), (6,2), (7,1), (7,4), (8,2), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩]

def witnesses002 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1736707, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1572870, ⟨[(6,1), (6,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨557059, ⟨[(7,0), (7,1), (9,0), (9,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨6228, ⟨[(6,1), (6,2), (7,2), (7,4), (8,1), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1310725, ⟨[(6,0), (6,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1050708, ⟨[(6,1), (6,2), (7,2), (7,4), (8,1), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1671173, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1605637, ⟨[(6,1), (6,2), (7,0), (7,2), (9,0), (9,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨41073, ⟨[(7,0), (7,4), (8,3), (8,4), (9,0), (9,3)], [129]⟩⟩,
  .edge ⟨596, ⟨[(7,2), (7,4), (8,2), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨131412, ⟨[(5,1), (5,2), (7,2), (7,4), (8,1), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨74016, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨1581172, ⟨[(6,1), (6,2), (7,2), (7,4), (8,3), (8,4), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨983045, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨4180, ⟨[(7,2), (7,4), (8,2), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨532768, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨657492, ⟨[(7,2), (7,4), (8,1), (8,4), (9,1), (9,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨204916, ⟨[(5,1), (5,2), (7,2), (7,4), (8,3), (8,4), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩]

def witnesses003 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨270449, ⟨[(7,0), (7,4), (8,3), (8,4), (9,0), (9,3)], [129]⟩⟩,
  .edge ⟨139380, ⟨[(7,2), (7,4), (8,3), (8,4), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨75808, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨534560, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨73842, ⟨[(7,1), (7,4), (8,3), (8,4), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨24672, ⟨[(8,3), (8,4), (9,3), (9,4)], [264]⟩⟩]

def witnesses004 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨1480320, ⟨[(8,5,0), (8,5,2), (8,6,0), (8,6,2), (9,5,0), (9,5,2), (9,6,0), (9,6,2)], [289]⟩⟩]

def witnesses005 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨131334, ⟨[(5,1), (5,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨5510, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨1573458, ⟨[(6,1), (6,2), (7,1), (7,4), (8,2), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨655954, ⟨[(7,1), (7,4), (8,2), (8,4), (9,1), (9,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨139808, ⟨[(8,2), (8,3), (9,2), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨66130, ⟨[(5,1), (5,2), (7,1), (7,4), (8,2), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨338, ⟨[(7,1), (7,4), (8,1), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨139864, ⟨[(7,3), (7,4), (8,2), (8,4), (9,2), (9,3)], [136]⟩⟩,
  .edge ⟨5164, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨274444, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨46092, ⟨[(6,0), (6,2), (7,2), (7,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨5125, ⟨[(6,0), (6,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨270345, ⟨[(7,0), (7,3), (9,0), (9,3)], [129]⟩⟩,
  .edge ⟨532490, ⟨[(7,1), (7,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨24600, ⟨[(7,3), (7,4), (9,3), (9,4)], [136]⟩⟩,
  .edge ⟨1057368, ⟨[(7,3), (7,4), (8,2), (8,4), (9,2), (9,3)], [136]⟩⟩]

def witnesses006 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨888192, ⟨[(8,5,0), (8,5,1), (8,6,0), (8,6,1), (9,5,0), (9,5,1), (9,6,0), (9,6,1)], [289]⟩⟩]

def witnesses007 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨74072, ⟨[(7,3), (7,4), (8,1), (8,4), (9,1), (9,3)], [136]⟩⟩,
  .edge ⟨196614, ⟨[(5,1), (5,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨209, ⟨[(7,0), (7,4), (8,0), (8,4)], [129]⟩⟩,
  .edge ⟨73738, ⟨[(7,1), (7,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨66054, ⟨[(5,1), (5,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨3845, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨134405, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨264965, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩]

def witnesses008 : List (FirstCoverCocycleBlocker 10) :=
  [.triangle ⟨1776384, ⟨[(8,5,1), (8,5,2), (8,6,1), (8,6,2), (9,5,1), (9,5,2), (9,6,1), (9,6,2)], [290]⟩⟩]

def witnesses009 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨266245, ⟨[(6,0), (6,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1081349, ⟨[(7,0), (7,2), (9,0), (9,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨4140, ⟨[(7,2), (7,3), (8,2), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1050630, ⟨[(6,1), (6,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨2179, ⟨[(7,0), (7,1), (8,0), (8,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1056933, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨532643, ⟨[(7,0), (7,1), (8,0), (8,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨4229, ⟨[(7,0), (7,2), (8,0), (8,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨131205, ⟨[(5,0), (5,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨45093, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨43043, ⟨[(7,0), (7,1), (8,1), (8,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨6150, ⟨[(6,1), (6,2), (7,1), (7,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨141350, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨2566, ⟨[(7,1), (7,2), (8,1), (8,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨139276, ⟨[(7,2), (7,3), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨655366, ⟨[(7,1), (7,2), (9,1), (9,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨393221, ⟨[(7,0), (7,2), (9,0), (9,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1114118, ⟨[(7,1), (7,2), (9,1), (9,2)], [34, 66, 258, 514]⟩⟩]

def witnesses010 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨327683, ⟨[(7,0), (7,1), (9,0), (9,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨77862, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨49336, ⟨[(7,3), (7,4), (8,0), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨86086, ⟨[(7,1), (7,2), (8,2), (8,4), (9,1), (9,4)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨81938, ⟨[(7,1), (7,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨532873, ⟨[(5,0), (5,1), (7,0), (7,3), (9,1), (9,3)], [129]⟩⟩,
  .edge ⟨541120, ⟨[(5,0), (5,1), (8,0), (8,4), (9,1), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨139401, ⟨[(5,0), (5,2), (7,0), (7,3), (9,2), (9,3)], [129]⟩⟩,
  .edge ⟨147648, ⟨[(5,0), (5,2), (8,0), (8,4), (9,2), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨74787, ⟨[(7,0), (7,1), (8,0), (8,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨65667, ⟨[(5,0), (5,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨65706, ⟨[(5,0), (5,1), (7,1), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1065, ⟨[(7,0), (7,3), (8,0), (8,3)], [129]⟩⟩,
  .edge ⟨298, ⟨[(7,1), (7,3), (8,1), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨131284, ⟨[(5,0), (5,2), (7,2), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨41226, ⟨[(5,0), (5,1), (7,1), (7,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨65746, ⟨[(5,0), (5,1), (7,1), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨533030, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [34, 66, 258, 514]⟩⟩]

def witnesses011 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1049605, ⟨[(6,0), (6,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨3075, ⟨[(6,0), (6,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1541, ⟨[(7,0), (7,2), (8,0), (8,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1057062, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨4358, ⟨[(7,1), (7,2), (8,1), (8,2)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨1283, ⟨[(7,0), (7,1), (8,0), (8,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨270885, ⟨[(7,0), (7,2), (8,2), (8,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨270627, ⟨[(7,0), (7,1), (8,1), (8,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1057824, ⟨[(6,0), (6,2), (8,0), (8,3), (9,2), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨27698, ⟨[(6,0), (6,1), (7,1), (7,4), (8,0), (8,3), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨49169, ⟨[(7,0), (7,4), (9,0), (9,4)], [129]⟩⟩,
  .edge ⟨25140, ⟨[(7,2), (7,4), (8,2), (8,3), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨29748, ⟨[(6,0), (6,2), (7,2), (7,4), (8,0), (8,3), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨24882, ⟨[(7,1), (7,4), (8,1), (8,3), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨278545, ⟨[(7,0), (7,4), (9,0), (9,4)], [129]⟩⟩,
  .edge ⟨82065, ⟨[(5,0), (5,1), (7,0), (7,4), (9,1), (9,4)], [129]⟩⟩,
  .edge ⟨1327124, ⟨[(6,0), (6,2), (7,2), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1319028, ⟨[(6,0), (6,2), (7,2), (7,4), (8,3), (8,4), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩]

def witnesses012 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨802834, ⟨[(6,0), (6,1), (7,1), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨794738, ⟨[(6,0), (6,1), (7,1), (7,4), (8,3), (8,4), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨540690, ⟨[(7,1), (7,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨532594, ⟨[(7,1), (7,4), (8,3), (8,4), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1064980, ⟨[(7,2), (7,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1056884, ⟨[(7,2), (7,4), (8,3), (8,4), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨28724, ⟨[(7,2), (7,4), (8,2), (8,3), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨26674, ⟨[(7,1), (7,4), (8,1), (8,3), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨541073, ⟨[(5,0), (5,1), (7,0), (7,4), (9,1), (9,4)], [129]⟩⟩,
  .edge ⟨147601, ⟨[(5,0), (5,2), (7,0), (7,4), (9,2), (9,4)], [129]⟩⟩,
  .edge ⟨49684, ⟨[(5,0), (5,2), (7,2), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨279188, ⟨[(5,0), (5,2), (7,2), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨82452, ⟨[(5,1), (5,2), (7,2), (7,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨25649, ⟨[(7,0), (7,4), (8,0), (8,3), (9,3), (9,4)], [129]⟩⟩,
  .edge ⟨1581600, ⟨[(6,1), (6,2), (8,2), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨1319456, ⟨[(6,0), (6,2), (8,2), (8,3), (9,0), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨1058848, ⟨[(6,1), (6,2), (8,1), (8,3), (9,2), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨1057568, ⟨[(5,1), (5,2), (8,1), (8,3), (9,2), (9,3)], [257, 258, 260, 288, 320]⟩⟩]

def witnesses013 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨41504, ⟨[(5,0), (5,2), (8,2), (8,3), (9,0), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨74272, ⟨[(5,1), (5,2), (8,2), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨536608, ⟨[(6,1), (6,2), (8,2), (8,3), (9,1), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨49426, ⟨[(5,0), (5,1), (7,1), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨278930, ⟨[(5,0), (5,1), (7,1), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨147730, ⟨[(5,1), (5,2), (7,1), (7,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨49472, ⟨[(5,0), (5,1), (8,1), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨41120, ⟨[(8,0), (8,3), (9,0), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨24753, ⟨[(7,0), (7,4), (8,0), (8,3), (9,3), (9,4)], [129]⟩⟩,
  .edge ⟨116800, ⟨[(5,0), (5,1), (8,1), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨49728, ⟨[(5,0), (5,2), (8,2), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨645, ⟨[(5,0), (5,2), (7,0), (7,2)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1057440, ⟨[(5,0), (5,2), (8,0), (8,3), (9,2), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨139424, ⟨[(5,0), (5,2), (8,0), (8,3), (9,2), (9,3)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨140325, ⟨[(7,0), (7,2), (8,0), (8,3), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨147476, ⟨[(7,2), (7,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨536588, ⟨[(6,1), (6,2), (7,2), (7,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1581068, ⟨[(6,1), (6,2), (7,2), (7,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩]

def witnesses014 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨533513, ⟨[(6,0), (6,1), (7,0), (7,3), (9,1), (9,3)], [129]⟩⟩,
  .edge ⟨525394, ⟨[(6,0), (6,1), (7,1), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨76809, ⟨[(6,0), (6,1), (7,0), (7,3), (9,1), (9,3)], [129]⟩⟩,
  .edge ⟨1049684, ⟨[(6,0), (6,2), (7,2), (7,4), (8,0), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨74252, ⟨[(5,1), (5,2), (7,2), (7,3), (9,1), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨41484, ⟨[(5,0), (5,2), (7,2), (7,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨2090, ⟨[(7,1), (7,3), (8,1), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨53317, ⟨[(7,0), (7,2), (8,2), (8,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨278712, ⟨[(7,3), (7,4), (8,0), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨51267, ⟨[(7,0), (7,1), (8,1), (8,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨525315, ⟨[(6,0), (6,1), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨83011, ⟨[(7,0), (7,1), (8,0), (8,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨278851, ⟨[(7,0), (7,1), (8,1), (8,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨279109, ⟨[(7,0), (7,2), (8,2), (8,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨556, ⟨[(7,2), (7,3), (8,2), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨541254, ⟨[(7,1), (7,2), (8,2), (8,4), (9,1), (9,4)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨148549, ⟨[(7,0), (7,2), (8,0), (8,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨149574, ⟨[(7,1), (7,2), (8,1), (8,4), (9,2), (9,4)], [34, 66, 258, 514]⟩⟩]

def witnesses015 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨1065286, ⟨[(7,1), (7,2), (8,1), (8,4), (9,2), (9,4)], [34, 66, 258, 514]⟩⟩,
  .edge ⟨540867, ⟨[(7,0), (7,1), (8,0), (8,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1065157, ⟨[(7,0), (7,2), (8,0), (8,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨50232, ⟨[(7,3), (7,4), (8,0), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨1056780, ⟨[(7,2), (7,3), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨541760, ⟨[(6,0), (6,1), (8,0), (8,4), (9,1), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨280640, ⟨[(6,0), (6,1), (8,1), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨541752, ⟨[(6,0), (6,1), (7,3), (7,4), (8,0), (8,3), (9,1), (9,4)], [136]⟩⟩,
  .edge ⟨280632, ⟨[(6,0), (6,1), (7,3), (7,4), (8,1), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨1050668, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨131372, ⟨[(5,1), (5,2), (7,2), (7,3), (8,1), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨147564, ⟨[(7,2), (7,3), (8,3), (8,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨29772, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,4), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨27722, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,4), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨24906, ⟨[(7,1), (7,3), (8,1), (8,4), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨25164, ⟨[(7,2), (7,3), (8,2), (8,4), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1049644, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1327212, ⟨[(6,0), (6,2), (7,2), (7,3), (8,3), (8,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩]

def witnesses016 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨82026, ⟨[(7,1), (7,3), (8,3), (8,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨802922, ⟨[(6,0), (6,1), (7,1), (7,3), (8,3), (8,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨85009, ⟨[(6,0), (6,1), (7,0), (7,4), (9,1), (9,4)], [129]⟩⟩,
  .edge ⟨88084, ⟨[(6,1), (6,2), (7,2), (7,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨541713, ⟨[(6,0), (6,1), (7,0), (7,4), (9,1), (9,4)], [129]⟩⟩,
  .edge ⟨544788, ⟨[(6,1), (6,2), (7,2), (7,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨803136, ⟨[(6,0), (6,1), (8,1), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨82240, ⟨[(8,1), (8,4), (9,1), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨786769, ⟨[(6,0), (6,1), (7,0), (7,4), (8,1), (8,4)], [129]⟩⟩,
  .edge ⟨786729, ⟨[(6,0), (6,1), (7,0), (7,3), (8,1), (8,3)], [129]⟩⟩,
  .edge ⟨25673, ⟨[(7,0), (7,3), (8,0), (8,4), (9,3), (9,4)], [129]⟩⟩,
  .edge ⟨28748, ⟨[(7,2), (7,3), (8,2), (8,4), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨278633, ⟨[(7,0), (7,3), (8,3), (8,4), (9,0), (9,4)], [129]⟩⟩,
  .edge ⟨1065068, ⟨[(7,2), (7,3), (8,3), (8,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1573164, ⟨[(6,1), (6,2), (7,2), (7,3), (8,1), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1573204, ⟨[(6,1), (6,2), (7,2), (7,4), (8,1), (8,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨49720, ⟨[(5,0), (5,2), (7,3), (7,4), (8,2), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨33321, ⟨[(5,0), (5,2), (7,0), (7,3), (8,2), (8,3)], [129]⟩⟩]

def witnesses017 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨99370, ⟨[(5,0), (5,1), (7,1), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨66090, ⟨[(5,1), (5,2), (7,1), (7,3), (8,2), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨82104, ⟨[(5,0), (5,1), (7,3), (7,4), (8,0), (8,3), (9,1), (9,4)], [136]⟩⟩,
  .edge ⟨24777, ⟨[(7,0), (7,3), (8,0), (8,4), (9,3), (9,4)], [129]⟩⟩,
  .edge ⟨26698, ⟨[(7,1), (7,3), (8,1), (8,4), (9,3), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨540778, ⟨[(7,1), (7,3), (8,3), (8,4), (9,1), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨272394, ⟨[(6,0), (6,1), (7,1), (7,3), (9,0), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨131244, ⟨[(5,0), (5,2), (7,2), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨525354, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨280594, ⟨[(6,0), (6,1), (7,1), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨282644, ⟨[(6,0), (6,2), (7,2), (7,4), (9,0), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨82232, ⟨[(7,3), (7,4), (8,1), (8,3), (9,1), (9,4)], [136]⟩⟩,
  .edge ⟨147776, ⟨[(5,1), (5,2), (8,1), (8,4), (9,2), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨147768, ⟨[(5,1), (5,2), (7,3), (7,4), (8,1), (8,3), (9,2), (9,4)], [136]⟩⟩,
  .edge ⟨1067072, ⟨[(6,1), (6,2), (8,1), (8,4), (9,2), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨544832, ⟨[(6,1), (6,2), (8,2), (8,4), (9,1), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨84024, ⟨[(7,3), (7,4), (8,1), (8,3), (9,1), (9,4)], [136]⟩⟩,
  .edge ⟨82496, ⟨[(5,1), (5,2), (8,2), (8,4), (9,1), (9,4)], [257, 258, 260, 288, 320]⟩⟩]

def witnesses018 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨139530, ⟨[(5,1), (5,2), (7,1), (7,3), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨49257, ⟨[(7,0), (7,3), (8,3), (8,4), (9,0), (9,4)], [129]⟩⟩,
  .edge ⟨1067064, ⟨[(6,1), (6,2), (7,3), (7,4), (8,1), (8,3), (9,2), (9,4)], [136]⟩⟩,
  .edge ⟨71171, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1066048, ⟨[(6,0), (6,2), (8,0), (8,4), (9,2), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨266321, ⟨[(6,0), (6,2), (7,0), (7,4), (8,2), (8,4)], [129]⟩⟩,
  .edge ⟨1067026, ⟨[(6,1), (6,2), (7,1), (7,4), (9,2), (9,4)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨1066001, ⟨[(6,0), (6,2), (7,0), (7,4), (9,2), (9,4)], [129]⟩⟩,
  .edge ⟨1057801, ⟨[(6,0), (6,2), (7,0), (7,3), (9,2), (9,3)], [129]⟩⟩,
  .edge ⟨1058826, ⟨[(6,1), (6,2), (7,1), (7,3), (9,2), (9,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨282688, ⟨[(6,0), (6,2), (8,2), (8,4), (9,0), (9,4)], [257, 258, 260, 288, 320]⟩⟩,
  .edge ⟨33065, ⟨[(5,0), (5,1), (7,0), (7,3), (8,1), (8,3)], [129]⟩⟩,
  .edge ⟨266281, ⟨[(6,0), (6,2), (7,0), (7,3), (8,2), (8,3)], [129]⟩⟩,
  .edge ⟨82488, ⟨[(5,1), (5,2), (7,3), (7,4), (8,2), (8,3), (9,1), (9,4)], [136]⟩⟩,
  .edge ⟨528426, ⟨[(6,1), (6,2), (7,1), (7,3), (8,2), (8,3)], [33, 66, 68, 258, 260, 288, 514, 516, 544]⟩⟩,
  .edge ⟨147640, ⟨[(5,0), (5,2), (7,3), (7,4), (8,0), (8,3), (9,2), (9,4)], [136]⟩⟩,
  .edge ⟨279608, ⟨[(7,3), (7,4), (8,0), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨1066040, ⟨[(6,0), (6,2), (7,3), (7,4), (8,0), (8,3), (9,2), (9,4)], [136]⟩⟩]

def witnesses019 : List (FirstCoverCocycleBlocker 10) :=
  [.edge ⟨282680, ⟨[(6,0), (6,2), (7,3), (7,4), (8,2), (8,3), (9,0), (9,4)], [136]⟩⟩,
  .edge ⟨41176, ⟨[(7,3), (7,4), (8,0), (8,4), (9,0), (9,3)], [136]⟩⟩,
  .edge ⟨544824, ⟨[(6,1), (6,2), (7,3), (7,4), (8,2), (8,3), (9,1), (9,4)], [136]⟩⟩]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "BCqFAirBATGDAGRJAC8NAAxdAAcLAAJbAAB2AALHAAAKAANRAACGAAPXAABEAARnAAEeAAThAADaAAVPAACgAAXVAAAOAAZlAAESAAbfAAEKAACaAAenAAEeAAgXAABEAAwbAAjRAACGAAlTAABaAAnPAACgAApVAAAOAArlAAESAAtfAAEKAAvhAADaAACaAAByABzLABGbAA1HAAAKAA3nAAEgAA5XAABEAA7PAACgAA9hAAB0AA_RAACGABBVAAAOABDlAABsABFfAABYAACaABIRAACGABKXAABEABMTAABaABOZAABkABQVAAAOABSPAACgABcnABVfAABMABXlAAA8ABZjAADMABbpAABKAAB4ABmhABffAAAuABhlAADSABjjAACeABlpAADQAAB4ABsfABpjAAA4ABrpAACwAACsABylABvjAADOABxpAABQAACsAACaAB1TAABaACzbAB4RAACGAB6XAABEACMnAB9HAACUAB_ZAABCACBpAABKACDjAADMACFVAAAOACHPAACgACJfAABMACLlAAA8AAB4ACOPAACgACalACRHAACSACTZAABkACVpAABQACXhAADSACZjAADOAACsACcVAAAOACofACfhAAAuAChHAAAkACjZAABkACljAAA4ACnpAACwAACsACyhACrHAACiACtZAABkACvjAACeACxpAADQAAB4AACaAC5nAC2pAABKAC4PAACgAAFWAC7XAABEAAByAFadAElLADSHADBbAACWADDVAADqADFPAAAiADHlAAESADJfAAEKADLhAADaADNRAADsADPXAAFuADRnAAEeAACaADkbADVVAAE0ADXPAAFOADZlAAESADbfAAEKADdXAAEoADfRAAEQADhnAAEeADjhAADaAACaADmlAAESADofAAEKAD6VADrnAAEeADthAADaADvRAAEAADxpAAD2ADzXAAD4AD1jAAFcAD3TAAD6AD5ZAACQAACsAEMPAD9hAADaAD_jAAC-AEBXAAC2AEDnAAEeAEFRAAAAAEHTAAFUAEJZAAC8AELpAAEiAACsAEOhAADaAEQnAAEeAEaRAETjAAB6AEVpAAEiAEXTAAACAEZZAAD-AAB4AEkXAEdpAAC0AEfTAADIAEhZAADEAEjjAAFcAAB4AACaAEnnAAEeAFTbAEqlAAESAEshAADaAEufAAEKAEwjAAFcAEypAAEiAE8RAE1VAAEAAE3PAAAAAE5TAAACAE7ZAAD-AAB4AFGXAE_PAAC2AFBVAAD4AFDTAADIAFFZAADEAAB4AFMPAFJTAAFUAFLZAAC8AACsAFSVAFPTAAD6AFRZAACQAACsAACaAFXTAFWXAADIAAByAFZpAAEiAAE2AGCLAFxbAFiHAFfnAACUAFhVAADqAAGQAFonAFlfAABMAFnVAAAqAAAmAFsRAFrVAAEAAAGQAFwhAFvPAADmAADeAAG4AF5RAF0HAADsAF2VAAEAAF4fAAAMAAAmAF9nAF8fAABMAAFKAGBPAGAhAADmAAG4AADeAGQbAGLfAGGnAABMAGIRAAAMAGKhAAAuAAG4AGPVAGORAAEAAAFKAAAmAAB2ALNHAI-LAGxbAGWnAACUAGYTAAF-AGaVAADqAGcPAAAiAGeRAADsAGgXAAFuAGoNAGjlAACSAGlfAAAkAGnhAACiAACaAGwdAGrlAACSAGtfAAAkAGvhAACiAACaAADeAGzVAADqAG1PAAAiAHZfAG4RAAAMAG6nAABMAHKNAG9dAAH0AG_TAAAGAHBXAAFuAHDhAAAuAHFZAACyAHHjAAA4AHJpAACwAACsAHYdAHNTAAAGAHPXAAFuAHRhAAAuAHTZAACyAHVjAAA4AHXpAACwAACsAADeAIRNAHmdAHdlAAHCAHfRAADsAHhXAAFuAHjhAAGqAHlnAAHYAACaAH4lAHpZAACuAHrXAAAyAHtRAADsAHvhAADSAHxnAAA8AHzTAAF-AH1jAADOAH3pAABQAACsAH6RAADsAH8XAAFuAIGhAH_TAACkAIBZAACyAIDjAACeAIFpAADQAAB4AIQnAIJZAABCAILTAAF-AINjAADMAIPpAABKAAB4AACaAI9dAIklAIVZAACuAIXXAAAyAIZRAADsAIbhAADSAIdnAAA8AIfTAAF-AIhjAADOAIjpAABQAACsAImRAADsAIoXAAFuAIyhAIrTAACkAItZAACyAIvjAACeAIxpAADQAAB4AI8nAI1ZAABCAI3TAAF-AI5jAADMAI7pAABKAAB4AACaAAAmAK-bAJBnAACUAJjXAJElAAAyAJGVAAD4AJIfAAAkAJWNAJLdAAHWAJNPAAC2AJPpAAC0AJRTAADIAJTjAADKAJVZAADEAAB4AJidAJZPAAC2AJbpAAC0AJdTAADIAJfjAADKAJhZAADEAAB4AAAmAJlfAAAkAKVNAJydAJpRAAGiAJrhAACiAJtPAAHUAJvVAAG-AJxlAACSAACaAJ0hAACiAJ2jAADKAKAVAJ5pAAD2AJ7ZAACQAJ9RAAEAAJ_TAAD6AACsAKClAACSAKMPAKFRAAAAAKHTAAFUAKJZAAC8AKLpAAGOAACsAKURAKPTAAACAKRZAAD-AKTpAAGOAAB4AACaAK5dAKYhAACiAKajAADKAKkVAKdpAAD2AKfZAACQAKhRAAEAAKjTAAD6AACsAKmlAACSAKwPAKpRAAAAAKrTAAFUAKtZAAC8AKvpAAGOAACsAK4RAKzTAAACAK1ZAAD-AK3pAAGOAAB4AACaAK9RAK8VAAEAAAAmAAFKALEnALBfAABMALDVAAF2AAAUALITALHVAAD6AAAqALMpALLhAADQAAFAAAE2AQ1LAOubALrnALSTAAD0ALUVAAAqALWfAABMALYPAAC6ALalAAA8ALiNALdZAABCALfpAABKALhjAADMAAB4ALqdALlZAABCALnpAABKALpjAADMAAB4AAAgAMFTALuhAACkALwRAAACALyfAAAGAL0lAAECAL8NAL3PAAFUAL5VAAD6AL7XAADIAACaAMEdAL_PAAFUAMBVAAD6AMDXAADIAACaAAFKAMbVAMIpAAD2AMKjAAFaAMMZAACQAMOhAADkAMUNAMRRAAEAAMTXAAD4AACsAMadAMXRAAEAAMZXAAD4AACsAAHsAM1PAMeXAAC2AMgRAAAAAMqNAMjjAAC-AMlZAAC8AMnpAAC4AMphAADmAACsAM0dAMthAADmAMvjAAC-AMxZAAC8AMzpAAC4AACsAAGQANzNANGXAM5dAAB2AM7pAAC0AM9hAABwAM_ZAADEANBjAADGANDfAADCANFlAAAyAAB4ANWRANJdAAB2ANLhAABeANNfAAAMANPlAAEEANRZAAD-ANTjAAB6ANVpAAD8AAB4ANihANZZAADUANbfAAAuANdlAADSANfjAACeANhpAADQAAB4ANqfANlZAADAANnjAAA4ANppAACwAACsANylANtZAACuANvjAADOANxpAABQAACsAACaAOtdAOCXAN3pAAC0AN5hAABwAN7ZAADEAN9jAADGAN_fAADCAOBlAAAyAAB4AOQRAOFhAABeAOHfAAAMAOJlAAEEAOLZAAD-AONjAAB6AOPpAAD8AAB4AOchAOTfAAAuAOVlAADSAOXZAADUAOZjAACeAObpAADQAAB4AOkfAOfZAADAAOhjAAA4AOjpAACwAACsAOslAOnZAACuAOpjAADOAOrpAABQAACsAACaAAGQAPIfAOxnAABMAOzRAAAMAPDNAPCdAO3XAAF0AO5hAAAuAO7TAAAGAO9ZAAFwAO_jAAA4APBpAACwAACsAACWAPHdAPGhAAAuAACcAACWAQsNAQrdAPelAPNRAAF6APPXAAAyAPRnAAA8APThAADSAPVPAAAgAPXZAACuAPZpAABQAPbTAAF8APdjAADOAACsAPwVAPhRAAEAAPjnAAF2APlhAAF4APnXAAD4APppAAD2APrjAAGCAPtTAAD6APvZAACQAACsAQCPAPzRAAAAAP1XAAC2AP3hAADmAP5nAAGIAP7jAAC-AP9TAAFUAP_ZAAC8AQBpAAGKAACsAQMRAQFjAAB6AQHTAAACAQJZAAD-AQLpAAGGAAB4AQWXAQPpAAC0AQRTAADIAQTZAADEAQVjAAGEAAB4AQghAQZTAACkAQbZAADYAQdjAACeAQfpAADQAAB4AQqnAQjZAABCAQlTAAGAAQnjAADMAQppAABKAAB4AACaAACWAQ0dAQzPAQwTAAFUAQyjAAC-AACIAAIYAACWASzdASyNARLnAQ6fAABMAQ8VAAF2AQ-lAAA8ARAPAAGIARKbARDZAABCARFTAAGAARHjAADMARJpAABKAAB4AAAUARhRAROVAAEAARQfAAAMARgbARTlAAF6ARVPAAAAARXhAAG4ARZjAAB6ARbpAAGGARdTAAACARfZAAD-AAB4AAAUASxbAR0XARllAAAyARnfAAF0ARpVAAD4ARrPAAC2ARtpAAC0ARvTAADIARxZAADEARzjAAGEAAB4ASGhAR3TAACkAR5PAADmAR7VAAF4AR9lAADSAR_fAAAuASBZAADYASDjAACeASFpAADQAAB4ASQPASJjAAC-ASLTAAFUASNZAAC8ASPpAAGKAACsAScVASTfAAAmASVpAAD2ASXZAACQASZTAAD6ASbjAAGCAACsASmfASfTAAAGAShZAAFwASjjAAA4ASlpAACwAACsASwlASpZAACuASrTAAF8AStjAADOASvpAABQAACsAACaAABmAAAKATBVAS2RAAEAATAhAS5nAAF2AS7PAADmAS_bAS-lAADSAAFyAABmAAHkATFfATEnAABMAAGUAAGMAZ-JAV3dAT6NAThLATMHAAAKATObAAB2ATQlAAESATSfAAEKATUVAAAOATWPAACgATgXATZZAABOATbpAABSATdjAAFcATfTAABaAAB4AAHaATzbATkHAACWATmlAAESAToVAAAOATqfAAEKATsPAACgATyhATvZAABkATxRAAG4AADsAADoAT1TAABaAT3pAAEiAT5lAAESAAE4AVCLAUPHAT-bAACWAUAVAADqAUCPAAAiAUElAAESAUGfAAEKAUIZAACyAUKpAAEiAUMTAAF-AUOjAAFcAAB4AUhbAUSTAAEMAUUVAAE0AUWPAAFOAUYZAAEmAUapAAEiAUcjAAFcAUefAAEKAUglAAESAAB4AUjlAAESAUlfAAEKAUtVAUopAAD2AUsXAUrhAAGuAACiAAHaAUzPAUwjAAC-AUyhAAEUAACiAVBXAVAhAU3ZAAGwAU5jAAFcAU_RAU8TAAEyAU-pAAEiAAB4AADwAACiAAHaAVobAVFHAACWAVHlAAESAVVVAVKpAAD2AVMTAAD6AVOZAACQAVQjAAFcAVUhAVTnAAGyAAIOAAHQAVXfAAEKAVbPAVahAAEUAAHOAVnhAVmnAVfZAAG0AVhTAAEyAVjjAAFcAVlpAAEiAAB4AAHeAADoAVqpAAEiAVwTAVtPAAFUAVvVAAD6AAEGAV2nAV1PAV0jAAC-AACCAAFWAAE2AX3NAW0LAWNbAV8HAAAKAV-pAAEkAWATAABaAWCjAABuAWEZAABkAWGfAABYAWIlAABsAWKVAAAOAWMPAACgAAB4AWPHAAAKAWRTAABaAWbpAWUlAABQAWWVAAAOAWYfAACwAWaXAABSAAHaAWdZAABkAWnjAWgPAACgAWmXAWjRAABcAWlfAAA4AADwAAIEAWzRAWyXAWrfAAAsAWtlAAA0AWvPAACgAWxVAAAOAAB4AAIEAAHyAXsbAXHHAW4TAABaAW6pAAGOAW8ZAABkAW-jAADKAXAVAAAOAXCfAAAkAXElAACSAXGPAACgAAB4AXJTAABaAXLZAABkAXVpAXOVAAAOAXUnAXRfAABWAXTRAAHIAADsAAHeAXbjAXYPAACgAXaRAABcAADsAXrhAXqXAXpRAXgfAAAsAXonAXjlAAA0AXlPAACgAXnVAAAOAAB4AAIOAADsAAFuAAHQAXuTAABaAX0pAXxVAAAOAXzfAACwAAAUAX2PAACgAAFWAYZHAYKLAX_bAX8VAADqAX-fAAAkAAAmAYBVAADqAYJfAYEPAAAiAYIlAYHpAABQAAH6AAAgAAAmAYYbAYNfAAAkAYXVAYQlAACSAYSpAAD2AYWPAYVTAAD6AAFSAAAgAAAmAAB2AZPLAYwbAYnTAYkpAYflAABQAYhfAAAGAYjVAAD2AAAmAYmVAAD6AAH6AYrVAYqfAAAUAAFSAYvfAYupAACwAAH6AAAmAZORAZNXAZGVAY1TAACmAY3jAACoAY5ZAACQAZFnAY8pAAD2AZEhAZDPAZCfAZBlAACaAAIGAAFSAADiAACiAACUAZMfAZLnAZKpAABWAAH6AACUAAAmAAHWAAGiAZ9bAZ8nAZnfAZUpAABWAZWjAAA4AZYTAAAGAZmhAZlXAZkPAZdZAAC8AZjRAZiVAZhlAACaAAIGAAH6AADsAADiAAFuAAGqAZ7hAZylAZrjAABiAZxRAZwVAZvTAAD6AAFSAAAmAADsAZ6VAZ5RAZ4XAZ3TAACmAAFSAAFuAADsAAAmAAGqAAHYAAB2AeSHAb5LAaabAaDVAADqAaTNAaGdAAB2AaITAAF-AaKlAACSAaSnAaNpAAFgAaPPAAAiAaRRAABmAAFGAAEaAaVTAAF-AaZnAaYRAABmAACGAAFkAbWNAatdAaefAAH0AaglAAHCAaiVAADqAakPAAAiAampAAHEAaojAAGcAaqTAAF-AasZAACyAAB4AavTAAF-Aa9pAayVAADqAa0lAABQAa2fAACwAa4PAAAiAa8RAa7nAAHGAAEaAAFEAa_ZAACyAbHjAbCPAAAiAbERAAGaAbGlAADOAAFGAbVRAbUnAbLlAAG8AbTXAbOPAAAiAbQVAADqAbSfAAIIAAB4AAHgAAEeAAFIAbwdAbZVAADqAbbPAAAiAbvRAbunAbffAAIIAbhlAAG8AbtXAbkpAAGYAbmTAAF-AbshAbpZAACyAbrjAAGaAAB4AACEAAAoAAFkAAAQAb4RAbzVAADqAb3nAb2fAAIIAAAmAAEeAACGAdZbAcqNAcNdAb-VAAG-AcAlAACSAcCfAAAkAcEPAAHUAcGTAAGkAcIZAAHAAcKpAAGOAcMjAADKAAB4AcPlAACSAcRfAAAkAcpnAcUpAAFgAcaPAcXjAAC-AcZRAADcAAFEAcoRAcdVAAFiAcnXAcmhAchTAAFqAcjZAAFeAcljAADKAAB4AADaAAHgAAFEAAEaAdQdAc1VAcupAAD2AcwTAAD6AcyZAACQAc0nAAFiAABGAc3fAAAkAdPnAc-PAc7jAAC-Ac9RAADcAAASAdAlAACSAdORAdDpAAFgAdNXAdMhAdHTAAFqAdJZAAFeAdLjAADKAAB4AADyAAAoAAAQAAFkAdYnAdTfAAAkAdXRAdWVAAFiAAAmAACGAAEeAd9NAdqdAdhTAdeVAAD6AdgfAAAGAAAUAdlpAdkfAACwAAE-AdplAdojAADOAACCAAE4Ad8XAdxTAduVAAD6AdwfAAAGAAAUAd1pAd0fAACwAAE-Ad7RAd6lAd5jAADOAACCAAE4AAEQAAEoAeRdAeQnAeFTAeCVAAD6AeEfAAAGAAAUAePhAeKpAeJfAABUAAE-AeOPAeNjAAC-AACCAAFWAAB0AAEgAAB2Ag2LAfnbAe8NAeXdAAB2AerpAegTAeblAABQAedfAAAGAefnAAE2AAEaAeiVAAD2AeklAABQAeqnAenfAABWAepRAABmAAFEAAEaAe3lAeuTAAECAewjAADOAe2nAezZAACuAe1RAABmAAFIAAEeAe7nAe6XAAByAAHgAAEaAfOTAe_VAAD6AfJdAfCPAAFUAfEfAAAGAfIRAfHnAABmAAFkAAAQAfNnAfMfAAAGAAAmAAEeAfedAfVVAfSpAAD2AfUnAAAqAAB-AfdnAfaPAfZXAAByAAAoAfcRAABmAAAQAAFkAfmnAflfAfipAABWAfkXAAByAABEAAFSAAEeAgbNAgadAf1fAfspAACwAfuTAAAGAfwjAAA4AfyZAAFwAf0RAAFKAAHyAgDlAf4jAADOAgCRAf7ZAACuAf9pAABQAf_TAAF8AgBnAAG2AACUAADwAgNVAgGpAAD2AgMRAgJjAAGCAgLnAAGQAACUAADwAgVPAgURAgRjAAC-AgThAAG4AACiAADwAgZRAgYhAAG4AACiAADwAACWAg1dAgoTAgfVAAD6AghfAAAGAgnRAgmlAglXAACqAAAoAAAeAAASAg0pAgzjAgsfAAA4AgyRAgvlAABQAgxVAAD2AAAeAACGAACIAACYAACWAiEdAiDNAhybAhZVAg8fAAAmAhIlAg_ZAACQAhBTAAD6AhDjAADOAhFpAABQAhHnAAGQAAIOAhUPAhLjAAC-AhNpAAD2AhPTAAD6AhRZAACQAhTnAAGQAAIOAhYRAhXhAAG4AADoAADsAhffAhcTAAAGAheRAAFKAADsAhnlAhiPAAAgAhmhAhlRAAG4AADsAADoAhtPAhsRAhrhAAG4AAHOAADsAhxhAhwRAAG4AADsAADoAh8VAh1TAAD6Ah3pAAD2Ah7RAh6nAAGQAACUAADsAiCnAiBfAiApAABWAAEGAAAUAAAqAAAKAiqNAipbAielAidhAiKjAADOAiMpAABQAicRAibVAiaXAiRTAACmAiTZAACQAiZnAiYPAiXfAACaAAHKAAIQAAEeAAFuAAIUAADsAADaAioPAinVAimXAijTAAD6AilZAACQAAIWAAFuAAISAAFyAACWAAAKAzFDApoJAlRNAjcdAjDLAiyHAAAKAi0bAAB2Ai2RAACGAi4nAAEeAi6XAABEAi8hAADaAjCVAjBPAjAlAAAgAACSAADcAAFiAjXbAjGHAACWAjIRAACGAjKXAABEAjMnAAEeAjOTAABaAjWlAjRZAABkAjTpAAEWAjVPAAAgAAAiAAG8AjZnAAEeAjbRAACGAABmAkULAjxbAjgHAAAKAjinAAEgAjkhAAB0AjmpAAEkAjoRAACGAjqXAABEAjsTAABaAjujAABuAjwZAABkAACsAjzHAAAKAj1XAABEAj3RAACGAkDnAj6TAABaAj8ZAABCAj-VAAFkAkAjAADMAkCpAABKAAICAkHhAkGPAADyAADcAkTVAkSPAkLTAAAWAkNZAABkAkPjAADuAkRpAAFoAACsAADcAAFiAlGbAknHAkYTAABaAkaRAACGAkcXAABEAkenAACUAkghAACiAkiZAABkAkkjAADKAkmpAAGOAACsAkpRAACGAkrXAABEAkznAkuTAABaAkwZAABCAkyVAAFkAADqAk1TAABaAlFPAk4hAADyAlEfAk7ZAABkAlDlAlCVAk_jAADuAlBpAAFoAACsAADqAAG8AAHMAAAiAlITAABaAlOpAlLnAABKAlNXAABEAAByAlQRAACGAAE8AnLdAmcLAlnHAlWbAACWAlYhAADaAlanAAEeAlcXAAFuAleRAADsAlgTAAF-AliZAACyAlkpAAEiAlmjAAFcAACsAl5bAlqTAAEMAlsXAAEoAlunAAEeAlwRAAEQAlyhAADaAl0ZAAEmAl2pAAEiAl4jAAFcAACsAl7nAAEeAl9hAADaAmHRAmAjAAB6AmGlAmDXAAHgAmFPAAFGAADgAACSAmNXAmKpAAC0AmMlAAHgAACSAmbVAmalAmRpAAEWAmZPAmUTAAEwAmWZAAHiAmYjAAFcAACsAADcAACSAAFiAnCbAmfHAACWAmhnAAEeAmtRAmkTAAACAmmjAAB6AmoZAAD-AmqpAAEiAmsfAAFEAAHMAmvhAADaAnBlAmypAAEWAm4TAm1XAADIAm3PAAEwAAAiAnAfAm7XAAHgAm9ZAAHiAm_jAAFcAACsAAHMAAG8AnEnAAEeAnITAnHRAAACAABmAnKpAAEiAAE2An3HAnqLAnZbAnQnAACUAnSTAAF-AnURAADsAnWXAAFuAnYhAACiAAG4AnbRAADsAnphAneTAACkAnmnAnhZAABCAnjpAABKAnljAACeAAHmAnoPAADoAADeAAG4An2bAntnAACUAnzRAnwTAAACAnyZAAD-AAHsAn1hAACiAAG4AAB2Ao7bAoaLAoJnAn8TAAD0An-XAAByAoARAABmAoIfAoDVAAAUAoHhAoGjAACeAAHmAAG4AAFKAoPRAoMTAAACAoOhAABeAAHwAoZhAoSTAACkAoUXAABwAoYlAoXVAAAcAAGQAAGSAAG4AoyRAodZAAD-AoxlAogTAAACAowfAovnAokjAAB6AompAABKAouPAotVAosXAorhAACaAAHwAAHqAADqAAAiAAHsAAFSAAHCAo6fAo5lAo4hAo3jAACeAAHmAAG4AAHCAAFKApnLApWRApVVApAZAAD-ApUlApDTAAACApFjAAB6ApTPApSfApLpApKhAADQAAHwApRXApQhApPnAACaAAHsAAHwAAHqAAAkAADgAACSAAG-ApanApZjAADMAAHmApmVAplPApkhApjlApifAphjAACeAAHmAAAkAACSAAG4AADcAAFiAAB2AvAHAr3LAqUbAptnAACUAp7dApwNAAB2ApyTAAF-Ap0XAAFuAp2RAADsAp6fAp5VAAAUAAAOAAAsAp9TAAF-AqNNAqApAAGOAqCjAADKAqMVAqFZAACKAqHhAACiAqLPAqKfAAAUAAEKAAEUAAGyAqPRAADsAqTVAqSfAAAUAAAsAAAOArKNAqndAqYnAAHYAqahAAGqAqcRAADsAqeXAAFuAqgpAAHEAqiTAAF-AqkZAACyAqmjAAGcAACsAqpTAAF-AqrZAACyAq1pAquXAAC0AqwhAADQAqynAABKAq0VAAGmAAGuAq9jAq4RAAB6Aq6PAAHcAq8nAADMAAEqArJVArIPArBhAADoArDRAADsArFXAAFuArHnAAHeAACsAAEsAAIAArkdArNTAAF-ArPZAACyArRXAAFuArjfArURAADsAriVArXhAAHOArZnAAHeArhlArgPArdjAAHcArfpAAGmAACsAACgAAA0AAAOAAA2ArmRAADsArsnArrfArqVAAHeAAAOAAAsAr2PAr1VArwTAAAEAr0fArzhAADoAAG4AAAsAAAOAACgAtvbAs8NAsLdAr8RAAGiAr-XAAHWAsAnAACUAsChAACiAsEZAAHAAsGTAAGkAsIjAADKAsKpAAGOAACsAsNnAACUAsPhAACiAslRAsSjAAB6AsgXAsVpAAC0AsXZAADEAsZTAAACAsfPAseVAsdfAADwAAEKAAGyAAEUAskVAsjfAADwAAEKAAGuAstXAsopAAC0AssPAsrlAAHaAAESAAEUAs7VAs6PAs5fAsyZAACOAs0TAAFsAs2jAADKAs4pAAGOAACsAAEKAAEUAAGuAtgdAs_nAACUAtJRAtCTAAACAtEjAAB6AtGZAAD-AtIfAADwAAA6AtRXAtMpAAC0AtOTAADIAtQlAAHaAAG6AtThAACiAtffAtelAtXZAACMAtZTAAFsAtbjAADKAtdpAAGOAACsAAA0AAAsAtinAACUAtoRAtnVAtmZAAD-AAHsAAAOAtulAttfAtshAACiAAG4AAAsAAESAunNAuCdAt7nAt0TAAGAAt2pAABKAt6RAt5jAAB6AACCAAE8AuBRAt-TAAACAuApAAGGAAE2AABmAuanAuFpAABKAuPTAuOVAuNPAuKRAAACAuMXAADIAAE6AAFOAAEGAuZPAuYVAuXRAuUZAABCAuWjAAB6AACCAAE8AAEGAAFOAumVAulPAugTAufRAAACAABmAukRAujZAAB8AAFCAABmAAFOAAAqAu_dAuwTAurXAADIAuvnAuuhAACkAABwAAByAu-fAu3pAu0nAABKAu2XAAC0AAByAu9nAu8lAu7jAADMAACCAABsAAE2AAA6AAB2AxkdAwzNAvqbAvFLAAB2AvRRAvIZAAD-AvKTAAACAvMjAAB6AvOpAAGGAvQfAAFKAAHMAvZnAvUZAABCAvWTAAGAAvYVAAGQAADqAvdXAvclAAGSAAG8AvlhAvgTAACkAvkfAvjVAAAmAADqAAHMAvpfAvoVAAAmAADqAAIIAwiLAv_RAv4nAvvjAAB6AvxZAABCAvzpAABKAv1TAAACAv3lAAG2AACSAv6jAAB6Av8pAAGGAv-fAAFKAAAkAwLnAwCZAABCAwEpAABKAwGTAAGAAwIjAADMAwKVAAGQAAICAwRXAwOpAAC0AwQlAAGSAACSAwbhAwaPAwVTAACkAwZVAwYlAAAgAACSAAFiAADcAwhVAwgPAwffAAAmAAAkAADcAAFiAwqnAwlTAAGAAwnpAABKAwpVAAGQAADqAwyRAwxVAwuTAAACAwwpAAGGAAE2AAAqAABmAxRbAxQLAxBTAw4nAAD0Aw6hAACkAw8RAAACAw-XAADIAxAfAAE-AAAsAxLXAxEnAAByAxGpAAC0AxKPAxJfAAFMAAA6AACgAxPfAxOVAAAUAAAOAAA6AAAKAxjLAxYRAxVTAAACAxXjAAB6AACIAxifAxhlAxghAxdpAADQAxfTAACkAACYAACcAACSAAAkAAAKAygLAyfbAyKNAxznAxqTAAD0AxspAABKAxuZAABCAxwjAADMAxyVAAAqAAIAAyBhAx2TAACkAx4pAADQAyAVAx7jAACeAx_PAx-fAAAUAAEKAAEsAAGyAyJPAyIVAyFpAAEGAyHfAAAUAAEKAAGyAAEUAySnAyNTAAD0AyRfAyQVAAAUAAAOAAA6AyaRAyZVAyWTAAACAyYfAAAUAAA6AAAOAyePAydfAAFMAAAsAACgAACWAzEbAzDNAzCPAzBVAy4RAynZAAB8Ay3lAyqTAAACAy2fAy1hAyujAAB6AywpAADQAy0XAyznAACaAAIaAAH2AAIMAAEKAAESAzAhAy_fAy-lAy9jAACeAAHoAAESAAEKAAHkAADqAAAiAAAKAACWA8lJA3yHA0rLAzidAzLbAACWAzNNAAAKAzXVAzQlAAISAzSfAAGMAzWhAzVnAAGUAAA8AAAuAzdPAzalAAFyAzchAAHSAADSAzhXAzghAAHuAADmAAC2AzkNAAAKAzwbAzrnAzopAAFgAzqVAAAqAAH6AzvVAzufAAAUAABMAAF2A0gVA0PPA0IfAz1TAAAEA0FlAz4ZAACKAz6pAAGmAz8jAAHcA0ERA0DXA0ChA0BnAACaAAHsAAHwAAHqAAHmA0HZAACKAAIGA0ORA0NXA0MTAAAEAAFSAAF0AAAMA0fRA0eXA0dnA0UpAAGYA0WTAAF-A0chA0ZZAACKA0bjAAGaAADiAADmAAGIAAC2AAAAA0qRA0pnA0oXA0nhA0mpAAGYAAH6AAF4AAD4AAF2AAEAA2NbA1SNA0vdAACWA0xTAABaA0zZAABkA1JVA02pAAFoA04jAADKA1CfA07PAAIYA09lAAAeA1BhA1ARAACcAAAAAADSA1InA1HhA1GRAACcAAAMAAAuAABAA1RnA1QRA1NpAAFgA1PhAACcAAH4AAEAAAF2A1UdAACWA2AfA11lA1wVA1ZZAACMA1pPA1cTAAFsA1epAAGOA1ohA1hjAADKA1nRA1mXA1lnAACaAAHsAAHqAAHmAAHwA1vnA1uhA1tjAADKAADiAADmAAGIA10nA1zpAAFgAAH6AAF2A1_nA1-hA19XA18RA17ZAAFeAAIGAAF6AAAyAADSAAA8A2MnA2LhA2KRA2JXA2GpAAFgA2ITAAFqAAFSAAF0AAAMAAAuAABMA3LNA2odA2hnA2cRA2ZXA2UpAABSA2WTAABaA2YjAABcAACCA2bPAADeAAC2A2eTAABaA2gpAAEiAAE8A2nfA2kTAABaA2mpAAEiAAE2AABMA2-XA21nA2sTAABaA2wRA2vjAABcAACCA20hA2zpAABSAAE8AABeA29VA28PA25TAAAWA27pAABSAAE2AAC6AAAqA3KnA3JPA3CTAAAWA3IVA3HhA3GpAAFoAAE6AABwAAD4AAC2AAByA3xdA3mnA3fhA3QTAAEyA3SpAAEiA3eXA3dPA3cRA3XZAAGwA3bVA3ajAAFcAACCAAEGAAE8AAFWAAE6A3llA3kfA3jTAAEuAAFAAAAuAADSA3wVA3vfA3ulA3rTAAEuA3tpAAEWAAE2AAA8AABMAAAqAAB2A6MLA4jbA4GNA33dAAB2A35pAAEkA37jAABuA4BnA3-XAAByA4AVAAAqAAD4A4FfA4EVAAAUAAF2AABIA4WdA4JTAAEMA4PVA4MnAAAqA4OlAAAcAAA8A4VnA4SZAAEmA4UXAAByAAD4AAF2A4enA4ZXAAByA4dfA4cVAAAUAAD4AAF0A4ifA4hPAAFMAAGIAABMA5ZNA4wdA4vlA4qRA4pnAAG2AACUA4ufA4tPAAAgAAAAAAAMAACSA5OXA5NnA5GRA41jAABcA43pAABSA5FhA46TAABaA48ZAABOA5EPA5DVA5CfA5BlAACaAACSAAAkAAICAADgAACiA5MfA5LPA5KjAABoAAHyAAAAAAAMAACUA5YVA5XlA5WPA5VfA5UpAAFoAAIEAAAkAAC2AAAyAAD4A57dA56lA55fA5epAAEWA54VA5vPA5iTAAEuA5kZAAHiA5mjAAFcA5uRA5tXA5shA5rnAACaAACUAACiAAIEAAHyA53hA52XA5zZAAGwA51jAAFcAADgAAC2AACiAAICAAAkAACSA6LVA6KRA6JXA6IPA6HfA6GlA6FhA6EnAACaAACUAACiAACSAAAkAAHUAAHWAAGiAAG-A76bA69NA6gdA6fRA6anA6ZXA6UZAABOA6WhAAG4A6YPAADeAAAiAAFuA6eVA6dfAAAmAABMAADqAADsA68RA67XA62nA6lTAABaA61hA6oZAABOA6qjAABcA6spAABSA60PA6zVA6yfA6xlAACaAAIKAAHMAADqAAAiAAHQA66VA65ZAABOAAIOAADqAAFuAADsA7pdA7cfA7TlA7SPA7RVA7ETAAEuA7GZAAHiA7IpAAEWA7QRA7PXA7OhA7NnAACaAAIOAAHQAAFuAADsAADqAAAiA7bnA7ahA7ZXA7YZAAGwAAIKAAAyAADSAAA8A7ohA7nRA7mnA7lXA7iZAAGwA7kTAAEyAAHMAAFuAABMAAAMAAAuA75nA74hA73fA72lA71PA70VA7zRA7yXAACaAAFuAADsAADqAAAiAAHCAAH0AAGqAAHYA8knA8PNA8OXA8DdA8CRA8BhAAG4AACiAADsA8NRA8MPA8HTAAAWA8LhA8KjAABcAACCAACiAAAiAADsAAFuA8jdA8ihA8hfA8glA8VpAAEWA8fXA8YTAAEuA8ePA8dVA8cRAACaAADsAADqAAAiAAE6AACSAAAkAACiAAB2AACUA_1dA-ANA9hHA9ALA8rbAAB2A8zVA8upAAGmA8wfAAAmA8ynAAGQAABMA8_RA82jAAGaA8-nA85lAAG2A89XA88hAAG4AADSAAAyAAF2AAEAA9SbA9JfA9EVAAAmA9GTAAFSA9IRAAFKAAEAA9RnA9MZAAFeA9QRA9PhAAG4AAAuAAAMAABMA9cnA9ZRA9WhAAG4A9YPAADeAADmA9bVAAGQAAEAA9gfA9fVAAAmAAAqAABMA9tLA9kbAAB2A9sfA9nVAAAmA9rXA9qRAAFKAAEAAAD4AAAkA95bA94RA91nA9yhAAG4A90PAADeAAAiA93fAAFKAABMAADsA9_nA9-RA99hAAG4AACiAADsAACUA-0LA-JbA-IVA-FfAAAUA-HnAAAqAABMAAAOA-jHA-iVA-hPA-OTAAAEA-gfA-RZAACKA-flA-enA-dRA-WpAAGmA-YjAAGaA-cXA-bhAACaAACEAABEAACGAABGAAH8AAA6AACgAAAOA-zRA-yXA-xnA-whA-vPA-uVA-tfA-slAACaAACSAAAkAAAOAACgAACiAACUAABEAACGA_ibA_hHA_UnA_TXA_SRA_JhA-8ZAAFeA--TAAFqA_ApAAFgA_IPA_HVA_GfA_FlAACaAAH8AAA6AAAOAACgA_RPA_MZAAFeA_QTA_PfAAFsAAAuAACEAACgAACGAABEA_gVA_ffA_elA_dPA_aTAAFsA_cZAACMAABGAACgAAA8AABMAAAOAAAKA_0HA_znA_yhA_xfA_wlA_vPA_uVA_tXA_sRAACaAACGAABEAAAOAACgAABsAABYAAB0AAEgAAAKBBzNBA0LBAFbBAEnA__HA_8pAAFgA_-VAAAqAAIABABXAAByBADVAAAqAAD4AAEeBAzHBAynBAjRBAcXBAbhBAMpAAGYBAOjAAGaBAaVBARTAAF-BATZAACKBAZPBAYfBAXlAACaAAESAAEKAAEsAAIAAADaBAihBAhlBAgpAAHGAAH-AAAyAADaBAxPBAwfBAvVBAoTAAAEBAulBArZAACKBAtjAAHcAAFIAAESAAEAAAAMAAAAAAEeAACWBBgHBBPbBBOnBBNhBA6pAAFgBBMXBBLfBBKVBA_ZAACOBBBTAAFqBBDjAADKBBJPBBIRBBHlAACaAAESAAFIAAEsAAIAAAEKAAH-AADaAAEeBBfVBBePBBdXBBcRBBbnBBahBBZfBBYlAACaAAESAAEKAADaAAEeAAEQAAEoAAFOAAE0BBybBBxVBBwPBBvlBBufBBthBBsRBBrXBBqnAACaAAEeAAFuAADsAADaAAEKAAESAAAiAADqAACWBCRLBB6bBB5nBB4RAABmAACGAAEeBCQHBCPRBCOVBCNXBCMPBCBTAAAEBCLnBCKhBCJfBCGZAACKBCIlAACaAAESAAA6AACEAAEeAACgAABEAAAOAACGAACWBCpHBCobBCnnBCmfBCllBCkhBCjVBCiPBCbZAACMBCdpAAFgBChXBCgRAACaAACGAABEAACgAAAOAADaAAESAAEKAAEeAAB2AAAKBiqBBSRDBIyJBFjdBDmNBDJLBCyHAAAKBC0bAAB2BC2nAAEeBC4fAAEKBC6lAAESBC8hAADaBC-VAAAOBDAPAACgBDIZBDHpBDEXAABEBDGRAACGAACaAAFgAACMBDhbBDMHAACWBDORAACGBDQVAAAOBDSXAABEBDUPAACgBDgTBDXnAAEeBDZhAACEBDbfAAA6BDfZBDelAAESAACaAACKAAAEBDjnAAEeBDlRAACGAABmBEmLBD7HBDqbAACWBDsVAADqBDuPAAAiBDwlAAESBDyfAAEKBD0hAADaBD2RAADsBD4XAAFuBD6nAAEeAACaBENbBD-VAAE0BEAPAAFOBECXAAEoBEERAAEQBEGnAAEeBEIhAADaBEKfAAEKBEMlAAESAACaBEPnAAEeBERhAADaBElpBEUXAAH-BEWfAAEKBEYVAAIABEkZBEjTBEijBEdPAAEsBEfRAAFIBEhlAAESAACaAADKAAFqAACOAAFgBFWbBEpHAACWBErnAAEeBE7RBEuPAAAABEwfAAAMBEyVAAEABE6TBE1lAAESBE5ZBE4jAAFIAAHcAACKAAAEBFDXBE-hAADaBFAlAAAyBFCpAAH-AAHGBFFhAADaBFVpBFUjBFJVAAIABFTTBFSZBFNPAAEsBFPfAAEKBFRlAAESAACaAACKAAF-AAGaAAGYBFYnAAEeBFeHBFdXBFcVAAD4AAAqAAByBFipBFhVAAIAAAAqAAFgBHZNBGmLBF5bBFoHAAAKBFqnAAEgBFshAAB0BFufAABYBFwlAABsBFyPAACgBF0VAAAOBF2XAABEBF4RAACGAACaBF7HAAAKBGJnBF-VAAAOBGAfAABMBGClAAA8BGEPAACgBGITBGHZAABGAACMAAFsBGLXAABEBGNRAACGBGXhBGQPAACgBGWZBGTTAACEBGVfAAAuAAFsAAFeBGlZBGkTBGjpBGcPAACgBGeVAAAOBGgfAAA6BGilAAH8AACaAAFgAAFqAAFeBHSbBG5HBGqRAACGBGsXAABEBGunAACUBGwhAACiBGyPAACgBG0VAAAOBG2fAAAkBG4lAACSAACaBG7VAAAOBG9PAACgBHRTBHAfAAA6BHQZBHDlAAH8BHFnAABGBHHRAACGBHPpBHOjBHLXAABEBHNhAACEAACaAAGaAAGmAACKAAAEBHUVAAAOBHYfBHXnAABMAAAqAAAUBH5HBHuLBHjbBHenAACUBHgRAADsBHihAACiAAG4BHlRAADsBHpnBHofAABMAAFKBHthBHsPAAAiAADeAAG4BH4bBHxfAAAkBH3VBH0XAAD4BH2RAAEAAAFKAAAmAAB2BIbLBIKbBIBnBH-fAABMBIAVAAAqAAAmBIFRBIEVAAEAAAGQBIJhBIIPAADmAADeAAG4BIUfBINnAABMBITZBIQRAAAMBIShAAAuAAG4AAFeBIaVBIZTBIYRAAEAAAFKAAFSAAAmBIxbBIqVBIfRAAEABIpjBIinAAF2BIolBIlXAAAyBInhAADSAAG4AAG2AAGaBIwpBIvfBIunAABMAAGQAAAmAAGmAAB2BNmHBLNLBJgbBI3nAACUBJNNBI6dAAB2BI8hAACiBI-fAAAkBJAlAACSBJMpBJDXAAE6BJLTBJGPAAAiBJIVAADqBJKRAADsAACaAAEuAAEWBJPXAAFuBJbdBJSRAADsBJUPAAAiBJaTBJXhAACiBJZjAACCAABcAAAWBJdRAADsBJfhAACiAAG4BKeNBJzdBJknAAHYBJmhAAGqBJofAAH0BJqlAAHCBJsPAAAiBJuVAADqBJwRAADsBJyXAAFuAACaBKBfBJ2hAAAuBJ4RAAAMBJ6nAABMBJ8XAAFuBKAZBJ_TAAHMAAEyAAGwBKLlBKEnAAA8BKGhAADSBKIXAAAyBKKZAAIKAAGwBKNPAAAiBKPVAADqBKdTBKcZBKbpBKURAADsBKWXAAFuBKYhAAHQBKanAAIOAACaAAEWAAHiAAEuBK8dBKhRAADsBKjXAAFuBKpnBKmVAADqBKoZAAIOAABOBK7TBKshAAHQBK6ZBK5jBK4pBKxPAAAiBKzVAADqBK1fAAHMBK3lAAIKAACaAABSAABcAABOAABaBK-RAADsBLEnBLBVAADqBLDfAABMAAAmBLGXAAFuBLMZBLLhBLKPAAAiAADeAAG4AABOBM3bBMCNBLhdBLSVAAG-BLURAAGiBLWXAAHWBLYPAAHUBLafAAAkBLclAACSBLehAACiBLgnAACUAACaBLjlAACSBLlfAAAkBMBpBLoVAAICBLyPBLrhAACiBLtXAAC2BLxZBLwjAADgAAFcAAGwBMATBL_ZBL-jBL3RAAHyBL5XAAIEBL7hAACiBL9nAACUAACaAAFcAAHiAAEuAAEWBMsdBMPXBMGVAAD4BMIlAAAyBMKPAAC2BMMfAAAkBMOpAAIEAAFoBMRnAACUBMZRBMUfAAAMBMWPAAAABMYjAAHyAABoBMrjBMqpBMdhAACiBMpTBMoZBMhPAADgBMjVAAICBMlfAAAkBMnlAACSAACaAABOAABaAABSAABcBMulAACSBM0RBMxfAAAMBMzPAAAAAAAgBM2nAACUAAG2BNVNBNGdBM_nBM8fAABMBM-PAAGIAAFMBNFXBNCfAAF0BNEVAAD4AAAUAAByBNUTBNPVBNKnAAF2BNOZBNNXAAD4AAByAAEmBNTnBNSlAAA8AAAcAAAqAAEMBNldBNkpBNjjBNenBNbfAABIBNdVAAF2AAAUBNiXBNhVAAD4AAAqAAByAABuAAEkAAB2BQuLBPNbBOQNBNrdAAB2BN3nBNuVAAAqBNwfAABMBNylAAA8BN2TBN1pAAE2AAEWAAEuBN_hBN6lAADSBN8fAAAuBN-TAAFAAAEuBOPTBOOpBODXAAE6BOFPAAFWBOHRAAE8BONZBOKVAAEGBOMjAACCAAFcAAGwAAEiAAEyBO0dBOfXBOUnAAByBOWPAAC2BOeTBOZVAAD4BObhAABwBOdpAAE6AAFoAAAWBOpnBOiVAAAqBOkPAAC6BOoTBOnpAAE2AABSAAAWBOzTBOwRBOthAABeBOvpAAE8AABSBOyjAACCAABcAABaBO8nBO3fAABMBO7TBO6pAAE2AAEiAABaBPCRBPBTBPApAAE8AAEiAABaBPGXBPFPAAC2AADeBPMpBPLTBPKjAACCAABcAABaAABSBQJNBQIdBPdfBPSnAABMBPUhAAAuBPWRAAAMBPYXAAF0BPcpBPbTAAFSAAFqAAFgBPplBPgnAAA8BPihAADSBPkXAAAyBPmRAAF6BPoZAAIGAAFeBPvVBPsnAAF2BPupAAH6AAFgBQHZBP4PBPznAAGIBP1hAADmBP3jAADiAADKBQGTBQFpBP8hAAHwBQEjBP_RAAHmBQBXAAHqBQDnAAHsAACaAADKAAGOAAFsAACMAACWBQtdBQsTBQrZBQWVBQPnAAF2BQRRAAEABQVpBQUhAAH4AACcAAFgBQqpBQpjBQgfBQbnAABABQdhAAAuBQfRAAAMAACcBQoPBQnlBQkhAADSBQmRAAAAAACcAAAeAAIYAADKAAFoAABkAABaAACWBR4dBR3NBRsbBQ9VBQ0RAAEABQ2nAAF2BQ4XAAD4BQ6hAAF4BQ8pAAH6AAGYBRPPBRARAAAABRCXAAC2BREnAAGIBROpBRNTBRIhAADmBRMZBRLjAADiAAGaAACKAAF-AAGYBRXfBRSRAAAMBRUXAAF0BRWTAAFSAAAEBRrTBRclBRbZAAIGAACKBRqZBRppBRojBRhRAAHmBRjXAAHqBRlhAAHwBRnnAAHsAACaAAHcAAGmAACKAAAEBRynBRvVAAF2BRxfAABMAAAUBR2pBR1VAAH6AAAqAAFgAAAKBSQbBSPNBSGVBSBPBR-XAAC2BSAhAADmAAHuBSFlBSEhAADSAAHSAAFyBSOlBSNfBSKhAAAuBSMnAAA8AAGUAAGMAAISAAAKAACWBbvJBWYHBT1dBS6LBSXbAACWBSZNAAAKBSbPAAAiBSdVAADqBSnRBSghAAHkBSifAAEKBSklAAESBSmjAAHoAACeBS5ZBSqlAAESBS4TBStfAAEKBSvhAAIMBS3jBS2pBSzXAAH2BS1nAAIaAACaAADQAAB6AAACAAB8BS8bAACWBTSNBTLnBTERBTBPAACgBTDfAAAsAAFMBTGVAAAOBTKTBTJfAAA6AAAUAAACBTRTBTOfAAA6BTQVAAAOAAAUAAD0BTqnBTdhBTWPAAEUBTYVAAGyBTcpBTbfAAEKAAAUAAEGBTpTBTopBThVAAGyBTnjBTkPAAEsBTmfAAEKAAAUAACeAADQAACkBT0TBTzpBTyZBTxjBTwVAAIAAAAqAADMAABCAABKAAD0BUnNBUKbBT5LAAAKBUFRBT8fAAAkBT-lAACSBUAhAACcBUEpBUDTAACYAACkAADQBUJTBUIjAACIAAB6AAACBUMLAAAKBUcTBUTXBUQfAAA6BUSVAAAOAAAUBUbnBUapBUXPAACgBUZfAAA6AAFMAAC0AAByBUmnBUlhBUkRBUjXBUifAAAsAAE-AADIAAACAACkAAD0BVxbBU6LBUznBUsRAABmBUuVAAAqBUyTBUxpAAE2AAGGAAACBU5TBU4pBU3VAADqAAGQAABKAAGABVeRBVTnBVOXBVFhBVAVAAFiBVCPAADcBVEfAAAkAAAmBVHPAADcBVNTBVKVAAFiBVMlAACSAAAgAACkBVSpBVRlAACSAAGSAAC0BVdZBVcpBVbTBVajBVZVAAICAAGQAADMAAGAAABKAABCBVmnBVljBVkpBVjfAAAkAAFKAAGGAAB6BVwjBVvZBVupBVtTBVslAACSAAG2AAACAABKAABCAAB6BWXLBWMRBWFnBWCXBV7hBV4fAAIIBV6VAADqAAAmBWBTBV-fAAHMBWAVAADqAAAmAACkBWElAAG8AAGSBWLZBWKTBWJVAADqAAGQAAGAAABCBWWZBWVTBWUjBWTpBWSfAAHMAAFKAAGGAAB6AAACAAD-AAB2BZiLBXrbBW0NBWddAAB2BWtTBWgfAAA6BWopBWjnAAE2BWllAABsBWnjAACCAADMBWsnBWrXAAByAAC0AABKBWzXBWwnAAByBWyhAABwAACkAADIBXadBXDnBW4VAAAqBW6PAAFOBXATBW9RAABmBW_ZAAFCAAB8BXCRAABmAAACBXZpBXQTBXHPAAFOBXJVAAEGBXLRAAE8BXPZBXOjAACCAAB6AABCBXSVAAEGBXUPAAFOBXYRBXXXAAE6AADIAAACAABKBXinBXdRAABmBXhTBXgpAAE2AAGGAAACBXqTBXppBXmRAAE8BXojAACCAAB6AABKAAGABYfNBX8dBX7nBX2RBXxlAAESBXzfAAAsBX1hAAG4AACiBX4VAAAOBX6ZAAHsAAD-AACUBYenBYVRBYOXBYNhBYCfAAAsBYElAAA0BYMZBYLTBYKjBYJpAACsAAGOAADKAAFsAACMAACiBYUpBYTTBYSlAAG6AAHaAADIAAC0BYdTBYcjBYbZBYafAAA6AADwAAD-AAB6AAACAACUBZRdBZQnBZPhBY6RBYzXBYmVAAGuBYoPAAEUBYqfAAEKBYyZBYxTBYwjBYvpAACsAAGOAADKAAFsAACOBY5pBY2PAAEUBY4lAAESAAHaAAC0BZOjBZBXBY-VAAGuBZAfAAEKAADwBZNpBZMZBZLTBZGPAAEUBZIVAAGyBZKfAAEKAADwAAACAADEAAC0AAB6AACiAACUBZhRBZgXBZfnBZehBZdZBZcTBZbjBZapAACsAAGOAADKAAGkAAHAAACiAACUAAHWAAGiBbGbBaRNBZ4dBZ3RBZynBZpPAACgBZrVAAAOBZxTBZufAAAsBZwhAAG4AADoAAAEBZ0fAAAsBZ2VAAAOAAHeAADsBaQTBaPZBaOXBZ9fAAA2BaNRBaAVAAAOBaMhBaLnBaElAAA0BaGPAACgBaKjBaJpAACsAAGmAAHcAAHeAAHOAADsAAFuAACyAAF-Ba1dBa0TBazZBaqpBajjBaYVAAIABaaPAAEsBaihBahRBagXBafnAACsAAHeAAFuAADsAADoBapRBaoPBannAAEqAADMAAHcAAB6BayXBaxhBawnBavVAAGuAAGmAABKAADQAAC0AACyAAF-BbFnBbEhBbDRBbCXBbBpBbATBa_ZBa-jAACsAAGcAACyAAF-AAHEAAFuAADsAAGqAAHYBbunBbhdBbgTBbRNBbQRBbNVAAAOBbPfAAAsAAAUAADsBbfpBbejBbVVAAGyBbdZBbchBbZPAAEUBbbfAAEKAAAUAACiAACKAADKAAGOAAF-BbtNBbsTBbrXBbqRBbnfAAAsBbpVAAAOAAAUAADsAAFuAAF-AAB2AACUBgHNBeOdBdjHBcgbBb1LAAB2BcHRBcEnBb5VAAFiBb7PAADcBb9hAAG4Bb_lAACSBcBfAAAkBcDjAAHmAACeBcGjAAHmAADMBcJVAAG-BcfZBcMlAACSBceTBcdjBcQPAADgBcSfAAAkBcapBcVXAAHqBcXhAAHwBcZnAAHsAACaBcchAAHwAADQAAB6AAACAAD-BdCLBcrRBckfAAFKBcmlAAHCBcohAAG4BcqjAAHmAACeBdBZBculAAHCBdATBcxfAAFSBcznAAHsBc_jBc-pBc3PAAAiBc5VAADqBc7XAAHqBc9hAAHwAACaAABKAAB6AAACAAD-BdUnBdPRBdGhAAG4BdOTBdNXBdKlAAGSBdMVAAGQAAAcAABwAACkBdTTBdShAAHwAABeAAACBdiTBdhXBdgRBdZfAAFKBdfVBdchAAG4BdejAAHmAACeAAAUAABmAAByAAD0BdxLBdmbAAB2BdwnBdrRBdqhAAG4AACiBdvTBduZAAHsAAD-AAACAACUBeDbBeCRBd1hAAG4BeBTBd6nBd5PAADeAADoBeAZBd_pBd-jAAHmAACeAABKAABCAACkAADsBeNnBeMTBeLRBeKXBeJhAAG4AACiAAFuAADsAAF-AACUBe-LBeZbBeYnBeVTBeUpAAE2AAEiBeXRAABmAAACAAEeBe9HBe8nBexRBewhBeflAAG8BevpBeqTBejfAAHMBepXBeoZBenjAACsAAFcAAHiAAHgBeuXBetPAAAiAAEwAADIAAEWAADaBe7TBe6jBe5ZBe4pBe3fAAHMAAFEAAEiAAD-AAB6AAACAAEeAACWBf0HBfjbBfinBfhhBfYRBfTXBfGVAAFiBfIlAACSBfSpBfLPAADcBfRTBfQZBfPjAACsAAFcAAHiAAEwAAEWBfXpBfWlAACSAAHgAAC0BfgjBfblAACSBffXBfePAADgAAFGAAHgAAB6AADaAAEeBfzTBfyXBfxnBfwRBfvhBfuZBftpBfsjAACsAAFcAAEiAAEmAADaAAEQAAEeAAEoAAEMBgGbBgFhBgEnBgDXBgCRBgBTBgAZBf_pBf-jAACsAAFcAAEiAACyAAF-AADsAAFuAAEeAADaAACWBh9dBhGLBgVbBgUTBgPpBgORAAE8AACGBgTnBgSXAAByAABEAABKAABaBg1HBg0RBgzXBgsnBgrTBgcPAAAiBgqhBgffAAHMBgpZBgilAAG8BgkVAADqBgojBgnpAACsAAFoAADuAABkAADyAABaBgyTBgxZBgwVAADqAAFkAABCAABaAABEAACGBhFTBhERBhDXBhCnBhBhBhAZBg_jBg-pAACsAAGOAADKAABkAACiAACUAABEAACGAABaBhqbBhpHBhoXBhnRBhcnBhZhBhOVAAFiBhQPAADcBhYTBhXZBhWjBhVpAACsAAFoAADuAABkAAAWBhbPAADcAADyBhmTBhlZBhkVBhjjBhipAAICAABKAADMAAFkAABCAABaAACGAABEAAAKBh8HBh7nBh6hBh5pBh4RBh3XBh2TBh1jBh0ZAACsAABkAABuAABaAABEAACGAAEkAAB0AAEgAAAKBiXLBiEbBiDnBiCRAABmAACGAAEeBiWHBiVRBiUXBiTnBiSTBiLlAAG8BiRZBiQpBiPPAAAiAAAgAAEWAABkAABaAAEeAABEAACGAACWBipHBiobBinRBimnBilXBikhBifVAAFiBihPAADcBijlAACSAAAgAADaAABEAAEeAACGAAB2AAAKByQDBrZJBnGHBkjLBjWdBixNAAAKBizbAACWBi_lBi2PAAFyBi4VAAISBi6XAAFuBi-TBi9ZAAIWAACQAAD6BjBhAADaBjVjBjUpBjFRAADsBjHVAAIUBjJXAAFuBjTTBjSZBjNnAAEeBjPPAAIQBjRfAAHKAACaAACQAACmAABQAADOBjYNAAAKBjqbBjhVBjcnAAAqBjefAAAUBjgpAAEGAABWBjpTBjopBjlRAADsBjnnAACUAAGQAAD2AAD6BkEVBj_fBj4lBjzPBjwhAADoBjyRAADsAAG4Bj1RAADsBj3hAAHOAAG4Bj-PBj7hAADoBj9RAADsAAG4AAAgBkDTBkCRAADsAAFKAAAGBkifBkXlBkMPBkJRAADsBkLhAADoAAG4BkWjBkVpBkUTBkTZBkSnAAIOAAGQAACQAAD6AAD2AAC-BkhZBkgTBkfjBkepBkdnAAIOAAGQAABQAADOAAD6AACQAAAmBlzbBlANBkndAACWBk1TBkqpAACYBksjAACIBk0fBkvRAACGBkzlBkyVAAAeAAD2AABQAAA4Bk_VBk-fBk5RAAASBk7lAAAeBk9XAAAoAACqAAAGAAD6BlCdAACWBlofBlblBlSVBlLPBlIRAADwBlKhAACiAAG4BlNRAADwBlRjBlQhAACiAAG4AAC-BlapBlVRAADwBlZjBlYnAACUAAGQAAGCAAD2BlnjBleRAADwBlmZBllpBlkTBljnAACUAAG2AAF8AABQAACuAADOBlypBlxTBlwjBlvZBluRAAHyAAFKAAFwAAA4AAAGAACwBmfNBmOTBl_dBl4nAAEeBl6fAAFSBl-pBl9XAABEAAByAABWBmJVBmCnAAFkBmGPBmFRAAAQAABmBmIXAAAoAAByBmNpBmMnAAB-AAAqAAD2BmeVBmVdBmSnAAEeBmUfAAAmAAAGBmdPBmcfBmZRAAAQBmbnAAFkAABmAAAGAAFUAAD6BnFdBmypBmnlBmknAAEaBmmXAAHgAAByBmxTBmwjBmrnAAEeBmvZBmuRAAFIAABmAACuAADOAAECBm-TBm9VBm8lBm3nAAEaBm7fBm6RAAFEAABmAABWAABQAAD2BnElBnDfBnCnAAEaAAE2AAAGAABQAAB2BpgLBoBbBneNBnLdAAB2BnNnAAEgBnZTBnQhAAB0BnWpBnTPAAFWBnVjAACCAAC-BnYfAAE-AABUBndVBncfAAAUAAAGAAD6BnydBnhXAAEoBntTBnqpBnlRAAEQBnnlAAE4BnpjAACCAADOBnsfAAE-AACwBnxVBnwfAAAUAAAGAAD6Bn8TBn5pBn2lAAE4Bn4jAACCAADOBn7fAAE-AACwBoAVBn_fAAAUAAAGAAD6BoxNBoMdBoFnAAEeBoLfBoIRAACGBoKVAAAmAAFiAAAkBooVBonfBoQnAAFkBoiPBohlBoURAAAQBogpBoXXAAAoBoZhAADyBofTBoeZBodjAAB4AADKAAFeAAFqAAFgAACSBomjBolRAAASAADcAAC-AAAkBowpBovTBouZBotnAABGAAFiAACQAAD6AAD2BpPdBpOlBpNfBo2nAAEaBpMpBpHPBo6RAAFEBpGVBo9XAAHgBo_hAADaBpFTBpEZBpDjAAB4AADKAAFeAAFqAAFiBpLjBpKRAAFEAADcAAC-AAFgAAAkAACSBpfVBpelBpdfBpcPBpbTBpaZBpZpBpYjAAB4AADKAAGOAAHAAAGkAAHUAAAkAACSAAG-BrAbBqFNBpsdBplRAACGBprVBponAAEeBpqfAAAmAAIIAADqBqEVBqDPBpwRAAAQBpynAAFkBqCfBqBlBp2XAAAoBqApBp_TBp6hAACEBp-ZBp9jAAB4AAGaAACyAAF-AAGYAAG8AAIIAAAiAADqBqvdBquTBqhpBqgZBqZjBqMRAAFIBqOnAAEeBqYlBqRXAAHgBqXPBqWVBqVfAAB4AAIIAADqAAAiAAG8BqfPBqeRBqdlAAFGAADOAAGaAAAiAACyBqtVBqslBqrfBqqPBqnRAAFEBqpnAAEaAAHGAAAiAACwAABQAADqAAF-Bq_fBq-lBq9VBq8PBq7pBq6jBq5TBq4ZAAB4AACyAAF-AAGcAAHEAAAiAADqAAHCAAH0BrYVBrJNBrITBrFnAAFkBrHRAACGAABmAAF-BrXdBrWTBrVlBrOnAAEaBrUpBrTPBrSRAAFGAABmAAAiAAFgAACSAAF-AAB2AADqBvhdBtiNBtBHBsMLBrfbAAB2BrhnAAHYBr3fBrkhAAGqBrulBrnVAAAmBrpRAADsBrrXAAFuBrtTAAFSAACmBr2jBrxRAADsBrzVAAAmBr1TAAFSAAD6AABiBsLpBsKjBsJTBr8hAAGqBr-XAAFuBsAPAADiBsIZBsDRAADsBsFVAAH6BsHlAAIGAACaAAC8AAAGAAA4AABWBssbBsPRAAGiBsRXAAHWBsZVBsUfAAAmBsWnAACUBsYpAAH6AABWBsrTBsqjBspZBsenAACUBsopBshhAACiBsjPAADiBslfAAFSBsnlAAIGAACaAAD2AACQAACoAACmBs2TBszVBswfAAAmBsypAAH6AACwBs1fAAFSAAAUBs6pBs5VAAH6AAD6BtAlBs_fBs-VAAAmAAD2AAAGAABQBtRLBtEbAAB2BtQfBtHVAAAmBtPlBtOpBtLPAAAgBtNTAAFSAAD6AAD2AACSAAAkBtdbBtcVBtVfAAAmBtbPBtYlAAAgBtapAAH6AABQAAAiAADqBthVBtgfAAAmAAAkAADqBumLBtvbBtuTBtppBtoPAAFWAACgBttVBtsfAAAUAACwAAAOAABaBuVHBuUTBuTZBuKpBuFjBt2hAAHQBt4XAAFuBt6RAADsBuEfBt9nAAIOBuDlBuCPBuBVAAB4AAAOAACgAAA0AAAsBuJPBuIRAADsAABcAACgBuSVBuNnAAHeBuRfBuQRAADsAAHIAABWAAAOAABkAABaBulTBukpBujZBuijBuhVBugfBuflBuePAAB4AACgAACSAAAkAAAOAADKAABkAAGOAABaBvObBvNHBvMTBvDpBvCZBu5jBuuRAAHyBuwXAAIEBu4fBu3lBu2PBu1VAAB4AAAOAACgAAA0AAAsBvBPBu8XAAIEBvARBu_fAADwAAA4AABcAACgAABkBvLlBvKVBvJfBvIXAAHaAABSAACwAAAOAABQAABaAAAKBvgHBvfpBveTBvdjBvcZBvbfBvalBvZVBvYPAAB4AACgAAAOAABsAABYAABkAABuAABaAAEkAAAKBxfNBwYLBvzbBvypBvtTBvonAAE2BvqPAAFWBvsjAACCAAC-BvxPBvwVAAEGAAD6AAFUAAEiBwXHBwWlBwJVBwIfBwFPBv6hAADoBv8nAAHeBwEZBwDTBwCjBwBpAAB4AAEiAAFcAAEyAAG0BwHhAAHOAAEUAAEKBwVpBwUTBwTZBwSjBwPhAAHQBwRnAAIOAAGyAAFcAACQAAD6AAD2AAESAACWBxMHBw7bBw6lBw5fBwyVBwtPBwgXAAHaBwihAACiBwsZBwrjBwmRAADwBwqTBwppAAB4AAEiAAEyAAFcAAGwBwxjBwwhAACiAAEUAAC-Bw4pBw1XAAHaBw3hAACiAAGuAAD2AAEKAAESBxLTBxKVBxJPBxIZBxHpBxGjBxFfBxElAAB4AAESAAEKAAFcAAEiAAEmAAFOAAE0AAEMBxebBxdVBxcPBxblBxafBxZZBxYpBxXTBxWjAAB4AAFcAAF-AAEiAACyAAEKAAESAAAiAADqAACWBx5LBxobBxnTBxmpBxllAAE4AAESAAEiAABaBx4HBx3lBx2VBx1fBx0PBxvhAADoBxzZBxyRAADsAAG4AABkAACgAAEKAAAOAAESAACWByPHByObByNlByMfByLVByKPByBXAAHaByJZByIpByHjByGTAAB4AABaAAFcAABSAABOAACgAAAOAAEKAAESAAB2AAAKB_GJB6LHB0kLByndByaVByXfAAGMByZnAAGUAABMBymRBydhAAHkBylnBykPByhbAABmByjlAAFyAADSAADmAAF2AAEABypNAAAKB0RnBz8RBytbAABmBzrXBzahBzRPBzGVBy9fBy0lAACaBy8ZBy7TBy6jBy5pAACsAABQAADOAAF8AACuBzFTBzEZBzDjBzCpAACsAACwAAA4AAFwAAAGBzQfBzPpBzOZBzNTBzMjAACsAAGCAAD6AACQAAD2AAAmBzZjBzYTBzXZBzWpAACsAAGKAAC8AAFUAAC-BzqTBzpPBzoVBznlBzmfBzlZBzkjBzjpAAB4AADQAACeAADYAAAuAADSAAF4AADmAACkBz7lBz6fBz5VBz4PBz3pBz2TBz1ZBz0jAAB4AAGEAADEAADIAAC0AAC2AAD4AAF0AAAyB0QVB0PfB0AbAAAUB0OlB0NPB0MhB0LjB0KpB0JTB0IZAAB4AAD-AAACAAGGAAB6AAG4AAAAAAF6AAAMAAEAB0jfB0iVB0hlB0gPB0XbAAAUB0fZB0eTB0djB0cpAAB4AABKAADMAAGAAABCAAGIAAA8AAF2AABMB2sbB2TfB0wNB0pdAACWB0rPAAIYB0vTB0ujAACIAAC-AAFUB0ydAACWB2AlB1vVB1ePB1VRB1MXB1DhB06nAACaB1CZB1BTB1AjB0_pAAB4AABKAADMAAGAAABCB1LTB1KZB1JjB1IpAAB4AADQAACeAADYAACkB1UpB1TTB1SZB1RjAAB4AAGEAADEAADIAAC0B1djB1cTB1bZB1apAAB4AAGGAAD-AAACAAB6B1uRB1tXB1shB1rnB1qjB1pTB1oZB1npAACsAAGKAAC8AAFUAAC-AAGIAADmAAC2AAAAB1_RB1-nB19hB18XB17pB16jB15TB14ZAACsAACQAAD6AAGCAAD2AAD4AAF4AAF2AAEAB2SRB2RXB2QnB2PhB2OPB2NZB2MpB2LTB2KjAACsAADOAAF8AABQAACuAAAgAADSAAA8AAAyAAF6B2rnB2qRB2bNB2YdAACWB2ahAACcAAAuB2ddAACWB2pXB2ohB2nTB2mZB2ljB2kpAACsAACwAAA4AAFwAAAGAAAuAAF0AAAMAABMB5wnB5XTB5CVB4pPB3sNB2zdAAGQB3fXB3SRB3HhB3AfB25lAACaB2_ZB2-jB29pAACsAABQAADOAACuB3GZB3FjB3EpAACsAACwAAA4AADAB3RfB3QlB3PZB3OjB3NpAAB4AADQAACeAADUAADSAAAuB3ehB3dfB3clB3bZB3ajB3ZpAAB4AAD8AAB6AAD-AAEEAAAMAABeB3rpB3qhB3pZB3ojB3nfB3mlAAB4AAAyAADCAADGAADEAABwAAC0B4aXB4LRB4AhB35fB3ylAACaB34ZB33jB32pAACsAABQAADOAACuB3_ZB3-jB39pAACsAACwAAA4AADAB4KZB4JfB4IlB4HjB4GpAAB4AADQAACeAADSAAAuAADUB4ZdB4YhB4XfB4WlB4VZB4UjB4TpAAB4AAD8AAB6AAD-AAEEAAAMAABeAAB2B4odB4npB4mhB4lZB4kjB4jfB4ilAAB4AAAyAADCAADGAADEAABwAAC0AAB2B5BXB5ARB43NB4udAAGQB42hB41jB40ZB4zpAACsAAC4AAC8AAC-AADmB4_jB4-ZB49pB48hAACsAADmAAC4AAC8AAC-AAAAAAC2B5WpB5VjB5UZB5ThB5ONB5JdAAHsB5NRB5MXAACsAAD4AAEAB5SRB5RXAACsAAD4AAEAAADkAACQAAFaAAD2B5vhB5uRB5tfB5slB5lNB5edAAFKB5kPB5jVB5iXAACaAADIAAD6AAFUB5rPB5qVB5pXAACaAADIAAD6AAFUAAECAAAGAAACAACkB6KTB6JVB6IfB6HPB6GlB5_NB54dAAAgB5-ZB59pB58jAAB4AADMAABKAABCB6FZB6EpB6DjAAB4AADMAABKAABCAAA8AAC6AABMAAAqAAD0B8bLB6cbB6XnB6UTB6RpAAE2B6ThAAFAAADQB6WVAAAqAAD6B6bfB6aVAAAUAAF2AABMB8anB75XB74fB7JNB6mdB6jRAAFKB6lVAAAmAAEAB7IhB7HjB6-VB69lB60PB6tRAACaB6zTB6yZB6xpAAB4AAGOAAD-AAACB68RB67TB66ZB65pAACsAAGOAAC8AAFUAAAAAACSB7GpB7FZB7ERB7DTAACsAAD6AAEAAACQAAD2AADKAACiB7tdB7shB7rjB7iVB7hlB7YPB7RRAACaB7XTB7WZB7VpAAB4AAGOAAD-AAACB7gRB7fTB7eZB7dpAACsAAGOAAC8AAFUAAAAAACSB7qpB7pZB7oRB7nTAACsAAD6AAEAAACQAAD2AADKAACiB73RB72hB71PB70VB7zlAACaAACSAAG-AAHUAACiAAGiAAAkB8ZlB8YVB8XfB8KNB7_dAAAmB8JPB8IpB8HTB8GjB8FZAAB4AADEAADKAADIAAC0AAC2B8WdB8VPB8UpB8TTB8SjB8RZAAB4AADEAADKAADIAAC0AAC2AAHWAAAkAAD4AAAyAACUB-pbB-oVB-nPB-EfB9NNB8idAAAmB88lB87RB86XB8xhB8onAACaB8wZB8vTB8ujB8tpAAB4AABKAADMAAF-AABCB85TB84ZB83jB82pAAB4AADQAACeAACyAACkAAFuAADsB9MZB9LXB9KRB9JhB9InB9HTB9GjB9FpAACsAABQAADOAAF-AAA8AADSAADsAAAyAACuB95dB9olB9nRB9mXB9dhB9UnAACaB9cZB9bTB9ajB9ZpAAB4AABKAADMAAF-AABCB9lTB9kZB9jjB9ipAAB4AADQAACeAACyAACkAAFuAADsB94ZB93XB92RB91hB90nB9zTB9yjB9xpAACsAABQAADOAAF-AAA8AADSAADsAAAyAACuB-DlB-CRB-BXB-AhB9_nAACaAAHYAAGqAAFuAADsAAHCB-mRB-lnB-WNB-JdAADeB-VTB-UXB-ThB-SZB-RjB-QpAACsAACwAAA4AACyAAAuAAFuAAAGB-kdB-jTB-iXB-hhB-gZB-fjB-epAACsAACwAAA4AACyAAAuAAFuAAAGAAH0AABMAAAMAAAiAADqB_FnB_ETB_DVB_CPB_BRB_AXB-5NB-ydAADeB-4lB-3fB-2hAACaAACiAAAkAACSB-_lB--fB-9hAACaAACiAAAkAACSAAFuAADsAAAiAADqAAF-AACUCCcNB__dB_YLB_LbAAB2B_RfB_OVAAAmB_QRAAFKAAEAB_XnB_WRB_VhAAG4AAAuAAAMAABMB_qbB_jRB_gnB_dPAADeB_fhAAG4AADmB_ifAAFKAABMB_pHB_oVB_nfAAAmAAAMAAEAAADsB_6HB_1nB_yRB_vhAAG4B_xPAADeAADmB_0VAAGQAAEAB_5fB_4VAAAmAAAqAABMB_-nB_9VAAGQAADqAACUCA1LCA0nCAJbCAGTCAFpAAE2AAEiCAIXAAByAADICAzlCAyhCAxfCAwjCAvpCAmRCAdXCAYPCATVAACaCAXTCAWZAACsAACQAAD6CAcTCAbZAACsAAC8AAFUCAlPCAkVCAjTCAiZAAB4AADEAADIAAD4AAC2CAuVCAtPCAsTCArZAAB4AAD-AAACAAAAAAEAAAEiAAFcAAEKAADaAAESAAEeCCJHCB4bCB3lCB2fCBlVCBUPCBThCBSnCBJRCBAXAACaCBIpCBHTCBGZCBFjAAB4AAFcAADEAADIAAC0CBRjCBQpCBPTCBOZAAB4AAD-AAACAAEiAAB6AAEeAADaCBkhCBjjCBiXCBhnCBgRCBfTCBeZCBdpAACsAAEiAAC8AAFUAAAAAAEeAAC2AAC-AADaCB1nCB0hCBzRCBypCBxXCBwjCBvTCBuZAACsAACQAAD6AAFcAAD4AAD2AAEAAADaAAEeAAEKAAESCCIVCCHPCCGlCCFfCCEXCCDRCCCnCCBhAACaAADaAAEeAAEQAAEoAAEKAAESAAFOAAE0CCbbCCaVCCZPCCYlCCXfCCWhCCVRCCUXCCTnAACaAAEeAAFuAADsAADaAAEKAAESAAAiAADqAACWCEodCDnLCDmTCCpbCCknCCjXAAByAABECCopCCnPAAFWAACgAABKCDlRCDkXCDTnCDSPCDHlCDGVCC7fCCyhAACaCC6HCC5ZCC4jCC3pAAB4AADQAACeAABkAACiCDFhCDEHCDDZCDCjCDBpAACsAACwAAA4AABkAAAkAAAuAAAOCDRHCDQZCDPpCDOhCDNjAACsAADOAADSAABQAABkAACSAACgCDjHCDiZCDhpCDgjCDfVCDePCDdfCDclAAB4AAA8AABMAACgAAAOAADMAABKAABCAACUAABEAACGAABaCEVbCEURCETXCESTCERZCEQVCEPPCEGnCD9hCD4fCDzlAACaCD3jCD2pAACsAABQAADOCD8jCD7pAACsAACwAAA4CEFfCEElCEDjCECpAAB4AADQAACeAADSAAAuCEOfCENlCEMjCELpAAB4AABKAADMAAA8AABMAACgAAAOAABkAABaAABEAACGCEnHCEmnCElXCEkPCEjhCEiRCEhVCEglCEffAACaAABYAABsAAAOAACGAAB0AACgAABEAAEgAAAKCE-LCE9nCE8XCEtbAAByCE7RCE6TCE5PCE4VCE3lCE2fCE1hAACaAADaAAEKAAESAAAOAACgAABaAACGAABEAAEeCFSbCFRHCFQRCFPXCFOnCFNhCFMPCFLVCFKlCFJfAACaAAEKAAESAAAOAACgAADaAAEeAABEAACGAAAKAAB2"⟩

def fixedEdgeWeights : List (List Nat) := [[33, 66, 68, 258, 260, 288, 514, 516, 544], [34, 66, 258, 514], [136], [129], [257, 258, 260, 288, 320], [264]]


end FiniteTopology.R865TenTargetReplay.SplitMixed010_035
