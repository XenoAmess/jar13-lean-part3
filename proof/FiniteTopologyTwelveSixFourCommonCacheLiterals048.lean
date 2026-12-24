module

public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option pp.deepTerms true
set_option pp.maxSteps 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

def commonCacheAtOldPrefix100 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, true, true, false, false]

theorem commonCacheAtOldPrefix100_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 6, 5] = commonCacheAtOldPrefix100 := by decide +kernel

def commonCacheAtOldPrefix101 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false]

theorem commonCacheAtOldPrefix101_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 6, 6] = commonCacheAtOldPrefix101 := by decide +kernel

def commonCacheAtOldPrefix102 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false]

theorem commonCacheAtOldPrefix102_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 6, 7] = commonCacheAtOldPrefix102 := by decide +kernel

def commonCacheAtOldPrefix103 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false]

theorem commonCacheAtOldPrefix103_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 6, 15] = commonCacheAtOldPrefix103 := by decide +kernel

def commonCacheAtOldPrefix104 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false]

theorem commonCacheAtOldPrefix104_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 6, 23] = commonCacheAtOldPrefix104 := by decide +kernel

def commonCacheAtOldPrefix105 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false]

theorem commonCacheAtOldPrefix105_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 6, 30] = commonCacheAtOldPrefix105 := by decide +kernel

def commonCacheAtOldPrefix107 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, false, false, true, false, false]

theorem commonCacheAtOldPrefix107_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 7, 3] = commonCacheAtOldPrefix107 := by decide +kernel

def commonCacheAtOldPrefix108 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, false, true, false, true, true, false, true, false, false, false, false, true, true, false, false, false]

theorem commonCacheAtOldPrefix108_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 7, 5] = commonCacheAtOldPrefix108 := by decide +kernel

def commonCacheAtOldPrefix109 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false]

theorem commonCacheAtOldPrefix109_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 7, 6] = commonCacheAtOldPrefix109 := by decide +kernel

def commonCacheAtOldPrefix110 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false]

theorem commonCacheAtOldPrefix110_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 7, 7] = commonCacheAtOldPrefix110 := by decide +kernel

def commonCacheAtOldPrefix115 : Array Bool := #[false, true, true, false, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false]

theorem commonCacheAtOldPrefix115_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 6, 15, 6] = commonCacheAtOldPrefix115 := by decide +kernel

def commonCacheAtOldPrefix118 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false]

theorem commonCacheAtOldPrefix118_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 3, 3] = commonCacheAtOldPrefix118 := by decide +kernel

def commonCacheAtOldPrefix119 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false]

theorem commonCacheAtOldPrefix119_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 3, 5] = commonCacheAtOldPrefix119 := by decide +kernel

def commonCacheAtOldPrefix120 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, true, false, false, true, false, false]

theorem commonCacheAtOldPrefix120_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 3, 6] = commonCacheAtOldPrefix120 := by decide +kernel

def commonCacheAtOldPrefix121 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false]

theorem commonCacheAtOldPrefix121_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 3, 7] = commonCacheAtOldPrefix121 := by decide +kernel

def commonCacheAtOldPrefix124 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, true, false]

theorem commonCacheAtOldPrefix124_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 5, 3] = commonCacheAtOldPrefix124 := by decide +kernel

def commonCacheAtOldPrefix125 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, true, false, true, false]

theorem commonCacheAtOldPrefix125_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 5, 5] = commonCacheAtOldPrefix125 := by decide +kernel

def commonCacheAtOldPrefix126 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, false]

theorem commonCacheAtOldPrefix126_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 5, 6] = commonCacheAtOldPrefix126 := by decide +kernel

def commonCacheAtOldPrefix127 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, false, false, false, false, true, false, true, true, false, true, false, false, true, false, false, true, false, false, false]

theorem commonCacheAtOldPrefix127_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 5, 7] = commonCacheAtOldPrefix127 := by decide +kernel

def commonCacheAtOldPrefix130 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, true, false, false, true, false, false]

theorem commonCacheAtOldPrefix130_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 6, 3] = commonCacheAtOldPrefix130 := by decide +kernel

def commonCacheAtOldPrefix131 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, false]

theorem commonCacheAtOldPrefix131_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 6, 5] = commonCacheAtOldPrefix131 := by decide +kernel

def commonCacheAtOldPrefix132 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, false, false]

theorem commonCacheAtOldPrefix132_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 6, 6] = commonCacheAtOldPrefix132 := by decide +kernel

def commonCacheAtOldPrefix133 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, true, false, true, false, false, false]

theorem commonCacheAtOldPrefix133_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 6, 7] = commonCacheAtOldPrefix133 := by decide +kernel

def commonCacheAtOldPrefix136 : Array Bool := #[false, true, true, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, false, false, false, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false]

theorem commonCacheAtOldPrefix136_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 7, 7, 3] = commonCacheAtOldPrefix136 := by decide +kernel

#print axioms commonCacheAtOldPrefix100_eq
#print axioms commonCacheAtOldPrefix101_eq
#print axioms commonCacheAtOldPrefix102_eq
#print axioms commonCacheAtOldPrefix103_eq
#print axioms commonCacheAtOldPrefix104_eq
#print axioms commonCacheAtOldPrefix105_eq
#print axioms commonCacheAtOldPrefix107_eq
#print axioms commonCacheAtOldPrefix108_eq
#print axioms commonCacheAtOldPrefix109_eq
#print axioms commonCacheAtOldPrefix110_eq
#print axioms commonCacheAtOldPrefix115_eq
#print axioms commonCacheAtOldPrefix118_eq
#print axioms commonCacheAtOldPrefix119_eq
#print axioms commonCacheAtOldPrefix120_eq
#print axioms commonCacheAtOldPrefix121_eq
#print axioms commonCacheAtOldPrefix124_eq
#print axioms commonCacheAtOldPrefix125_eq
#print axioms commonCacheAtOldPrefix126_eq
#print axioms commonCacheAtOldPrefix127_eq
#print axioms commonCacheAtOldPrefix130_eq
#print axioms commonCacheAtOldPrefix131_eq
#print axioms commonCacheAtOldPrefix132_eq
#print axioms commonCacheAtOldPrefix133_eq
#print axioms commonCacheAtOldPrefix136_eq

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
