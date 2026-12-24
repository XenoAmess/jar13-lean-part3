module

public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

def commonCacheAtOldPrefix019 : Array Bool := #[false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false]

theorem commonCacheAtOldPrefix019_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 3, 3, 3] = commonCacheAtOldPrefix019 := by decide +kernel

def commonCacheAtOldPrefix045 : Array Bool := #[false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,true,false,true,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,false,true,false,false,false]

theorem commonCacheAtOldPrefix045_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 3, 7, 15] = commonCacheAtOldPrefix045 := by decide +kernel

def commonCacheAtOldPrefix214 : Array Bool := #[false,true,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false]

theorem commonCacheAtOldPrefix214_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 0, 10, 10] = commonCacheAtOldPrefix214 := by decide +kernel

def commonCacheAtOldPrefix242 : Array Bool := #[false,true,true,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false]

theorem commonCacheAtOldPrefix242_eq : SortedLayerCatalogue.commonCache [0, 0, 0, 0, 12, 12] = commonCacheAtOldPrefix242 := by decide +kernel

#print axioms commonCacheAtOldPrefix019_eq
#print axioms commonCacheAtOldPrefix045_eq
#print axioms commonCacheAtOldPrefix214_eq
#print axioms commonCacheAtOldPrefix242_eq

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
