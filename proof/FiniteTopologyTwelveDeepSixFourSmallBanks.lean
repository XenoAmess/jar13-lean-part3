module

public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part00
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part01
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part02
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part03
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part04
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part05
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part06
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part07
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part08
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part09
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part10
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part11
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel12Part12
public import FiniteTopologyTwelveDeepSixFourSmallBankRelabel11Part00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage

open Topology

open ObstructionStructure WeakDeletionLevelLayouts

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))
def noBeatSourceKeys : List Rows := small12Part00Keys ++ small12Part01Keys ++ small12Part02Keys ++ small12Part03Keys ++ small12Part04Keys ++ small12Part05Keys ++ small12Part06Keys ++ small12Part07Keys ++ small12Part08Keys ++ small12Part09Keys ++ small12Part10Keys ++ small12Part11Keys ++ small12Part12Keys

theorem noBeatSourceBank : FixedSmallCoverBank 5 noBeatSourceKeys := appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (appendSmallCoverBank (small12Part00Cover) small12Part01Cover) small12Part02Cover) small12Part03Cover) small12Part04Cover) small12Part05Cover) small12Part06Cover) small12Part07Cover) small12Part08Cover) small12Part09Cover) small12Part10Cover) small12Part11Cover) small12Part12Cover

theorem noBeatSourceKeys_count : noBeatSourceKeys.length = 338 := by
  decide +kernel

theorem sourceFails_false_noBeat {m k : Nat} {row : Rows}
    (order : StrictOrder 12 row) (length : row.length = 12)
    (sorted : minimaDegreeSorted 12 m row = true) (corePoint : CategoryOrder order)
    (connected : ∀ y, (comparabilitySetoid (CategoryOrder order)).r y corePoint)
    (clean : NoBeat (CategoryOrder order)) (peaks : (maxima (CategoryOrder order)).card = k)
    (depth : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2) :
    sourceFails 12 m k noBeatSourceKeys row = false :=
  sourceFails_false order (Or.inr rfl) length sorted corePoint connected clean peaks depth noBeatSourceBank

def oneBeatSourceKeys : List Rows := small11Part00Keys

theorem oneBeatSourceBank : FixedSmallCoverBank 5 oneBeatSourceKeys := small11Part00Cover

theorem oneBeatSourceKeys_count : oneBeatSourceKeys.length = 5 := by
  decide +kernel

theorem sourceFails_false_oneBeat {m k : Nat} {row : Rows}
    (order : StrictOrder 11 row) (length : row.length = 11)
    (sorted : minimaDegreeSorted 11 m row = true) (corePoint : CategoryOrder order)
    (connected : ∀ y, (comparabilitySetoid (CategoryOrder order)).r y corePoint)
    (clean : NoBeat (CategoryOrder order)) (peaks : (maxima (CategoryOrder order)).card = k)
    (depth : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2) :
    sourceFails 11 m k oneBeatSourceKeys row = false :=
  sourceFails_false order (Or.inl rfl) length sorted corePoint connected clean peaks depth oneBeatSourceBank

#print axioms noBeatSourceBank
#print axioms noBeatSourceKeys_count
#print axioms sourceFails_false_noBeat
#print axioms oneBeatSourceBank
#print axioms oneBeatSourceKeys_count
#print axioms sourceFails_false_oneBeat

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage
