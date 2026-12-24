module

public import FiniteTopologyThirteenSingle327Gate22672To22800
public import FiniteTopologyThirteenSingle327Residual1442To1450Checked
public import FiniteTopologyThirteenSingle327Residual1450To1458Checked
public import FiniteTopologyThirteenSingle327Residual1458To1466Checked
public import FiniteTopologyThirteenSingle327Residual1466To1474Checked
public import FiniteTopologyThirteenSingle327Residual1474To1482Checked
public import FiniteTopologyThirteenSingle327Residual1482To1490Checked
public import FiniteTopologyThirteenSingle327Residual1490To1498Checked
public import FiniteTopologyThirteenSingle327Residual1498To1506Checked
public import FiniteTopologyThirteenSingle327Residual1506To1514Checked
public import FiniteTopologyThirteenSingle327Residual1514To1522Checked
public import FiniteTopologyThirteenSingle327Residual1522To1530Checked
public import FiniteTopologyThirteenSingle327Residual1530To1538Checked
public import FiniteTopologyThirteenSingle327Residual1538To1546Checked
public import FiniteTopologyThirteenSingle327Residual1546To1554Checked
public import FiniteTopologyThirteenSingle327Residual1554To1560Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_22672_22800 : ((third.drop 4672).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_22672_22800]
  have row1442 : indexedFinalGate [4064, 4088, 4088, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1442
  have row1443 : indexedFinalGate [480, 4088, 4088, 3648, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1443
  have row1444 : indexedFinalGate [2528, 4088, 4088, 3648, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1444
  have row1445 : indexedFinalGate [3552, 4088, 4088, 3648, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1445
  have row1446 : indexedFinalGate [4064, 4088, 4088, 3648, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1446
  have row1447 : indexedFinalGate [224, 4088, 4088, 3904, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1447
  have row1448 : indexedFinalGate [2272, 4088, 4088, 3904, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1448
  have row1449 : indexedFinalGate [3296, 4088, 4088, 3904, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1449
  have row1450 : indexedFinalGate [3808, 4088, 4088, 3904, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1450
  have row1451 : indexedFinalGate [4064, 4088, 4088, 3904, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1451
  have row1452 : indexedFinalGate [96, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1452
  have row1453 : indexedFinalGate [2144, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1453
  have row1454 : indexedFinalGate [3168, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1454
  have row1455 : indexedFinalGate [3680, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1455
  have row1456 : indexedFinalGate [3936, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1456
  have row1457 : indexedFinalGate [4064, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1457
  have row1458 : indexedFinalGate [992, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1458
  have row1459 : indexedFinalGate [3040, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1459
  have row1460 : indexedFinalGate [4064, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1460
  have row1461 : indexedFinalGate [480, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1461
  have row1462 : indexedFinalGate [2528, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1462
  have row1463 : indexedFinalGate [3552, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1463
  have row1464 : indexedFinalGate [4064, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1464
  have row1465 : indexedFinalGate [224, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1465
  have row1466 : indexedFinalGate [2272, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1466
  have row1467 : indexedFinalGate [3296, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1467
  have row1468 : indexedFinalGate [3808, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1468
  have row1469 : indexedFinalGate [4064, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1469
  have row1470 : indexedFinalGate [96, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1470
  have row1471 : indexedFinalGate [2144, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1471
  have row1472 : indexedFinalGate [3168, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1472
  have row1473 : indexedFinalGate [3680, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1473
  have row1474 : indexedFinalGate [3936, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1474
  have row1475 : indexedFinalGate [4064, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1475
  have row1476 : indexedFinalGate [2080, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1476
  have row1477 : indexedFinalGate [3104, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1477
  have row1478 : indexedFinalGate [3616, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1478
  have row1479 : indexedFinalGate [3872, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1479
  have row1480 : indexedFinalGate [4000, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1480
  have row1481 : indexedFinalGate [4064, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1481
  have row1482 : indexedFinalGate [4064, 4088, 4088, 992, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1482
  have row1483 : indexedFinalGate [2016, 4088, 4088, 3040, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1483
  have row1484 : indexedFinalGate [4064, 4088, 4088, 3040, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1484
  have row1485 : indexedFinalGate [992, 4088, 4088, 4064, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1485
  have row1486 : indexedFinalGate [3040, 4088, 4088, 4064, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1486
  have row1487 : indexedFinalGate [4064, 4088, 4088, 4064, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1487
  have row1488 : indexedFinalGate [4064, 4088, 4088, 480, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1488
  have row1489 : indexedFinalGate [2016, 4088, 4088, 2528, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1489
  have row1490 : indexedFinalGate [4064, 4088, 4088, 2528, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1490
  have row1491 : indexedFinalGate [992, 4088, 4088, 3552, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1491
  have row1492 : indexedFinalGate [3040, 4088, 4088, 3552, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1492
  have row1493 : indexedFinalGate [4064, 4088, 4088, 3552, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1493
  have row1494 : indexedFinalGate [480, 4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1494
  have row1495 : indexedFinalGate [2528, 4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1495
  have row1496 : indexedFinalGate [3552, 4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1496
  have row1497 : indexedFinalGate [4064, 4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1497
  have row1498 : indexedFinalGate [4064, 4088, 4088, 224, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1498
  have row1499 : indexedFinalGate [2016, 4088, 4088, 2272, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1499
  have row1500 : indexedFinalGate [4064, 4088, 4088, 2272, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1500
  have row1501 : indexedFinalGate [992, 4088, 4088, 3296, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1501
  have row1502 : indexedFinalGate [3040, 4088, 4088, 3296, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1502
  have row1503 : indexedFinalGate [4064, 4088, 4088, 3296, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1503
  have row1504 : indexedFinalGate [480, 4088, 4088, 3808, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1504
  have row1505 : indexedFinalGate [2528, 4088, 4088, 3808, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1505
  have row1506 : indexedFinalGate [3552, 4088, 4088, 3808, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1506
  have row1507 : indexedFinalGate [4064, 4088, 4088, 3808, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1507
  have row1508 : indexedFinalGate [224, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1508
  have row1509 : indexedFinalGate [2272, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1509
  have row1510 : indexedFinalGate [3296, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1510
  have row1511 : indexedFinalGate [3808, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1511
  have row1512 : indexedFinalGate [4064, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1512
  have row1513 : indexedFinalGate [4064, 4088, 4088, 96, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1513
  have row1514 : indexedFinalGate [2016, 4088, 4088, 2144, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1514
  have row1515 : indexedFinalGate [4064, 4088, 4088, 2144, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1515
  have row1516 : indexedFinalGate [992, 4088, 4088, 3168, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1516
  have row1517 : indexedFinalGate [3040, 4088, 4088, 3168, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1517
  have row1518 : indexedFinalGate [4064, 4088, 4088, 3168, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1518
  have row1519 : indexedFinalGate [480, 4088, 4088, 3680, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1519
  have row1520 : indexedFinalGate [2528, 4088, 4088, 3680, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1520
  have row1521 : indexedFinalGate [3552, 4088, 4088, 3680, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1521
  have row1522 : indexedFinalGate [4064, 4088, 4088, 3680, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1522
  have row1523 : indexedFinalGate [224, 4088, 4088, 3936, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1523
  have row1524 : indexedFinalGate [2272, 4088, 4088, 3936, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1524
  have row1525 : indexedFinalGate [3296, 4088, 4088, 3936, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1525
  have row1526 : indexedFinalGate [3808, 4088, 4088, 3936, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1526
  have row1527 : indexedFinalGate [4064, 4088, 4088, 3936, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1527
  have row1528 : indexedFinalGate [96, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1528
  have row1529 : indexedFinalGate [2144, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1529
  have row1530 : indexedFinalGate [3168, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1530
  have row1531 : indexedFinalGate [3680, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1531
  have row1532 : indexedFinalGate [3936, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1532
  have row1533 : indexedFinalGate [4064, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1533
  have row1534 : indexedFinalGate [2016, 4088, 4088, 2080, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1534
  have row1535 : indexedFinalGate [4064, 4088, 4088, 2080, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1535
  have row1536 : indexedFinalGate [992, 4088, 4088, 3104, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1536
  have row1537 : indexedFinalGate [3040, 4088, 4088, 3104, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1537
  have row1538 : indexedFinalGate [4064, 4088, 4088, 3104, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1538
  have row1539 : indexedFinalGate [480, 4088, 4088, 3616, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1539
  have row1540 : indexedFinalGate [2528, 4088, 4088, 3616, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1540
  have row1541 : indexedFinalGate [3552, 4088, 4088, 3616, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1541
  have row1542 : indexedFinalGate [4064, 4088, 4088, 3616, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1542
  have row1543 : indexedFinalGate [224, 4088, 4088, 3872, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1543
  have row1544 : indexedFinalGate [2272, 4088, 4088, 3872, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1544
  have row1545 : indexedFinalGate [3296, 4088, 4088, 3872, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1545
  have row1546 : indexedFinalGate [3808, 4088, 4088, 3872, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1546
  have row1547 : indexedFinalGate [4064, 4088, 4088, 3872, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1547
  have row1548 : indexedFinalGate [96, 4088, 4088, 4000, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1548
  have row1549 : indexedFinalGate [2144, 4088, 4088, 4000, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1549
  have row1550 : indexedFinalGate [3168, 4088, 4088, 4000, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1550
  have row1551 : indexedFinalGate [3680, 4088, 4088, 4000, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1551
  have row1552 : indexedFinalGate [3936, 4088, 4088, 4000, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1552
  have row1553 : indexedFinalGate [4064, 4088, 4088, 4000, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1553
  have row1554 : indexedFinalGate [2080, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1554
  have row1555 : indexedFinalGate [3104, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1555
  have row1556 : indexedFinalGate [3616, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1556
  have row1557 : indexedFinalGate [3872, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1557
  have row1558 : indexedFinalGate [4000, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1558
  have row1559 : indexedFinalGate [4064, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1559
  simp only [residualRowsWindow22672, List.all_cons, List.all_nil, Bool.true_and, row1442, row1443, row1444, row1445, row1446, row1447, row1448, row1449, row1450, row1451, row1452, row1453, row1454, row1455, row1456, row1457, row1458, row1459, row1460, row1461, row1462, row1463, row1464, row1465, row1466, row1467, row1468, row1469, row1470, row1471, row1472, row1473, row1474, row1475, row1476, row1477, row1478, row1479, row1480, row1481, row1482, row1483, row1484, row1485, row1486, row1487, row1488, row1489, row1490, row1491, row1492, row1493, row1494, row1495, row1496, row1497, row1498, row1499, row1500, row1501, row1502, row1503, row1504, row1505, row1506, row1507, row1508, row1509, row1510, row1511, row1512, row1513, row1514, row1515, row1516, row1517, row1518, row1519, row1520, row1521, row1522, row1523, row1524, row1525, row1526, row1527, row1528, row1529, row1530, row1531, row1532, row1533, row1534, row1535, row1536, row1537, row1538, row1539, row1540, row1541, row1542, row1543, row1544, row1545, row1546, row1547, row1548, row1549, row1550, row1551, row1552, row1553, row1554, row1555, row1556, row1557, row1558, row1559]

#print axioms checked_window_22672_22800

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
