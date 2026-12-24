module

public import FiniteTopologyThirteenSingle327Gate22544To22672
public import FiniteTopologyThirteenSingle327Residual1332To1340Checked
public import FiniteTopologyThirteenSingle327Residual1340To1348Checked
public import FiniteTopologyThirteenSingle327Residual1348To1356Checked
public import FiniteTopologyThirteenSingle327Residual1356To1364Checked
public import FiniteTopologyThirteenSingle327Residual1364To1372Checked
public import FiniteTopologyThirteenSingle327Residual1372To1380Checked
public import FiniteTopologyThirteenSingle327Residual1380To1388Checked
public import FiniteTopologyThirteenSingle327Residual1388To1396Checked
public import FiniteTopologyThirteenSingle327Residual1396To1404Checked
public import FiniteTopologyThirteenSingle327Residual1404To1412Checked
public import FiniteTopologyThirteenSingle327Residual1412To1420Checked
public import FiniteTopologyThirteenSingle327Residual1420To1428Checked
public import FiniteTopologyThirteenSingle327Residual1428To1436Checked
public import FiniteTopologyThirteenSingle327Residual1436To1442Checked

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checked_window_22544_22672 : ((third.drop 4544).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [residual_window_22544_22672]
  have row1332 : indexedFinalGate [4064, 4088, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1332
  have row1333 : indexedFinalGate [2016, 4088, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1333
  have row1334 : indexedFinalGate [4064, 4088, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1334
  have row1335 : indexedFinalGate [992, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1335
  have row1336 : indexedFinalGate [3040, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1336
  have row1337 : indexedFinalGate [4064, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1337
  have row1338 : indexedFinalGate [2016, 4088, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1338
  have row1339 : indexedFinalGate [4064, 4088, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1339
  have row1340 : indexedFinalGate [992, 4088, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1340
  have row1341 : indexedFinalGate [3040, 4088, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1341
  have row1342 : indexedFinalGate [4064, 4088, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1342
  have row1343 : indexedFinalGate [480, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1343
  have row1344 : indexedFinalGate [2528, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1344
  have row1345 : indexedFinalGate [3552, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1345
  have row1346 : indexedFinalGate [4064, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1346
  have row1347 : indexedFinalGate [992, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1347
  have row1348 : indexedFinalGate [3040, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1348
  have row1349 : indexedFinalGate [4064, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1349
  have row1350 : indexedFinalGate [480, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1350
  have row1351 : indexedFinalGate [2528, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1351
  have row1352 : indexedFinalGate [3552, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1352
  have row1353 : indexedFinalGate [4064, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1353
  have row1354 : indexedFinalGate [224, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1354
  have row1355 : indexedFinalGate [2272, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1355
  have row1356 : indexedFinalGate [3296, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1356
  have row1357 : indexedFinalGate [3808, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1357
  have row1358 : indexedFinalGate [4064, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1358
  have row1359 : indexedFinalGate [4064, 4088, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1359
  have row1360 : indexedFinalGate [2016, 4088, 4088, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1360
  have row1361 : indexedFinalGate [4064, 4088, 4088, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1361
  have row1362 : indexedFinalGate [992, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1362
  have row1363 : indexedFinalGate [3040, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1363
  have row1364 : indexedFinalGate [4064, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1364
  have row1365 : indexedFinalGate [4064, 4088, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1365
  have row1366 : indexedFinalGate [2016, 4088, 4088, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1366
  have row1367 : indexedFinalGate [4064, 4088, 4088, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1367
  have row1368 : indexedFinalGate [992, 4088, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1368
  have row1369 : indexedFinalGate [3040, 4088, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1369
  have row1370 : indexedFinalGate [4064, 4088, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1370
  have row1371 : indexedFinalGate [480, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1371
  have row1372 : indexedFinalGate [2528, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1372
  have row1373 : indexedFinalGate [3552, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1373
  have row1374 : indexedFinalGate [4064, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1374
  have row1375 : indexedFinalGate [2016, 4088, 4088, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1375
  have row1376 : indexedFinalGate [4064, 4088, 4088, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1376
  have row1377 : indexedFinalGate [992, 4088, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1377
  have row1378 : indexedFinalGate [3040, 4088, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1378
  have row1379 : indexedFinalGate [4064, 4088, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1379
  have row1380 : indexedFinalGate [480, 4088, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1380
  have row1381 : indexedFinalGate [2528, 4088, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1381
  have row1382 : indexedFinalGate [3552, 4088, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1382
  have row1383 : indexedFinalGate [4064, 4088, 4088, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1383
  have row1384 : indexedFinalGate [224, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1384
  have row1385 : indexedFinalGate [2272, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1385
  have row1386 : indexedFinalGate [3296, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1386
  have row1387 : indexedFinalGate [3808, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1387
  have row1388 : indexedFinalGate [4064, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1388
  have row1389 : indexedFinalGate [992, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1389
  have row1390 : indexedFinalGate [3040, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1390
  have row1391 : indexedFinalGate [4064, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1391
  have row1392 : indexedFinalGate [480, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1392
  have row1393 : indexedFinalGate [2528, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1393
  have row1394 : indexedFinalGate [3552, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1394
  have row1395 : indexedFinalGate [4064, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1395
  have row1396 : indexedFinalGate [224, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1396
  have row1397 : indexedFinalGate [2272, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1397
  have row1398 : indexedFinalGate [3296, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1398
  have row1399 : indexedFinalGate [3808, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1399
  have row1400 : indexedFinalGate [4064, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1400
  have row1401 : indexedFinalGate [96, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1401
  have row1402 : indexedFinalGate [2144, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1402
  have row1403 : indexedFinalGate [3168, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1403
  have row1404 : indexedFinalGate [3680, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1404
  have row1405 : indexedFinalGate [3936, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1405
  have row1406 : indexedFinalGate [4064, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1406
  have row1407 : indexedFinalGate [4064, 4088, 4088, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1407
  have row1408 : indexedFinalGate [2016, 4088, 4088, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1408
  have row1409 : indexedFinalGate [4064, 4088, 4088, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1409
  have row1410 : indexedFinalGate [992, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1410
  have row1411 : indexedFinalGate [3040, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1411
  have row1412 : indexedFinalGate [4064, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1412
  have row1413 : indexedFinalGate [4064, 4088, 4088, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1413
  have row1414 : indexedFinalGate [2016, 4088, 4088, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1414
  have row1415 : indexedFinalGate [4064, 4088, 4088, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1415
  have row1416 : indexedFinalGate [992, 4088, 4088, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1416
  have row1417 : indexedFinalGate [3040, 4088, 4088, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1417
  have row1418 : indexedFinalGate [4064, 4088, 4088, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1418
  have row1419 : indexedFinalGate [480, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1419
  have row1420 : indexedFinalGate [2528, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1420
  have row1421 : indexedFinalGate [3552, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1421
  have row1422 : indexedFinalGate [4064, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1422
  have row1423 : indexedFinalGate [4064, 4088, 4088, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1423
  have row1424 : indexedFinalGate [2016, 4088, 4088, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1424
  have row1425 : indexedFinalGate [4064, 4088, 4088, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1425
  have row1426 : indexedFinalGate [992, 4088, 4088, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1426
  have row1427 : indexedFinalGate [3040, 4088, 4088, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1427
  have row1428 : indexedFinalGate [4064, 4088, 4088, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1428
  have row1429 : indexedFinalGate [480, 4088, 4088, 3776, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1429
  have row1430 : indexedFinalGate [2528, 4088, 4088, 3776, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1430
  have row1431 : indexedFinalGate [3552, 4088, 4088, 3776, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1431
  have row1432 : indexedFinalGate [4064, 4088, 4088, 3776, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1432
  have row1433 : indexedFinalGate [224, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1433
  have row1434 : indexedFinalGate [2272, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1434
  have row1435 : indexedFinalGate [3296, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1435
  have row1436 : indexedFinalGate [3808, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1436
  have row1437 : indexedFinalGate [4064, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1437
  have row1438 : indexedFinalGate [2016, 4088, 4088, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1438
  have row1439 : indexedFinalGate [4064, 4088, 4088, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1439
  have row1440 : indexedFinalGate [992, 4088, 4088, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1440
  have row1441 : indexedFinalGate [3040, 4088, 4088, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true := indexed_final_gate_part2_row_1441
  simp only [residualRowsWindow22544, List.all_cons, List.all_nil, Bool.true_and, row1332, row1333, row1334, row1335, row1336, row1337, row1338, row1339, row1340, row1341, row1342, row1343, row1344, row1345, row1346, row1347, row1348, row1349, row1350, row1351, row1352, row1353, row1354, row1355, row1356, row1357, row1358, row1359, row1360, row1361, row1362, row1363, row1364, row1365, row1366, row1367, row1368, row1369, row1370, row1371, row1372, row1373, row1374, row1375, row1376, row1377, row1378, row1379, row1380, row1381, row1382, row1383, row1384, row1385, row1386, row1387, row1388, row1389, row1390, row1391, row1392, row1393, row1394, row1395, row1396, row1397, row1398, row1399, row1400, row1401, row1402, row1403, row1404, row1405, row1406, row1407, row1408, row1409, row1410, row1411, row1412, row1413, row1414, row1415, row1416, row1417, row1418, row1419, row1420, row1421, row1422, row1423, row1424, row1425, row1426, row1427, row1428, row1429, row1430, row1431, row1432, row1433, row1434, row1435, row1436, row1437, row1438, row1439, row1440, row1441]

#print axioms checked_window_22544_22672

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
