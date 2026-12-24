module

public import ThirteenOneBeatCachedScanner
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.AnchoredChecks.C20

open FiniteTopology

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def core : Rows := [4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0]

def m00 : List Rows := [[8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 48], [8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 80], [8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 144], [8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 272], [8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 528], [8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 1040], [8184, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 2064]]
theorem c00 : (scannedMarkedRows core 0).all m00.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c00

def m01 : List Rows := [[4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 48], [4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 80], [4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 144], [4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 272], [4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 528], [4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 1040], [4088, 8184, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 2064]]
theorem c01 : (scannedMarkedRows core 1).all m01.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c01

def m02 : List Rows := []
theorem c02 : (scannedMarkedRows core 2).all m02.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c02

def m03 : List Rows := []
theorem c03 : (scannedMarkedRows core 3).all m03.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c03

def m04 : List Rows := []
theorem c04 : (scannedMarkedRows core 4).all m04.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c04

def m05 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 32], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 32]]
theorem c05 : (scannedMarkedRows core 5).all m05.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c05

def m06 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 64], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 64]]
theorem c06 : (scannedMarkedRows core 6).all m06.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c06

def m07 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 128], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 128]]
theorem c07 : (scannedMarkedRows core 7).all m07.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c07

def m08 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 256], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 256]]
theorem c08 : (scannedMarkedRows core 8).all m08.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c08

def m09 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 512], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 512]]
theorem c09 : (scannedMarkedRows core 9).all m09.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c09

def m10 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 1024], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 1024]]
theorem c10 : (scannedMarkedRows core 10).all m10.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c10

def m11 : List Rows := [[4088, 8184, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 2048], [8184, 4088, 8160, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 2048]]
theorem c11 : (scannedMarkedRows core 11).all m11.contains  = true := by rw [← cachedScan_eq]; decide +kernel
#print axioms c11

def observed (mark : Fin 12) : List Rows :=
  (![m00, m01, m02, m03, m04, m05, m06, m07, m08, m09, m10, m11]) mark

theorem admits (mark : Fin 12) {raw : Rows} (member : raw ∈ scannedMarkedRows core mark) :
    raw ∈ observed mark := by
  apply List.contains_iff_mem.mp
  apply List.all_eq_true.mp _ raw member
  fin_cases mark
  · exact c00
  · exact c01
  · exact c02
  · exact c03
  · exact c04
  · exact c05
  · exact c06
  · exact c07
  · exact c08
  · exact c09
  · exact c10
  · exact c11

#print axioms admits

end ThirteenNoBeatLayout.OneBeatCore.AnchoredChecks.C20
