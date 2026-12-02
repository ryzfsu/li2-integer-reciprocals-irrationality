/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
/-
Generated certificate data
from v13 `v-reference-data.tex` (sha256 e3983e04...cd9b).  elaborated.
-/

public import Li2Lean.V.EnergyCertI.Q2Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 420..429 of piece `vhi` (q = 2). -/
def q2F_vhi_042_b : List QF := [
  (293, 320), (469, 512), (1173, 1280), (2347, 2560),
  (587, 640), (2349, 2560), (235, 256), (2351, 2560),
  (147, 160), (2353, 2560), (1177, 1280)]

private theorem root088_m3_q2F_vhi_042_cell000 :
    qlt (293, 320) (469, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (293, 320) (469, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell001 :
    qlt (469, 512) (1173, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (469, 512) (1173, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell002 :
    qlt (1173, 1280) (2347, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1173, 1280) (2347, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell003 :
    qlt (2347, 2560) (587, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2347, 2560) (587, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell004 :
    qlt (587, 640) (2349, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (587, 640) (2349, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell005 :
    qlt (2349, 2560) (235, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2349, 2560) (235, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell006 :
    qlt (235, 256) (2351, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (235, 256) (2351, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell007 :
    qlt (2351, 2560) (147, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2351, 2560) (147, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell008 :
    qlt (147, 160) (2353, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (147, 160) (2353, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_042_cell009 :
    qlt (2353, 2560) (1177, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2353, 2560) (1177, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_042 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_042_b = true := by
  simp only [q2F_vhi_042_b, cellsOK, root088_m3_q2F_vhi_042_cell000.1, root088_m3_q2F_vhi_042_cell000.2, root088_m3_q2F_vhi_042_cell001.1, root088_m3_q2F_vhi_042_cell001.2, root088_m3_q2F_vhi_042_cell002.1, root088_m3_q2F_vhi_042_cell002.2, root088_m3_q2F_vhi_042_cell003.1, root088_m3_q2F_vhi_042_cell003.2, root088_m3_q2F_vhi_042_cell004.1, root088_m3_q2F_vhi_042_cell004.2, root088_m3_q2F_vhi_042_cell005.1, root088_m3_q2F_vhi_042_cell005.2, root088_m3_q2F_vhi_042_cell006.1, root088_m3_q2F_vhi_042_cell006.2, root088_m3_q2F_vhi_042_cell007.1, root088_m3_q2F_vhi_042_cell007.2, root088_m3_q2F_vhi_042_cell008.1, root088_m3_q2F_vhi_042_cell008.2, root088_m3_q2F_vhi_042_cell009.1, root088_m3_q2F_vhi_042_cell009.2, Bool.true_and]

/-- Breakpoints of cells 430..439 of piece `vhi` (q = 2). -/
def q2F_vhi_043_b : List QF := [
  (1177, 1280), (471, 512), (589, 640), (2357, 2560),
  (1179, 1280), (2359, 2560), (59, 64), (2361, 2560),
  (1181, 1280), (2363, 2560), (591, 640)]

private theorem root088_m3_q2F_vhi_043_cell000 :
    qlt (1177, 1280) (471, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1177, 1280) (471, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell001 :
    qlt (471, 512) (589, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (471, 512) (589, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell002 :
    qlt (589, 640) (2357, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (589, 640) (2357, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell003 :
    qlt (2357, 2560) (1179, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2357, 2560) (1179, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell004 :
    qlt (1179, 1280) (2359, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1179, 1280) (2359, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell005 :
    qlt (2359, 2560) (59, 64) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2359, 2560) (59, 64)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell006 :
    qlt (59, 64) (2361, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (59, 64) (2361, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell007 :
    qlt (2361, 2560) (1181, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2361, 2560) (1181, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell008 :
    qlt (1181, 1280) (2363, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1181, 1280) (2363, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_043_cell009 :
    qlt (2363, 2560) (591, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2363, 2560) (591, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_043 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_043_b = true := by
  simp only [q2F_vhi_043_b, cellsOK, root088_m3_q2F_vhi_043_cell000.1, root088_m3_q2F_vhi_043_cell000.2, root088_m3_q2F_vhi_043_cell001.1, root088_m3_q2F_vhi_043_cell001.2, root088_m3_q2F_vhi_043_cell002.1, root088_m3_q2F_vhi_043_cell002.2, root088_m3_q2F_vhi_043_cell003.1, root088_m3_q2F_vhi_043_cell003.2, root088_m3_q2F_vhi_043_cell004.1, root088_m3_q2F_vhi_043_cell004.2, root088_m3_q2F_vhi_043_cell005.1, root088_m3_q2F_vhi_043_cell005.2, root088_m3_q2F_vhi_043_cell006.1, root088_m3_q2F_vhi_043_cell006.2, root088_m3_q2F_vhi_043_cell007.1, root088_m3_q2F_vhi_043_cell007.2, root088_m3_q2F_vhi_043_cell008.1, root088_m3_q2F_vhi_043_cell008.2, root088_m3_q2F_vhi_043_cell009.1, root088_m3_q2F_vhi_043_cell009.2, Bool.true_and]

/-- Breakpoints of cells 440..449 of piece `vhi` (q = 2). -/
def q2F_vhi_044_b : List QF := [
  (591, 640), (473, 512), (1183, 1280), (2367, 2560),
  (37, 40), (2369, 2560), (237, 256), (2371, 2560),
  (593, 640), (2373, 2560), (1187, 1280)]

private theorem root088_m3_q2F_vhi_044_cell000 :
    qlt (591, 640) (473, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (591, 640) (473, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell001 :
    qlt (473, 512) (1183, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (473, 512) (1183, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell002 :
    qlt (1183, 1280) (2367, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1183, 1280) (2367, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell003 :
    qlt (2367, 2560) (37, 40) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2367, 2560) (37, 40)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell004 :
    qlt (37, 40) (2369, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (37, 40) (2369, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell005 :
    qlt (2369, 2560) (237, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2369, 2560) (237, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell006 :
    qlt (237, 256) (2371, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (237, 256) (2371, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell007 :
    qlt (2371, 2560) (593, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2371, 2560) (593, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell008 :
    qlt (593, 640) (2373, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (593, 640) (2373, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_044_cell009 :
    qlt (2373, 2560) (1187, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2373, 2560) (1187, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_044 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_044_b = true := by
  simp only [q2F_vhi_044_b, cellsOK, root088_m3_q2F_vhi_044_cell000.1, root088_m3_q2F_vhi_044_cell000.2, root088_m3_q2F_vhi_044_cell001.1, root088_m3_q2F_vhi_044_cell001.2, root088_m3_q2F_vhi_044_cell002.1, root088_m3_q2F_vhi_044_cell002.2, root088_m3_q2F_vhi_044_cell003.1, root088_m3_q2F_vhi_044_cell003.2, root088_m3_q2F_vhi_044_cell004.1, root088_m3_q2F_vhi_044_cell004.2, root088_m3_q2F_vhi_044_cell005.1, root088_m3_q2F_vhi_044_cell005.2, root088_m3_q2F_vhi_044_cell006.1, root088_m3_q2F_vhi_044_cell006.2, root088_m3_q2F_vhi_044_cell007.1, root088_m3_q2F_vhi_044_cell007.2, root088_m3_q2F_vhi_044_cell008.1, root088_m3_q2F_vhi_044_cell008.2, root088_m3_q2F_vhi_044_cell009.1, root088_m3_q2F_vhi_044_cell009.2, Bool.true_and]

/-- Breakpoints of cells 450..459 of piece `vhi` (q = 2). -/
def q2F_vhi_045_b : List QF := [
  (1187, 1280), (475, 512), (297, 320), (2377, 2560),
  (1189, 1280), (2379, 2560), (119, 128), (2381, 2560),
  (1191, 1280), (2383, 2560), (149, 160)]

private theorem root088_m3_q2F_vhi_045_cell000 :
    qlt (1187, 1280) (475, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1187, 1280) (475, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell001 :
    qlt (475, 512) (297, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (475, 512) (297, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell002 :
    qlt (297, 320) (2377, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (297, 320) (2377, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell003 :
    qlt (2377, 2560) (1189, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2377, 2560) (1189, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell004 :
    qlt (1189, 1280) (2379, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1189, 1280) (2379, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell005 :
    qlt (2379, 2560) (119, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2379, 2560) (119, 128)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell006 :
    qlt (119, 128) (2381, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (119, 128) (2381, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell007 :
    qlt (2381, 2560) (1191, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2381, 2560) (1191, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell008 :
    qlt (1191, 1280) (2383, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1191, 1280) (2383, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_045_cell009 :
    qlt (2383, 2560) (149, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2383, 2560) (149, 160)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_045 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_045_b = true := by
  simp only [q2F_vhi_045_b, cellsOK, root088_m3_q2F_vhi_045_cell000.1, root088_m3_q2F_vhi_045_cell000.2, root088_m3_q2F_vhi_045_cell001.1, root088_m3_q2F_vhi_045_cell001.2, root088_m3_q2F_vhi_045_cell002.1, root088_m3_q2F_vhi_045_cell002.2, root088_m3_q2F_vhi_045_cell003.1, root088_m3_q2F_vhi_045_cell003.2, root088_m3_q2F_vhi_045_cell004.1, root088_m3_q2F_vhi_045_cell004.2, root088_m3_q2F_vhi_045_cell005.1, root088_m3_q2F_vhi_045_cell005.2, root088_m3_q2F_vhi_045_cell006.1, root088_m3_q2F_vhi_045_cell006.2, root088_m3_q2F_vhi_045_cell007.1, root088_m3_q2F_vhi_045_cell007.2, root088_m3_q2F_vhi_045_cell008.1, root088_m3_q2F_vhi_045_cell008.2, root088_m3_q2F_vhi_045_cell009.1, root088_m3_q2F_vhi_045_cell009.2, Bool.true_and]

/-- Breakpoints of cells 460..469 of piece `vhi` (q = 2). -/
def q2F_vhi_046_b : List QF := [
  (149, 160), (477, 512), (1193, 1280), (2387, 2560),
  (597, 640), (2389, 2560), (239, 256), (2391, 2560),
  (299, 320), (2393, 2560), (1197, 1280)]

private theorem root088_m3_q2F_vhi_046_cell000 :
    qlt (149, 160) (477, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (149, 160) (477, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell001 :
    qlt (477, 512) (1193, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (477, 512) (1193, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell002 :
    qlt (1193, 1280) (2387, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1193, 1280) (2387, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell003 :
    qlt (2387, 2560) (597, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2387, 2560) (597, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell004 :
    qlt (597, 640) (2389, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (597, 640) (2389, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell005 :
    qlt (2389, 2560) (239, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2389, 2560) (239, 256)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell006 :
    qlt (239, 256) (2391, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (239, 256) (2391, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell007 :
    qlt (2391, 2560) (299, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2391, 2560) (299, 320)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell008 :
    qlt (299, 320) (2393, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (299, 320) (2393, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_046_cell009 :
    qlt (2393, 2560) (1197, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2393, 2560) (1197, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_046 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_046_b = true := by
  simp only [q2F_vhi_046_b, cellsOK, root088_m3_q2F_vhi_046_cell000.1, root088_m3_q2F_vhi_046_cell000.2, root088_m3_q2F_vhi_046_cell001.1, root088_m3_q2F_vhi_046_cell001.2, root088_m3_q2F_vhi_046_cell002.1, root088_m3_q2F_vhi_046_cell002.2, root088_m3_q2F_vhi_046_cell003.1, root088_m3_q2F_vhi_046_cell003.2, root088_m3_q2F_vhi_046_cell004.1, root088_m3_q2F_vhi_046_cell004.2, root088_m3_q2F_vhi_046_cell005.1, root088_m3_q2F_vhi_046_cell005.2, root088_m3_q2F_vhi_046_cell006.1, root088_m3_q2F_vhi_046_cell006.2, root088_m3_q2F_vhi_046_cell007.1, root088_m3_q2F_vhi_046_cell007.2, root088_m3_q2F_vhi_046_cell008.1, root088_m3_q2F_vhi_046_cell008.2, root088_m3_q2F_vhi_046_cell009.1, root088_m3_q2F_vhi_046_cell009.2, Bool.true_and]

/-- Breakpoints of cells 470..479 of piece `vhi` (q = 2). -/
def q2F_vhi_047_b : List QF := [
  (1197, 1280), (479, 512), (599, 640), (2397, 2560),
  (1199, 1280), (2399, 2560), (15, 16), (2401, 2560),
  (1201, 1280), (2403, 2560), (601, 640)]

private theorem root088_m3_q2F_vhi_047_cell000 :
    qlt (1197, 1280) (479, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1197, 1280) (479, 512)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell001 :
    qlt (479, 512) (599, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (479, 512) (599, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell002 :
    qlt (599, 640) (2397, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (599, 640) (2397, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell003 :
    qlt (2397, 2560) (1199, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2397, 2560) (1199, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell004 :
    qlt (1199, 1280) (2399, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1199, 1280) (2399, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell005 :
    qlt (2399, 2560) (15, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2399, 2560) (15, 16)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell006 :
    qlt (15, 16) (2401, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (15, 16) (2401, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell007 :
    qlt (2401, 2560) (1201, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2401, 2560) (1201, 1280)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell008 :
    qlt (1201, 1280) (2403, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (1201, 1280) (2403, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vhi_047_cell009 :
    qlt (2403, 2560) (601, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vhi) (2403, 2560) (601, 640)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vhi_047 :
    cellsOK (fieldUB q2D 2 vLogRF .vhi) (kvQ 2) q2F_vhi_047_b = true := by
  simp only [q2F_vhi_047_b, cellsOK, root088_m3_q2F_vhi_047_cell000.1, root088_m3_q2F_vhi_047_cell000.2, root088_m3_q2F_vhi_047_cell001.1, root088_m3_q2F_vhi_047_cell001.2, root088_m3_q2F_vhi_047_cell002.1, root088_m3_q2F_vhi_047_cell002.2, root088_m3_q2F_vhi_047_cell003.1, root088_m3_q2F_vhi_047_cell003.2, root088_m3_q2F_vhi_047_cell004.1, root088_m3_q2F_vhi_047_cell004.2, root088_m3_q2F_vhi_047_cell005.1, root088_m3_q2F_vhi_047_cell005.2, root088_m3_q2F_vhi_047_cell006.1, root088_m3_q2F_vhi_047_cell006.2, root088_m3_q2F_vhi_047_cell007.1, root088_m3_q2F_vhi_047_cell007.2, root088_m3_q2F_vhi_047_cell008.1, root088_m3_q2F_vhi_047_cell008.2, root088_m3_q2F_vhi_047_cell009.1, root088_m3_q2F_vhi_047_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
