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

public import Li2Lean.V.EnergyCertI.Q4Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 560..569 of piece `vlo` (q = 4). -/
def q4F_vlo_056_b : List QF := [
  (11933, 25600), (29907, 64000), (59963, 128000), (3757, 8000),
  (60261, 128000), (6041, 12800), (60559, 128000), (15177, 32000),
  (60857, 128000), (30503, 64000), (12231, 25600)]

private theorem root088_m3_q4F_vlo_056_cell000 :
    qlt (11933, 25600) (29907, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (11933, 25600) (29907, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell001 :
    qlt (29907, 64000) (59963, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (29907, 64000) (59963, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell002 :
    qlt (59963, 128000) (3757, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (59963, 128000) (3757, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell003 :
    qlt (3757, 8000) (60261, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3757, 8000) (60261, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell004 :
    qlt (60261, 128000) (6041, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (60261, 128000) (6041, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell005 :
    qlt (6041, 12800) (60559, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6041, 12800) (60559, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell006 :
    qlt (60559, 128000) (15177, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (60559, 128000) (15177, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell007 :
    qlt (15177, 32000) (60857, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15177, 32000) (60857, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell008 :
    qlt (60857, 128000) (30503, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (60857, 128000) (30503, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_056_cell009 :
    qlt (30503, 64000) (12231, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30503, 64000) (12231, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_056 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_056_b = true := by
  simp only [q4F_vlo_056_b, cellsOK, root088_m3_q4F_vlo_056_cell000.1, root088_m3_q4F_vlo_056_cell000.2, root088_m3_q4F_vlo_056_cell001.1, root088_m3_q4F_vlo_056_cell001.2, root088_m3_q4F_vlo_056_cell002.1, root088_m3_q4F_vlo_056_cell002.2, root088_m3_q4F_vlo_056_cell003.1, root088_m3_q4F_vlo_056_cell003.2, root088_m3_q4F_vlo_056_cell004.1, root088_m3_q4F_vlo_056_cell004.2, root088_m3_q4F_vlo_056_cell005.1, root088_m3_q4F_vlo_056_cell005.2, root088_m3_q4F_vlo_056_cell006.1, root088_m3_q4F_vlo_056_cell006.2, root088_m3_q4F_vlo_056_cell007.1, root088_m3_q4F_vlo_056_cell007.2, root088_m3_q4F_vlo_056_cell008.1, root088_m3_q4F_vlo_056_cell008.2, root088_m3_q4F_vlo_056_cell009.1, root088_m3_q4F_vlo_056_cell009.2, Bool.true_and]

/-- Breakpoints of cells 570..579 of piece `vlo` (q = 4). -/
def q4F_vlo_057_b : List QF := [
  (12231, 25600), (7663, 16000), (61453, 128000), (30801, 64000),
  (61751, 128000), (619, 1280), (62049, 128000), (31099, 64000),
  (62347, 128000), (1953, 4000), (12529, 25600)]

private theorem root088_m3_q4F_vlo_057_cell000 :
    qlt (12231, 25600) (7663, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12231, 25600) (7663, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell001 :
    qlt (7663, 16000) (61453, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7663, 16000) (61453, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell002 :
    qlt (61453, 128000) (30801, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (61453, 128000) (30801, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell003 :
    qlt (30801, 64000) (61751, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (30801, 64000) (61751, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell004 :
    qlt (61751, 128000) (619, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (61751, 128000) (619, 1280)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell005 :
    qlt (619, 1280) (62049, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (619, 1280) (62049, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell006 :
    qlt (62049, 128000) (31099, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (62049, 128000) (31099, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell007 :
    qlt (31099, 64000) (62347, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31099, 64000) (62347, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell008 :
    qlt (62347, 128000) (1953, 4000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (62347, 128000) (1953, 4000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_057_cell009 :
    qlt (1953, 4000) (12529, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1953, 4000) (12529, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_057 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_057_b = true := by
  simp only [q4F_vlo_057_b, cellsOK, root088_m3_q4F_vlo_057_cell000.1, root088_m3_q4F_vlo_057_cell000.2, root088_m3_q4F_vlo_057_cell001.1, root088_m3_q4F_vlo_057_cell001.2, root088_m3_q4F_vlo_057_cell002.1, root088_m3_q4F_vlo_057_cell002.2, root088_m3_q4F_vlo_057_cell003.1, root088_m3_q4F_vlo_057_cell003.2, root088_m3_q4F_vlo_057_cell004.1, root088_m3_q4F_vlo_057_cell004.2, root088_m3_q4F_vlo_057_cell005.1, root088_m3_q4F_vlo_057_cell005.2, root088_m3_q4F_vlo_057_cell006.1, root088_m3_q4F_vlo_057_cell006.2, root088_m3_q4F_vlo_057_cell007.1, root088_m3_q4F_vlo_057_cell007.2, root088_m3_q4F_vlo_057_cell008.1, root088_m3_q4F_vlo_057_cell008.2, root088_m3_q4F_vlo_057_cell009.1, root088_m3_q4F_vlo_057_cell009.2, Bool.true_and]

/-- Breakpoints of cells 580..589 of piece `vlo` (q = 4). -/
def q4F_vlo_058_b : List QF := [
  (12529, 25600), (31397, 64000), (62943, 128000), (15773, 32000),
  (63241, 128000), (6339, 12800), (63539, 128000), (7961, 16000),
  (63837, 128000), (31993, 64000), (12827, 25600)]

private theorem root088_m3_q4F_vlo_058_cell000 :
    qlt (12529, 25600) (31397, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12529, 25600) (31397, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell001 :
    qlt (31397, 64000) (62943, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31397, 64000) (62943, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell002 :
    qlt (62943, 128000) (15773, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (62943, 128000) (15773, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell003 :
    qlt (15773, 32000) (63241, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (15773, 32000) (63241, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell004 :
    qlt (63241, 128000) (6339, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (63241, 128000) (6339, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell005 :
    qlt (6339, 12800) (63539, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6339, 12800) (63539, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell006 :
    qlt (63539, 128000) (7961, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (63539, 128000) (7961, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell007 :
    qlt (7961, 16000) (63837, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (7961, 16000) (63837, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell008 :
    qlt (63837, 128000) (31993, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (63837, 128000) (31993, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_058_cell009 :
    qlt (31993, 64000) (12827, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (31993, 64000) (12827, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_058 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_058_b = true := by
  simp only [q4F_vlo_058_b, cellsOK, root088_m3_q4F_vlo_058_cell000.1, root088_m3_q4F_vlo_058_cell000.2, root088_m3_q4F_vlo_058_cell001.1, root088_m3_q4F_vlo_058_cell001.2, root088_m3_q4F_vlo_058_cell002.1, root088_m3_q4F_vlo_058_cell002.2, root088_m3_q4F_vlo_058_cell003.1, root088_m3_q4F_vlo_058_cell003.2, root088_m3_q4F_vlo_058_cell004.1, root088_m3_q4F_vlo_058_cell004.2, root088_m3_q4F_vlo_058_cell005.1, root088_m3_q4F_vlo_058_cell005.2, root088_m3_q4F_vlo_058_cell006.1, root088_m3_q4F_vlo_058_cell006.2, root088_m3_q4F_vlo_058_cell007.1, root088_m3_q4F_vlo_058_cell007.2, root088_m3_q4F_vlo_058_cell008.1, root088_m3_q4F_vlo_058_cell008.2, root088_m3_q4F_vlo_058_cell009.1, root088_m3_q4F_vlo_058_cell009.2, Bool.true_and]

/-- Breakpoints of cells 590..599 of piece `vlo` (q = 4). -/
def q4F_vlo_059_b : List QF := [
  (12827, 25600), (16071, 32000), (64433, 128000), (32291, 64000),
  (64731, 128000), (811, 1600), (65029, 128000), (32589, 64000),
  (65327, 128000), (16369, 32000), (525, 1024)]

private theorem root088_m3_q4F_vlo_059_cell000 :
    qlt (12827, 25600) (16071, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (12827, 25600) (16071, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell001 :
    qlt (16071, 32000) (64433, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16071, 32000) (64433, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell002 :
    qlt (64433, 128000) (32291, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (64433, 128000) (32291, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell003 :
    qlt (32291, 64000) (64731, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32291, 64000) (64731, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell004 :
    qlt (64731, 128000) (811, 1600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (64731, 128000) (811, 1600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell005 :
    qlt (811, 1600) (65029, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (811, 1600) (65029, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell006 :
    qlt (65029, 128000) (32589, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (65029, 128000) (32589, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell007 :
    qlt (32589, 64000) (65327, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32589, 64000) (65327, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell008 :
    qlt (65327, 128000) (16369, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (65327, 128000) (16369, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_059_cell009 :
    qlt (16369, 32000) (525, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16369, 32000) (525, 1024)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_059 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_059_b = true := by
  simp only [q4F_vlo_059_b, cellsOK, root088_m3_q4F_vlo_059_cell000.1, root088_m3_q4F_vlo_059_cell000.2, root088_m3_q4F_vlo_059_cell001.1, root088_m3_q4F_vlo_059_cell001.2, root088_m3_q4F_vlo_059_cell002.1, root088_m3_q4F_vlo_059_cell002.2, root088_m3_q4F_vlo_059_cell003.1, root088_m3_q4F_vlo_059_cell003.2, root088_m3_q4F_vlo_059_cell004.1, root088_m3_q4F_vlo_059_cell004.2, root088_m3_q4F_vlo_059_cell005.1, root088_m3_q4F_vlo_059_cell005.2, root088_m3_q4F_vlo_059_cell006.1, root088_m3_q4F_vlo_059_cell006.2, root088_m3_q4F_vlo_059_cell007.1, root088_m3_q4F_vlo_059_cell007.2, root088_m3_q4F_vlo_059_cell008.1, root088_m3_q4F_vlo_059_cell008.2, root088_m3_q4F_vlo_059_cell009.1, root088_m3_q4F_vlo_059_cell009.2, Bool.true_and]

/-- Breakpoints of cells 600..609 of piece `vlo` (q = 4). -/
def q4F_vlo_060_b : List QF := [
  (525, 1024), (32887, 64000), (65923, 128000), (8259, 16000),
  (66221, 128000), (6637, 12800), (66519, 128000), (16667, 32000),
  (66817, 128000), (33483, 64000), (13423, 25600)]

private theorem root088_m3_q4F_vlo_060_cell000 :
    qlt (525, 1024) (32887, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (525, 1024) (32887, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell001 :
    qlt (32887, 64000) (65923, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (32887, 64000) (65923, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell002 :
    qlt (65923, 128000) (8259, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (65923, 128000) (8259, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell003 :
    qlt (8259, 16000) (66221, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8259, 16000) (66221, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell004 :
    qlt (66221, 128000) (6637, 12800) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (66221, 128000) (6637, 12800)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell005 :
    qlt (6637, 12800) (66519, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (6637, 12800) (66519, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell006 :
    qlt (66519, 128000) (16667, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (66519, 128000) (16667, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell007 :
    qlt (16667, 32000) (66817, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (16667, 32000) (66817, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell008 :
    qlt (66817, 128000) (33483, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (66817, 128000) (33483, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_060_cell009 :
    qlt (33483, 64000) (13423, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33483, 64000) (13423, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_060 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_060_b = true := by
  simp only [q4F_vlo_060_b, cellsOK, root088_m3_q4F_vlo_060_cell000.1, root088_m3_q4F_vlo_060_cell000.2, root088_m3_q4F_vlo_060_cell001.1, root088_m3_q4F_vlo_060_cell001.2, root088_m3_q4F_vlo_060_cell002.1, root088_m3_q4F_vlo_060_cell002.2, root088_m3_q4F_vlo_060_cell003.1, root088_m3_q4F_vlo_060_cell003.2, root088_m3_q4F_vlo_060_cell004.1, root088_m3_q4F_vlo_060_cell004.2, root088_m3_q4F_vlo_060_cell005.1, root088_m3_q4F_vlo_060_cell005.2, root088_m3_q4F_vlo_060_cell006.1, root088_m3_q4F_vlo_060_cell006.2, root088_m3_q4F_vlo_060_cell007.1, root088_m3_q4F_vlo_060_cell007.2, root088_m3_q4F_vlo_060_cell008.1, root088_m3_q4F_vlo_060_cell008.2, root088_m3_q4F_vlo_060_cell009.1, root088_m3_q4F_vlo_060_cell009.2, Bool.true_and]

/-- Breakpoints of cells 610..619 of piece `vlo` (q = 4). -/
def q4F_vlo_061_b : List QF := [
  (13423, 25600), (1051, 2000), (67413, 128000), (33781, 64000),
  (67711, 128000), (3393, 6400), (68009, 128000), (34079, 64000),
  (68307, 128000), (8557, 16000), (13721, 25600)]

private theorem root088_m3_q4F_vlo_061_cell000 :
    qlt (13423, 25600) (1051, 2000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13423, 25600) (1051, 2000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell001 :
    qlt (1051, 2000) (67413, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1051, 2000) (67413, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell002 :
    qlt (67413, 128000) (33781, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (67413, 128000) (33781, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell003 :
    qlt (33781, 64000) (67711, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (33781, 64000) (67711, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell004 :
    qlt (67711, 128000) (3393, 6400) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (67711, 128000) (3393, 6400)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell005 :
    qlt (3393, 6400) (68009, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (3393, 6400) (68009, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell006 :
    qlt (68009, 128000) (34079, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (68009, 128000) (34079, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell007 :
    qlt (34079, 64000) (68307, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34079, 64000) (68307, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell008 :
    qlt (68307, 128000) (8557, 16000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (68307, 128000) (8557, 16000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_061_cell009 :
    qlt (8557, 16000) (13721, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (8557, 16000) (13721, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_061 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_061_b = true := by
  simp only [q4F_vlo_061_b, cellsOK, root088_m3_q4F_vlo_061_cell000.1, root088_m3_q4F_vlo_061_cell000.2, root088_m3_q4F_vlo_061_cell001.1, root088_m3_q4F_vlo_061_cell001.2, root088_m3_q4F_vlo_061_cell002.1, root088_m3_q4F_vlo_061_cell002.2, root088_m3_q4F_vlo_061_cell003.1, root088_m3_q4F_vlo_061_cell003.2, root088_m3_q4F_vlo_061_cell004.1, root088_m3_q4F_vlo_061_cell004.2, root088_m3_q4F_vlo_061_cell005.1, root088_m3_q4F_vlo_061_cell005.2, root088_m3_q4F_vlo_061_cell006.1, root088_m3_q4F_vlo_061_cell006.2, root088_m3_q4F_vlo_061_cell007.1, root088_m3_q4F_vlo_061_cell007.2, root088_m3_q4F_vlo_061_cell008.1, root088_m3_q4F_vlo_061_cell008.2, root088_m3_q4F_vlo_061_cell009.1, root088_m3_q4F_vlo_061_cell009.2, Bool.true_and]

/-- Breakpoints of cells 620..629 of piece `vlo` (q = 4). -/
def q4F_vlo_062_b : List QF := [
  (13721, 25600), (34377, 64000), (68903, 128000), (17263, 32000),
  (69201, 128000), (1387, 2560), (69499, 128000), (4353, 8000),
  (69797, 128000), (34973, 64000), (14019, 25600)]

private theorem root088_m3_q4F_vlo_062_cell000 :
    qlt (13721, 25600) (34377, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (13721, 25600) (34377, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell001 :
    qlt (34377, 64000) (68903, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34377, 64000) (68903, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell002 :
    qlt (68903, 128000) (17263, 32000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (68903, 128000) (17263, 32000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell003 :
    qlt (17263, 32000) (69201, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (17263, 32000) (69201, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell004 :
    qlt (69201, 128000) (1387, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (69201, 128000) (1387, 2560)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell005 :
    qlt (1387, 2560) (69499, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (1387, 2560) (69499, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell006 :
    qlt (69499, 128000) (4353, 8000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (69499, 128000) (4353, 8000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell007 :
    qlt (4353, 8000) (69797, 128000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (4353, 8000) (69797, 128000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell008 :
    qlt (69797, 128000) (34973, 64000) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (69797, 128000) (34973, 64000)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_vlo_062_cell009 :
    qlt (34973, 64000) (14019, 25600) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .vlo) (34973, 64000) (14019, 25600)) (kvQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2270 transcendental evaluations (field mode). -/
theorem q4F_vlo_062 :
    cellsOK (fieldUB q4D 4 vLogRF .vlo) (kvQ 4) q4F_vlo_062_b = true := by
  simp only [q4F_vlo_062_b, cellsOK, root088_m3_q4F_vlo_062_cell000.1, root088_m3_q4F_vlo_062_cell000.2, root088_m3_q4F_vlo_062_cell001.1, root088_m3_q4F_vlo_062_cell001.2, root088_m3_q4F_vlo_062_cell002.1, root088_m3_q4F_vlo_062_cell002.2, root088_m3_q4F_vlo_062_cell003.1, root088_m3_q4F_vlo_062_cell003.2, root088_m3_q4F_vlo_062_cell004.1, root088_m3_q4F_vlo_062_cell004.2, root088_m3_q4F_vlo_062_cell005.1, root088_m3_q4F_vlo_062_cell005.2, root088_m3_q4F_vlo_062_cell006.1, root088_m3_q4F_vlo_062_cell006.2, root088_m3_q4F_vlo_062_cell007.1, root088_m3_q4F_vlo_062_cell007.2, root088_m3_q4F_vlo_062_cell008.1, root088_m3_q4F_vlo_062_cell008.2, root088_m3_q4F_vlo_062_cell009.1, root088_m3_q4F_vlo_062_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
