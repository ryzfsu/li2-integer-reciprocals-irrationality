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

/-- Breakpoints of cells 600..609 of piece `vlo` (q = 2). -/
def q2F_vlo_060_b : List QF := [
  (619, 1280), (62049, 128000), (31099, 64000), (62347, 128000),
  (1953, 4000), (12529, 25600), (31397, 64000), (62943, 128000),
  (15773, 32000), (63241, 128000), (6339, 12800)]

private theorem root088_m3_q2F_vlo_060_cell000 :
    qlt (619, 1280) (62049, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (619, 1280) (62049, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell001 :
    qlt (62049, 128000) (31099, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (62049, 128000) (31099, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell002 :
    qlt (31099, 64000) (62347, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31099, 64000) (62347, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell003 :
    qlt (62347, 128000) (1953, 4000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (62347, 128000) (1953, 4000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell004 :
    qlt (1953, 4000) (12529, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1953, 4000) (12529, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell005 :
    qlt (12529, 25600) (31397, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12529, 25600) (31397, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell006 :
    qlt (31397, 64000) (62943, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31397, 64000) (62943, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell007 :
    qlt (62943, 128000) (15773, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (62943, 128000) (15773, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell008 :
    qlt (15773, 32000) (63241, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15773, 32000) (63241, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_060_cell009 :
    qlt (63241, 128000) (6339, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (63241, 128000) (6339, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_060 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_060_b = true := by
  simp only [q2F_vlo_060_b, cellsOK, root088_m3_q2F_vlo_060_cell000.1, root088_m3_q2F_vlo_060_cell000.2, root088_m3_q2F_vlo_060_cell001.1, root088_m3_q2F_vlo_060_cell001.2, root088_m3_q2F_vlo_060_cell002.1, root088_m3_q2F_vlo_060_cell002.2, root088_m3_q2F_vlo_060_cell003.1, root088_m3_q2F_vlo_060_cell003.2, root088_m3_q2F_vlo_060_cell004.1, root088_m3_q2F_vlo_060_cell004.2, root088_m3_q2F_vlo_060_cell005.1, root088_m3_q2F_vlo_060_cell005.2, root088_m3_q2F_vlo_060_cell006.1, root088_m3_q2F_vlo_060_cell006.2, root088_m3_q2F_vlo_060_cell007.1, root088_m3_q2F_vlo_060_cell007.2, root088_m3_q2F_vlo_060_cell008.1, root088_m3_q2F_vlo_060_cell008.2, root088_m3_q2F_vlo_060_cell009.1, root088_m3_q2F_vlo_060_cell009.2, Bool.true_and]

/-- Breakpoints of cells 610..619 of piece `vlo` (q = 2). -/
def q2F_vlo_061_b : List QF := [
  (6339, 12800), (63539, 128000), (7961, 16000), (63837, 128000),
  (31993, 64000), (12827, 25600), (16071, 32000), (64433, 128000),
  (32291, 64000), (64731, 128000), (811, 1600)]

private theorem root088_m3_q2F_vlo_061_cell000 :
    qlt (6339, 12800) (63539, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6339, 12800) (63539, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell001 :
    qlt (63539, 128000) (7961, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (63539, 128000) (7961, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell002 :
    qlt (7961, 16000) (63837, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7961, 16000) (63837, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell003 :
    qlt (63837, 128000) (31993, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (63837, 128000) (31993, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell004 :
    qlt (31993, 64000) (12827, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (31993, 64000) (12827, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell005 :
    qlt (12827, 25600) (16071, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12827, 25600) (16071, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell006 :
    qlt (16071, 32000) (64433, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16071, 32000) (64433, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell007 :
    qlt (64433, 128000) (32291, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (64433, 128000) (32291, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell008 :
    qlt (32291, 64000) (64731, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32291, 64000) (64731, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_061_cell009 :
    qlt (64731, 128000) (811, 1600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (64731, 128000) (811, 1600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_061 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_061_b = true := by
  simp only [q2F_vlo_061_b, cellsOK, root088_m3_q2F_vlo_061_cell000.1, root088_m3_q2F_vlo_061_cell000.2, root088_m3_q2F_vlo_061_cell001.1, root088_m3_q2F_vlo_061_cell001.2, root088_m3_q2F_vlo_061_cell002.1, root088_m3_q2F_vlo_061_cell002.2, root088_m3_q2F_vlo_061_cell003.1, root088_m3_q2F_vlo_061_cell003.2, root088_m3_q2F_vlo_061_cell004.1, root088_m3_q2F_vlo_061_cell004.2, root088_m3_q2F_vlo_061_cell005.1, root088_m3_q2F_vlo_061_cell005.2, root088_m3_q2F_vlo_061_cell006.1, root088_m3_q2F_vlo_061_cell006.2, root088_m3_q2F_vlo_061_cell007.1, root088_m3_q2F_vlo_061_cell007.2, root088_m3_q2F_vlo_061_cell008.1, root088_m3_q2F_vlo_061_cell008.2, root088_m3_q2F_vlo_061_cell009.1, root088_m3_q2F_vlo_061_cell009.2, Bool.true_and]

/-- Breakpoints of cells 620..629 of piece `vlo` (q = 2). -/
def q2F_vlo_062_b : List QF := [
  (811, 1600), (65029, 128000), (32589, 64000), (65327, 128000),
  (16369, 32000), (525, 1024), (32887, 64000), (65923, 128000),
  (8259, 16000), (66221, 128000), (6637, 12800)]

private theorem root088_m3_q2F_vlo_062_cell000 :
    qlt (811, 1600) (65029, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (811, 1600) (65029, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell001 :
    qlt (65029, 128000) (32589, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (65029, 128000) (32589, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell002 :
    qlt (32589, 64000) (65327, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32589, 64000) (65327, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell003 :
    qlt (65327, 128000) (16369, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (65327, 128000) (16369, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell004 :
    qlt (16369, 32000) (525, 1024) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16369, 32000) (525, 1024)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell005 :
    qlt (525, 1024) (32887, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (525, 1024) (32887, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell006 :
    qlt (32887, 64000) (65923, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (32887, 64000) (65923, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell007 :
    qlt (65923, 128000) (8259, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (65923, 128000) (8259, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell008 :
    qlt (8259, 16000) (66221, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8259, 16000) (66221, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_062_cell009 :
    qlt (66221, 128000) (6637, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (66221, 128000) (6637, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_062 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_062_b = true := by
  simp only [q2F_vlo_062_b, cellsOK, root088_m3_q2F_vlo_062_cell000.1, root088_m3_q2F_vlo_062_cell000.2, root088_m3_q2F_vlo_062_cell001.1, root088_m3_q2F_vlo_062_cell001.2, root088_m3_q2F_vlo_062_cell002.1, root088_m3_q2F_vlo_062_cell002.2, root088_m3_q2F_vlo_062_cell003.1, root088_m3_q2F_vlo_062_cell003.2, root088_m3_q2F_vlo_062_cell004.1, root088_m3_q2F_vlo_062_cell004.2, root088_m3_q2F_vlo_062_cell005.1, root088_m3_q2F_vlo_062_cell005.2, root088_m3_q2F_vlo_062_cell006.1, root088_m3_q2F_vlo_062_cell006.2, root088_m3_q2F_vlo_062_cell007.1, root088_m3_q2F_vlo_062_cell007.2, root088_m3_q2F_vlo_062_cell008.1, root088_m3_q2F_vlo_062_cell008.2, root088_m3_q2F_vlo_062_cell009.1, root088_m3_q2F_vlo_062_cell009.2, Bool.true_and]

/-- Breakpoints of cells 630..639 of piece `vlo` (q = 2). -/
def q2F_vlo_063_b : List QF := [
  (6637, 12800), (66519, 128000), (16667, 32000), (66817, 128000),
  (33483, 64000), (13423, 25600), (1051, 2000), (67413, 128000),
  (33781, 64000), (67711, 128000), (3393, 6400)]

private theorem root088_m3_q2F_vlo_063_cell000 :
    qlt (6637, 12800) (66519, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6637, 12800) (66519, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell001 :
    qlt (66519, 128000) (16667, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (66519, 128000) (16667, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell002 :
    qlt (16667, 32000) (66817, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16667, 32000) (66817, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell003 :
    qlt (66817, 128000) (33483, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (66817, 128000) (33483, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell004 :
    qlt (33483, 64000) (13423, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33483, 64000) (13423, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell005 :
    qlt (13423, 25600) (1051, 2000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13423, 25600) (1051, 2000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell006 :
    qlt (1051, 2000) (67413, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1051, 2000) (67413, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell007 :
    qlt (67413, 128000) (33781, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (67413, 128000) (33781, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell008 :
    qlt (33781, 64000) (67711, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33781, 64000) (67711, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_063_cell009 :
    qlt (67711, 128000) (3393, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (67711, 128000) (3393, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_063 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_063_b = true := by
  simp only [q2F_vlo_063_b, cellsOK, root088_m3_q2F_vlo_063_cell000.1, root088_m3_q2F_vlo_063_cell000.2, root088_m3_q2F_vlo_063_cell001.1, root088_m3_q2F_vlo_063_cell001.2, root088_m3_q2F_vlo_063_cell002.1, root088_m3_q2F_vlo_063_cell002.2, root088_m3_q2F_vlo_063_cell003.1, root088_m3_q2F_vlo_063_cell003.2, root088_m3_q2F_vlo_063_cell004.1, root088_m3_q2F_vlo_063_cell004.2, root088_m3_q2F_vlo_063_cell005.1, root088_m3_q2F_vlo_063_cell005.2, root088_m3_q2F_vlo_063_cell006.1, root088_m3_q2F_vlo_063_cell006.2, root088_m3_q2F_vlo_063_cell007.1, root088_m3_q2F_vlo_063_cell007.2, root088_m3_q2F_vlo_063_cell008.1, root088_m3_q2F_vlo_063_cell008.2, root088_m3_q2F_vlo_063_cell009.1, root088_m3_q2F_vlo_063_cell009.2, Bool.true_and]

/-- Breakpoints of cells 640..649 of piece `vlo` (q = 2). -/
def q2F_vlo_064_b : List QF := [
  (3393, 6400), (68009, 128000), (34079, 64000), (68307, 128000),
  (8557, 16000), (13721, 25600), (34377, 64000), (68903, 128000),
  (17263, 32000), (69201, 128000), (1387, 2560)]

private theorem root088_m3_q2F_vlo_064_cell000 :
    qlt (3393, 6400) (68009, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3393, 6400) (68009, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell001 :
    qlt (68009, 128000) (34079, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (68009, 128000) (34079, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell002 :
    qlt (34079, 64000) (68307, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34079, 64000) (68307, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell003 :
    qlt (68307, 128000) (8557, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (68307, 128000) (8557, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell004 :
    qlt (8557, 16000) (13721, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8557, 16000) (13721, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell005 :
    qlt (13721, 25600) (34377, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13721, 25600) (34377, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell006 :
    qlt (34377, 64000) (68903, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34377, 64000) (68903, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell007 :
    qlt (68903, 128000) (17263, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (68903, 128000) (17263, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell008 :
    qlt (17263, 32000) (69201, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17263, 32000) (69201, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_064_cell009 :
    qlt (69201, 128000) (1387, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (69201, 128000) (1387, 2560)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_064 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_064_b = true := by
  simp only [q2F_vlo_064_b, cellsOK, root088_m3_q2F_vlo_064_cell000.1, root088_m3_q2F_vlo_064_cell000.2, root088_m3_q2F_vlo_064_cell001.1, root088_m3_q2F_vlo_064_cell001.2, root088_m3_q2F_vlo_064_cell002.1, root088_m3_q2F_vlo_064_cell002.2, root088_m3_q2F_vlo_064_cell003.1, root088_m3_q2F_vlo_064_cell003.2, root088_m3_q2F_vlo_064_cell004.1, root088_m3_q2F_vlo_064_cell004.2, root088_m3_q2F_vlo_064_cell005.1, root088_m3_q2F_vlo_064_cell005.2, root088_m3_q2F_vlo_064_cell006.1, root088_m3_q2F_vlo_064_cell006.2, root088_m3_q2F_vlo_064_cell007.1, root088_m3_q2F_vlo_064_cell007.2, root088_m3_q2F_vlo_064_cell008.1, root088_m3_q2F_vlo_064_cell008.2, root088_m3_q2F_vlo_064_cell009.1, root088_m3_q2F_vlo_064_cell009.2, Bool.true_and]

/-- Breakpoints of cells 650..659 of piece `vlo` (q = 2). -/
def q2F_vlo_065_b : List QF := [
  (1387, 2560), (69499, 128000), (4353, 8000), (69797, 128000),
  (34973, 64000), (14019, 25600), (17561, 32000), (70393, 128000),
  (35271, 64000), (70691, 128000), (1771, 3200)]

private theorem root088_m3_q2F_vlo_065_cell000 :
    qlt (1387, 2560) (69499, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1387, 2560) (69499, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell001 :
    qlt (69499, 128000) (4353, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (69499, 128000) (4353, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell002 :
    qlt (4353, 8000) (69797, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4353, 8000) (69797, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell003 :
    qlt (69797, 128000) (34973, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (69797, 128000) (34973, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell004 :
    qlt (34973, 64000) (14019, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (34973, 64000) (14019, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell005 :
    qlt (14019, 25600) (17561, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14019, 25600) (17561, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell006 :
    qlt (17561, 32000) (70393, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17561, 32000) (70393, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell007 :
    qlt (70393, 128000) (35271, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (70393, 128000) (35271, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell008 :
    qlt (35271, 64000) (70691, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (35271, 64000) (70691, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_065_cell009 :
    qlt (70691, 128000) (1771, 3200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (70691, 128000) (1771, 3200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_065 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_065_b = true := by
  simp only [q2F_vlo_065_b, cellsOK, root088_m3_q2F_vlo_065_cell000.1, root088_m3_q2F_vlo_065_cell000.2, root088_m3_q2F_vlo_065_cell001.1, root088_m3_q2F_vlo_065_cell001.2, root088_m3_q2F_vlo_065_cell002.1, root088_m3_q2F_vlo_065_cell002.2, root088_m3_q2F_vlo_065_cell003.1, root088_m3_q2F_vlo_065_cell003.2, root088_m3_q2F_vlo_065_cell004.1, root088_m3_q2F_vlo_065_cell004.2, root088_m3_q2F_vlo_065_cell005.1, root088_m3_q2F_vlo_065_cell005.2, root088_m3_q2F_vlo_065_cell006.1, root088_m3_q2F_vlo_065_cell006.2, root088_m3_q2F_vlo_065_cell007.1, root088_m3_q2F_vlo_065_cell007.2, root088_m3_q2F_vlo_065_cell008.1, root088_m3_q2F_vlo_065_cell008.2, root088_m3_q2F_vlo_065_cell009.1, root088_m3_q2F_vlo_065_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
