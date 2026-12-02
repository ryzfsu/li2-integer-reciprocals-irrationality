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

/-- Breakpoints of cells 240..249 of piece `vlo` (q = 2). -/
def q2F_vlo_024_b : List QF := [
  (3589, 25600), (36039, 256000), (9047, 64000), (36337, 256000),
  (18243, 128000), (7327, 51200), (2299, 16000), (36933, 256000),
  (18541, 128000), (37231, 256000), (1869, 12800)]

private theorem root088_m3_q2F_vlo_024_cell000 :
    qlt (3589, 25600) (36039, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3589, 25600) (36039, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell001 :
    qlt (36039, 256000) (9047, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (36039, 256000) (9047, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell002 :
    qlt (9047, 64000) (36337, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9047, 64000) (36337, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell003 :
    qlt (36337, 256000) (18243, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (36337, 256000) (18243, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell004 :
    qlt (18243, 128000) (7327, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18243, 128000) (7327, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell005 :
    qlt (7327, 51200) (2299, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7327, 51200) (2299, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell006 :
    qlt (2299, 16000) (36933, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2299, 16000) (36933, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell007 :
    qlt (36933, 256000) (18541, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (36933, 256000) (18541, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell008 :
    qlt (18541, 128000) (37231, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18541, 128000) (37231, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_024_cell009 :
    qlt (37231, 256000) (1869, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (37231, 256000) (1869, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_024 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_024_b = true := by
  simp only [q2F_vlo_024_b, cellsOK, root088_m3_q2F_vlo_024_cell000.1, root088_m3_q2F_vlo_024_cell000.2, root088_m3_q2F_vlo_024_cell001.1, root088_m3_q2F_vlo_024_cell001.2, root088_m3_q2F_vlo_024_cell002.1, root088_m3_q2F_vlo_024_cell002.2, root088_m3_q2F_vlo_024_cell003.1, root088_m3_q2F_vlo_024_cell003.2, root088_m3_q2F_vlo_024_cell004.1, root088_m3_q2F_vlo_024_cell004.2, root088_m3_q2F_vlo_024_cell005.1, root088_m3_q2F_vlo_024_cell005.2, root088_m3_q2F_vlo_024_cell006.1, root088_m3_q2F_vlo_024_cell006.2, root088_m3_q2F_vlo_024_cell007.1, root088_m3_q2F_vlo_024_cell007.2, root088_m3_q2F_vlo_024_cell008.1, root088_m3_q2F_vlo_024_cell008.2, root088_m3_q2F_vlo_024_cell009.1, root088_m3_q2F_vlo_024_cell009.2, Bool.true_and]

/-- Breakpoints of cells 250..259 of piece `vlo` (q = 2). -/
def q2F_vlo_025_b : List QF := [
  (1869, 12800), (37529, 256000), (18839, 128000), (37827, 256000),
  (4747, 32000), (305, 2048), (19137, 128000), (38423, 256000),
  (9643, 64000), (38721, 256000), (3887, 25600)]

private theorem root088_m3_q2F_vlo_025_cell000 :
    qlt (1869, 12800) (37529, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1869, 12800) (37529, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell001 :
    qlt (37529, 256000) (18839, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (37529, 256000) (18839, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell002 :
    qlt (18839, 128000) (37827, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (18839, 128000) (37827, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell003 :
    qlt (37827, 256000) (4747, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (37827, 256000) (4747, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell004 :
    qlt (4747, 32000) (305, 2048) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4747, 32000) (305, 2048)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell005 :
    qlt (305, 2048) (19137, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (305, 2048) (19137, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell006 :
    qlt (19137, 128000) (38423, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19137, 128000) (38423, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell007 :
    qlt (38423, 256000) (9643, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (38423, 256000) (9643, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell008 :
    qlt (9643, 64000) (38721, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9643, 64000) (38721, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_025_cell009 :
    qlt (38721, 256000) (3887, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (38721, 256000) (3887, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_025 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_025_b = true := by
  simp only [q2F_vlo_025_b, cellsOK, root088_m3_q2F_vlo_025_cell000.1, root088_m3_q2F_vlo_025_cell000.2, root088_m3_q2F_vlo_025_cell001.1, root088_m3_q2F_vlo_025_cell001.2, root088_m3_q2F_vlo_025_cell002.1, root088_m3_q2F_vlo_025_cell002.2, root088_m3_q2F_vlo_025_cell003.1, root088_m3_q2F_vlo_025_cell003.2, root088_m3_q2F_vlo_025_cell004.1, root088_m3_q2F_vlo_025_cell004.2, root088_m3_q2F_vlo_025_cell005.1, root088_m3_q2F_vlo_025_cell005.2, root088_m3_q2F_vlo_025_cell006.1, root088_m3_q2F_vlo_025_cell006.2, root088_m3_q2F_vlo_025_cell007.1, root088_m3_q2F_vlo_025_cell007.2, root088_m3_q2F_vlo_025_cell008.1, root088_m3_q2F_vlo_025_cell008.2, root088_m3_q2F_vlo_025_cell009.1, root088_m3_q2F_vlo_025_cell009.2, Bool.true_and]

/-- Breakpoints of cells 260..269 of piece `vlo` (q = 2). -/
def q2F_vlo_026_b : List QF := [
  (3887, 25600), (39019, 256000), (153, 1000), (39317, 256000),
  (19733, 128000), (7923, 51200), (9941, 64000), (39913, 256000),
  (20031, 128000), (40211, 256000), (1009, 6400)]

private theorem root088_m3_q2F_vlo_026_cell000 :
    qlt (3887, 25600) (39019, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3887, 25600) (39019, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell001 :
    qlt (39019, 256000) (153, 1000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39019, 256000) (153, 1000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell002 :
    qlt (153, 1000) (39317, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (153, 1000) (39317, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell003 :
    qlt (39317, 256000) (19733, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39317, 256000) (19733, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell004 :
    qlt (19733, 128000) (7923, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (19733, 128000) (7923, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell005 :
    qlt (7923, 51200) (9941, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7923, 51200) (9941, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell006 :
    qlt (9941, 64000) (39913, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9941, 64000) (39913, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell007 :
    qlt (39913, 256000) (20031, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (39913, 256000) (20031, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell008 :
    qlt (20031, 128000) (40211, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20031, 128000) (40211, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_026_cell009 :
    qlt (40211, 256000) (1009, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (40211, 256000) (1009, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_026 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_026_b = true := by
  simp only [q2F_vlo_026_b, cellsOK, root088_m3_q2F_vlo_026_cell000.1, root088_m3_q2F_vlo_026_cell000.2, root088_m3_q2F_vlo_026_cell001.1, root088_m3_q2F_vlo_026_cell001.2, root088_m3_q2F_vlo_026_cell002.1, root088_m3_q2F_vlo_026_cell002.2, root088_m3_q2F_vlo_026_cell003.1, root088_m3_q2F_vlo_026_cell003.2, root088_m3_q2F_vlo_026_cell004.1, root088_m3_q2F_vlo_026_cell004.2, root088_m3_q2F_vlo_026_cell005.1, root088_m3_q2F_vlo_026_cell005.2, root088_m3_q2F_vlo_026_cell006.1, root088_m3_q2F_vlo_026_cell006.2, root088_m3_q2F_vlo_026_cell007.1, root088_m3_q2F_vlo_026_cell007.2, root088_m3_q2F_vlo_026_cell008.1, root088_m3_q2F_vlo_026_cell008.2, root088_m3_q2F_vlo_026_cell009.1, root088_m3_q2F_vlo_026_cell009.2, Bool.true_and]

/-- Breakpoints of cells 270..279 of piece `vlo` (q = 2). -/
def q2F_vlo_027_b : List QF := [
  (1009, 6400), (40509, 256000), (20329, 128000), (40807, 256000),
  (10239, 64000), (8221, 51200), (20627, 128000), (41403, 256000),
  (2597, 16000), (41701, 256000), (837, 5120)]

private theorem root088_m3_q2F_vlo_027_cell000 :
    qlt (1009, 6400) (40509, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1009, 6400) (40509, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell001 :
    qlt (40509, 256000) (20329, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (40509, 256000) (20329, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell002 :
    qlt (20329, 128000) (40807, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20329, 128000) (40807, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell003 :
    qlt (40807, 256000) (10239, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (40807, 256000) (10239, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell004 :
    qlt (10239, 64000) (8221, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10239, 64000) (8221, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell005 :
    qlt (8221, 51200) (20627, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8221, 51200) (20627, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell006 :
    qlt (20627, 128000) (41403, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (20627, 128000) (41403, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell007 :
    qlt (41403, 256000) (2597, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (41403, 256000) (2597, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell008 :
    qlt (2597, 16000) (41701, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2597, 16000) (41701, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_027_cell009 :
    qlt (41701, 256000) (837, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (41701, 256000) (837, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_027 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_027_b = true := by
  simp only [q2F_vlo_027_b, cellsOK, root088_m3_q2F_vlo_027_cell000.1, root088_m3_q2F_vlo_027_cell000.2, root088_m3_q2F_vlo_027_cell001.1, root088_m3_q2F_vlo_027_cell001.2, root088_m3_q2F_vlo_027_cell002.1, root088_m3_q2F_vlo_027_cell002.2, root088_m3_q2F_vlo_027_cell003.1, root088_m3_q2F_vlo_027_cell003.2, root088_m3_q2F_vlo_027_cell004.1, root088_m3_q2F_vlo_027_cell004.2, root088_m3_q2F_vlo_027_cell005.1, root088_m3_q2F_vlo_027_cell005.2, root088_m3_q2F_vlo_027_cell006.1, root088_m3_q2F_vlo_027_cell006.2, root088_m3_q2F_vlo_027_cell007.1, root088_m3_q2F_vlo_027_cell007.2, root088_m3_q2F_vlo_027_cell008.1, root088_m3_q2F_vlo_027_cell008.2, root088_m3_q2F_vlo_027_cell009.1, root088_m3_q2F_vlo_027_cell009.2, Bool.true_and]

/-- Breakpoints of cells 280..289 of piece `vlo` (q = 2). -/
def q2F_vlo_028_b : List QF := [
  (837, 5120), (41999, 256000), (10537, 64000), (42297, 256000),
  (21223, 128000), (8519, 51200), (5343, 32000), (42893, 256000),
  (21521, 128000), (43191, 256000), (2167, 12800)]

private theorem root088_m3_q2F_vlo_028_cell000 :
    qlt (837, 5120) (41999, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (837, 5120) (41999, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell001 :
    qlt (41999, 256000) (10537, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (41999, 256000) (10537, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell002 :
    qlt (10537, 64000) (42297, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10537, 64000) (42297, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell003 :
    qlt (42297, 256000) (21223, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (42297, 256000) (21223, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell004 :
    qlt (21223, 128000) (8519, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21223, 128000) (8519, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell005 :
    qlt (8519, 51200) (5343, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8519, 51200) (5343, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell006 :
    qlt (5343, 32000) (42893, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5343, 32000) (42893, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell007 :
    qlt (42893, 256000) (21521, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (42893, 256000) (21521, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell008 :
    qlt (21521, 128000) (43191, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21521, 128000) (43191, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_028_cell009 :
    qlt (43191, 256000) (2167, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (43191, 256000) (2167, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_028 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_028_b = true := by
  simp only [q2F_vlo_028_b, cellsOK, root088_m3_q2F_vlo_028_cell000.1, root088_m3_q2F_vlo_028_cell000.2, root088_m3_q2F_vlo_028_cell001.1, root088_m3_q2F_vlo_028_cell001.2, root088_m3_q2F_vlo_028_cell002.1, root088_m3_q2F_vlo_028_cell002.2, root088_m3_q2F_vlo_028_cell003.1, root088_m3_q2F_vlo_028_cell003.2, root088_m3_q2F_vlo_028_cell004.1, root088_m3_q2F_vlo_028_cell004.2, root088_m3_q2F_vlo_028_cell005.1, root088_m3_q2F_vlo_028_cell005.2, root088_m3_q2F_vlo_028_cell006.1, root088_m3_q2F_vlo_028_cell006.2, root088_m3_q2F_vlo_028_cell007.1, root088_m3_q2F_vlo_028_cell007.2, root088_m3_q2F_vlo_028_cell008.1, root088_m3_q2F_vlo_028_cell008.2, root088_m3_q2F_vlo_028_cell009.1, root088_m3_q2F_vlo_028_cell009.2, Bool.true_and]

/-- Breakpoints of cells 290..299 of piece `vlo` (q = 2). -/
def q2F_vlo_029_b : List QF := [
  (2167, 12800), (43489, 256000), (21819, 128000), (43787, 256000),
  (1373, 8000), (8817, 51200), (22117, 128000), (44383, 256000),
  (11133, 64000), (44681, 256000), (4483, 25600)]

private theorem root088_m3_q2F_vlo_029_cell000 :
    qlt (2167, 12800) (43489, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2167, 12800) (43489, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell001 :
    qlt (43489, 256000) (21819, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (43489, 256000) (21819, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell002 :
    qlt (21819, 128000) (43787, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (21819, 128000) (43787, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell003 :
    qlt (43787, 256000) (1373, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (43787, 256000) (1373, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell004 :
    qlt (1373, 8000) (8817, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1373, 8000) (8817, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell005 :
    qlt (8817, 51200) (22117, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8817, 51200) (22117, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell006 :
    qlt (22117, 128000) (44383, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (22117, 128000) (44383, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell007 :
    qlt (44383, 256000) (11133, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (44383, 256000) (11133, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell008 :
    qlt (11133, 64000) (44681, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11133, 64000) (44681, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_029_cell009 :
    qlt (44681, 256000) (4483, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (44681, 256000) (4483, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_029 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_029_b = true := by
  simp only [q2F_vlo_029_b, cellsOK, root088_m3_q2F_vlo_029_cell000.1, root088_m3_q2F_vlo_029_cell000.2, root088_m3_q2F_vlo_029_cell001.1, root088_m3_q2F_vlo_029_cell001.2, root088_m3_q2F_vlo_029_cell002.1, root088_m3_q2F_vlo_029_cell002.2, root088_m3_q2F_vlo_029_cell003.1, root088_m3_q2F_vlo_029_cell003.2, root088_m3_q2F_vlo_029_cell004.1, root088_m3_q2F_vlo_029_cell004.2, root088_m3_q2F_vlo_029_cell005.1, root088_m3_q2F_vlo_029_cell005.2, root088_m3_q2F_vlo_029_cell006.1, root088_m3_q2F_vlo_029_cell006.2, root088_m3_q2F_vlo_029_cell007.1, root088_m3_q2F_vlo_029_cell007.2, root088_m3_q2F_vlo_029_cell008.1, root088_m3_q2F_vlo_029_cell008.2, root088_m3_q2F_vlo_029_cell009.1, root088_m3_q2F_vlo_029_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
