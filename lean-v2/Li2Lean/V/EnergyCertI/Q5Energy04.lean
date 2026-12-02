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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitDq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 1404 transcendental evaluations (energy mode). -/
theorem q5E_pp_23_36 :
    energyShardOK q5D 5 vLogRE .pp 23 36 (-320480497861865201) = true := by
  decide +kernel

/-- 1496 transcendental evaluations (energy mode). -/
theorem q5E_pp_36_52 :
    energyShardOK q5D 5 vLogRE .pp 36 52 (-337803968144204141) = true := by
  decide +kernel

/-- 1444 transcendental evaluations (energy mode). -/
theorem q5E_pp_52_71 :
    energyShardOK q5D 5 vLogRE .pp 52 71 (-302285962648152416) = true := by
  decide +kernel

/-- 1470 transcendental evaluations (energy mode). -/
theorem q5E_pp_71_99 :
    energyShardOK q5D 5 vLogRE .pp 71 99 (-631723806881494613) = true := by
  decide +kernel

/-- 741 transcendental evaluations (energy mode). -/
theorem q5E_pp_99_137 :
    energyShardOK q5D 5 vLogRE .pp 99 137 (-595815225094322797) = true := by
  decide +kernel

/-- Series terms of `D_q` (q = 5), each checked once. -/
def q5DqTab : List IV := [
  (1639941819434433551, 1639941819434433564),
  (-95514856316813480, -95514856316813478),
  (8933347262987377, 8933347262987378),
  (-1030774529467994, -1030774529467993),
  (133954152533321, 133954152533322),
  (-18793239987147, -18793239987146),
  (2781355925951, 2781355925952),
  (-428187775349, -428187775348),
  (67946417400, 67946417401),
  (-11043895809, -11043895808),
  (1830380236, 1830380237),
  (-308296848, -308296847),
  (52637650, 52637651),
  (-9091981, -9091980),
  (1586234, 1586235),
  (-279169, -279168),
  (49511, 49512),
  (-8841, -8840),
  (1588, 1589),
  (-287, -286),
  (52, 53),
  (-10, -9),
  (1, 2),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0)]

private theorem q5DqT00 : dqTerm 5 q5D 0 = q5DqTab.getD 0 zero := by decide +kernel
private theorem q5DqT01 : dqTerm 5 q5D 1 = q5DqTab.getD 1 zero := by decide +kernel
private theorem q5DqT02 : dqTerm 5 q5D 2 = q5DqTab.getD 2 zero := by decide +kernel
private theorem q5DqT03 : dqTerm 5 q5D 3 = q5DqTab.getD 3 zero := by decide +kernel
private theorem q5DqT04 : dqTerm 5 q5D 4 = q5DqTab.getD 4 zero := by decide +kernel
private theorem q5DqT05 : dqTerm 5 q5D 5 = q5DqTab.getD 5 zero := by decide +kernel
private theorem q5DqT06 : dqTerm 5 q5D 6 = q5DqTab.getD 6 zero := by decide +kernel
private theorem q5DqT07 : dqTerm 5 q5D 7 = q5DqTab.getD 7 zero := by decide +kernel
private theorem q5DqT08 : dqTerm 5 q5D 8 = q5DqTab.getD 8 zero := by decide +kernel
private theorem q5DqT09 : dqTerm 5 q5D 9 = q5DqTab.getD 9 zero := by decide +kernel
private theorem q5DqT10 : dqTerm 5 q5D 10 = q5DqTab.getD 10 zero := by decide +kernel
private theorem q5DqT11 : dqTerm 5 q5D 11 = q5DqTab.getD 11 zero := by decide +kernel
private theorem q5DqT12 : dqTerm 5 q5D 12 = q5DqTab.getD 12 zero := by decide +kernel
private theorem q5DqT13 : dqTerm 5 q5D 13 = q5DqTab.getD 13 zero := by decide +kernel
private theorem q5DqT14 : dqTerm 5 q5D 14 = q5DqTab.getD 14 zero := by decide +kernel
private theorem q5DqT15 : dqTerm 5 q5D 15 = q5DqTab.getD 15 zero := by decide +kernel
private theorem q5DqT16 : dqTerm 5 q5D 16 = q5DqTab.getD 16 zero := by decide +kernel
private theorem q5DqT17 : dqTerm 5 q5D 17 = q5DqTab.getD 17 zero := by decide +kernel
private theorem q5DqT18 : dqTerm 5 q5D 18 = q5DqTab.getD 18 zero := by decide +kernel
private theorem q5DqT19 : dqTerm 5 q5D 19 = q5DqTab.getD 19 zero := by decide +kernel
private theorem q5DqT20 : dqTerm 5 q5D 20 = q5DqTab.getD 20 zero := by decide +kernel
private theorem q5DqT21 : dqTerm 5 q5D 21 = q5DqTab.getD 21 zero := by decide +kernel
private theorem q5DqT22 : dqTerm 5 q5D 22 = q5DqTab.getD 22 zero := by decide +kernel
private theorem q5DqT23 : dqTerm 5 q5D 23 = q5DqTab.getD 23 zero := by decide +kernel
private theorem q5DqT24 : dqTerm 5 q5D 24 = q5DqTab.getD 24 zero := by decide +kernel
private theorem q5DqT25 : dqTerm 5 q5D 25 = q5DqTab.getD 25 zero := by decide +kernel
private theorem q5DqT26 : dqTerm 5 q5D 26 = q5DqTab.getD 26 zero := by decide +kernel
private theorem q5DqT27 : dqTerm 5 q5D 27 = q5DqTab.getD 27 zero := by decide +kernel
private theorem q5DqT28 : dqTerm 5 q5D 28 = q5DqTab.getD 28 zero := by decide +kernel
private theorem q5DqT29 : dqTerm 5 q5D 29 = q5DqTab.getD 29 zero := by decide +kernel
private theorem q5DqT30 : dqTerm 5 q5D 30 = q5DqTab.getD 30 zero := by decide +kernel
private theorem q5DqT31 : dqTerm 5 q5D 31 = q5DqTab.getD 31 zero := by decide +kernel
private theorem q5DqT32 : dqTerm 5 q5D 32 = q5DqTab.getD 32 zero := by decide +kernel
private theorem q5DqT33 : dqTerm 5 q5D 33 = q5DqTab.getD 33 zero := by decide +kernel
private theorem q5DqT34 : dqTerm 5 q5D 34 = q5DqTab.getD 34 zero := by decide +kernel
private theorem q5DqT35 : dqTerm 5 q5D 35 = q5DqTab.getD 35 zero := by decide +kernel
private theorem q5DqT36 : dqTerm 5 q5D 36 = q5DqTab.getD 36 zero := by decide +kernel
private theorem q5DqT37 : dqTerm 5 q5D 37 = q5DqTab.getD 37 zero := by decide +kernel
private theorem q5DqT38 : dqTerm 5 q5D 38 = q5DqTab.getD 38 zero := by decide +kernel
private theorem q5DqT39 : dqTerm 5 q5D 39 = q5DqTab.getD 39 zero := by decide +kernel
private theorem q5DqT40 : dqTerm 5 q5D 40 = q5DqTab.getD 40 zero := by decide +kernel
private theorem q5DqT41 : dqTerm 5 q5D 41 = q5DqTab.getD 41 zero := by decide +kernel
private theorem q5DqT42 : dqTerm 5 q5D 42 = q5DqTab.getD 42 zero := by decide +kernel
private theorem q5DqT43 : dqTerm 5 q5D 43 = q5DqTab.getD 43 zero := by decide +kernel
private theorem q5DqT44 : dqTerm 5 q5D 44 = q5DqTab.getD 44 zero := by decide +kernel
private theorem q5DqT45 : dqTerm 5 q5D 45 = q5DqTab.getD 45 zero := by decide +kernel
private theorem q5DqT46 : dqTerm 5 q5D 46 = q5DqTab.getD 46 zero := by decide +kernel
private theorem q5DqT47 : dqTerm 5 q5D 47 = q5DqTab.getD 47 zero := by decide +kernel
private theorem q5DqT48 : dqTerm 5 q5D 48 = q5DqTab.getD 48 zero := by decide +kernel
private theorem q5DqT49 : dqTerm 5 q5D 49 = q5DqTab.getD 49 zero := by decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q5E_dq_0_1 :
    energyShardOK q5D 5 vLogRE .dq 0 1 (-38663558699897852709) = true :=
  energyShardOK_dq_of_tab q5D 5 vLogRE 0 1 _ q5DqTab
    (fun i hi => match i, hi with
    | 0, _ => q5DqT00
    | 1, _ => q5DqT01
    | 2, _ => q5DqT02
    | 3, _ => q5DqT03
    | 4, _ => q5DqT04
    | 5, _ => q5DqT05
    | 6, _ => q5DqT06
    | 7, _ => q5DqT07
    | 8, _ => q5DqT08
    | 9, _ => q5DqT09
    | 10, _ => q5DqT10
    | 11, _ => q5DqT11
    | 12, _ => q5DqT12
    | 13, _ => q5DqT13
    | 14, _ => q5DqT14
    | 15, _ => q5DqT15
    | 16, _ => q5DqT16
    | 17, _ => q5DqT17
    | 18, _ => q5DqT18
    | 19, _ => q5DqT19
    | 20, _ => q5DqT20
    | 21, _ => q5DqT21
    | 22, _ => q5DqT22
    | 23, _ => q5DqT23
    | 24, _ => q5DqT24
    | 25, _ => q5DqT25
    | 26, _ => q5DqT26
    | 27, _ => q5DqT27
    | 28, _ => q5DqT28
    | 29, _ => q5DqT29
    | 30, _ => q5DqT30
    | 31, _ => q5DqT31
    | 32, _ => q5DqT32
    | 33, _ => q5DqT33
    | 34, _ => q5DqT34
    | 35, _ => q5DqT35
    | 36, _ => q5DqT36
    | 37, _ => q5DqT37
    | 38, _ => q5DqT38
    | 39, _ => q5DqT39
    | 40, _ => q5DqT40
    | 41, _ => q5DqT41
    | 42, _ => q5DqT42
    | 43, _ => q5DqT43
    | 44, _ => q5DqT44
    | 45, _ => q5DqT45
    | 46, _ => q5DqT46
    | 47, _ => q5DqT47
    | 48, _ => q5DqT48
    | 49, _ => q5DqT49
    | _ + 50, h => absurd h (by omega))
    (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
