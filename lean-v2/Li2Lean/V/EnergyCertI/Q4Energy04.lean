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
public import Li2Lean.V.EnergyCertI.NKitDq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 1494 transcendental evaluations (energy mode). -/
theorem q4E_pp_11_23 :
    energyShardOK q4D 4 vLogRE .pp 11 23 (-330830236345649667) = true := by
  decide +kernel

/-- 1456 transcendental evaluations (energy mode). -/
theorem q4E_pp_23_36 :
    energyShardOK q4D 4 vLogRE .pp 23 36 (-367853811774668149) = true := by
  decide +kernel

/-- 1470 transcendental evaluations (energy mode). -/
theorem q4E_pp_36_51 :
    energyShardOK q4D 4 vLogRE .pp 36 51 (-363758002133605074) = true := by
  decide +kernel

/-- 1467 transcendental evaluations (energy mode). -/
theorem q4E_pp_51_69 :
    energyShardOK q4D 4 vLogRE .pp 51 69 (-324359677324752997) = true := by
  decide +kernel

/-- 1500 transcendental evaluations (energy mode). -/
theorem q4E_pp_69_94 :
    energyShardOK q4D 4 vLogRE .pp 69 94 (-561068674222255714) = true := by
  decide +kernel

/-- 1128 transcendental evaluations (energy mode). -/
theorem q4E_pp_94_141 :
    energyShardOK q4D 4 vLogRE .pp 94 141 (-948461765281838535) = true := by
  decide +kernel

/-- Series terms of `D_q` (q = 4), each checked once. -/
def q4DqTab : List IV := [
  (2046184018921039592, 2046184018921039608),
  (-148903719273759270, -148903719273759267),
  (17406234685620574, 17406234685620575),
  (-2510408934302855, -2510408934302854),
  (407789914494700, 407789914494701),
  (-71512880080998, -71512880080997),
  (13229473160093, 13229473160094),
  (-2545799816546, -2545799816545),
  (504964792029, 504964792030),
  (-102593985988, -102593985987),
  (21254283859, 21254283860),
  (-4474868207, -4474868206),
  (955023532, 955023533),
  (-206197235, -206197234),
  (44967499, 44967500),
  (-9892498, -9892497),
  (2193051, 2193052),
  (-489497, -489496),
  (109923, 109924),
  (-24821, -24820),
  (5631, 5632),
  (-1284, -1283),
  (293, 294),
  (-68, -67),
  (15, 16),
  (-4, -3),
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

private theorem q4DqT00 : dqTerm 4 q4D 0 = q4DqTab.getD 0 zero := by decide +kernel
private theorem q4DqT01 : dqTerm 4 q4D 1 = q4DqTab.getD 1 zero := by decide +kernel
private theorem q4DqT02 : dqTerm 4 q4D 2 = q4DqTab.getD 2 zero := by decide +kernel
private theorem q4DqT03 : dqTerm 4 q4D 3 = q4DqTab.getD 3 zero := by decide +kernel
private theorem q4DqT04 : dqTerm 4 q4D 4 = q4DqTab.getD 4 zero := by decide +kernel
private theorem q4DqT05 : dqTerm 4 q4D 5 = q4DqTab.getD 5 zero := by decide +kernel
private theorem q4DqT06 : dqTerm 4 q4D 6 = q4DqTab.getD 6 zero := by decide +kernel
private theorem q4DqT07 : dqTerm 4 q4D 7 = q4DqTab.getD 7 zero := by decide +kernel
private theorem q4DqT08 : dqTerm 4 q4D 8 = q4DqTab.getD 8 zero := by decide +kernel
private theorem q4DqT09 : dqTerm 4 q4D 9 = q4DqTab.getD 9 zero := by decide +kernel
private theorem q4DqT10 : dqTerm 4 q4D 10 = q4DqTab.getD 10 zero := by decide +kernel
private theorem q4DqT11 : dqTerm 4 q4D 11 = q4DqTab.getD 11 zero := by decide +kernel
private theorem q4DqT12 : dqTerm 4 q4D 12 = q4DqTab.getD 12 zero := by decide +kernel
private theorem q4DqT13 : dqTerm 4 q4D 13 = q4DqTab.getD 13 zero := by decide +kernel
private theorem q4DqT14 : dqTerm 4 q4D 14 = q4DqTab.getD 14 zero := by decide +kernel
private theorem q4DqT15 : dqTerm 4 q4D 15 = q4DqTab.getD 15 zero := by decide +kernel
private theorem q4DqT16 : dqTerm 4 q4D 16 = q4DqTab.getD 16 zero := by decide +kernel
private theorem q4DqT17 : dqTerm 4 q4D 17 = q4DqTab.getD 17 zero := by decide +kernel
private theorem q4DqT18 : dqTerm 4 q4D 18 = q4DqTab.getD 18 zero := by decide +kernel
private theorem q4DqT19 : dqTerm 4 q4D 19 = q4DqTab.getD 19 zero := by decide +kernel
private theorem q4DqT20 : dqTerm 4 q4D 20 = q4DqTab.getD 20 zero := by decide +kernel
private theorem q4DqT21 : dqTerm 4 q4D 21 = q4DqTab.getD 21 zero := by decide +kernel
private theorem q4DqT22 : dqTerm 4 q4D 22 = q4DqTab.getD 22 zero := by decide +kernel
private theorem q4DqT23 : dqTerm 4 q4D 23 = q4DqTab.getD 23 zero := by decide +kernel
private theorem q4DqT24 : dqTerm 4 q4D 24 = q4DqTab.getD 24 zero := by decide +kernel
private theorem q4DqT25 : dqTerm 4 q4D 25 = q4DqTab.getD 25 zero := by decide +kernel
private theorem q4DqT26 : dqTerm 4 q4D 26 = q4DqTab.getD 26 zero := by decide +kernel
private theorem q4DqT27 : dqTerm 4 q4D 27 = q4DqTab.getD 27 zero := by decide +kernel
private theorem q4DqT28 : dqTerm 4 q4D 28 = q4DqTab.getD 28 zero := by decide +kernel
private theorem q4DqT29 : dqTerm 4 q4D 29 = q4DqTab.getD 29 zero := by decide +kernel
private theorem q4DqT30 : dqTerm 4 q4D 30 = q4DqTab.getD 30 zero := by decide +kernel
private theorem q4DqT31 : dqTerm 4 q4D 31 = q4DqTab.getD 31 zero := by decide +kernel
private theorem q4DqT32 : dqTerm 4 q4D 32 = q4DqTab.getD 32 zero := by decide +kernel
private theorem q4DqT33 : dqTerm 4 q4D 33 = q4DqTab.getD 33 zero := by decide +kernel
private theorem q4DqT34 : dqTerm 4 q4D 34 = q4DqTab.getD 34 zero := by decide +kernel
private theorem q4DqT35 : dqTerm 4 q4D 35 = q4DqTab.getD 35 zero := by decide +kernel
private theorem q4DqT36 : dqTerm 4 q4D 36 = q4DqTab.getD 36 zero := by decide +kernel
private theorem q4DqT37 : dqTerm 4 q4D 37 = q4DqTab.getD 37 zero := by decide +kernel
private theorem q4DqT38 : dqTerm 4 q4D 38 = q4DqTab.getD 38 zero := by decide +kernel
private theorem q4DqT39 : dqTerm 4 q4D 39 = q4DqTab.getD 39 zero := by decide +kernel
private theorem q4DqT40 : dqTerm 4 q4D 40 = q4DqTab.getD 40 zero := by decide +kernel
private theorem q4DqT41 : dqTerm 4 q4D 41 = q4DqTab.getD 41 zero := by decide +kernel
private theorem q4DqT42 : dqTerm 4 q4D 42 = q4DqTab.getD 42 zero := by decide +kernel
private theorem q4DqT43 : dqTerm 4 q4D 43 = q4DqTab.getD 43 zero := by decide +kernel
private theorem q4DqT44 : dqTerm 4 q4D 44 = q4DqTab.getD 44 zero := by decide +kernel
private theorem q4DqT45 : dqTerm 4 q4D 45 = q4DqTab.getD 45 zero := by decide +kernel
private theorem q4DqT46 : dqTerm 4 q4D 46 = q4DqTab.getD 46 zero := by decide +kernel
private theorem q4DqT47 : dqTerm 4 q4D 47 = q4DqTab.getD 47 zero := by decide +kernel
private theorem q4DqT48 : dqTerm 4 q4D 48 = q4DqTab.getD 48 zero := by decide +kernel
private theorem q4DqT49 : dqTerm 4 q4D 49 = q4DqTab.getD 49 zero := by decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q4E_dq_0_1 :
    energyShardOK q4D 4 vLogRE .dq 0 1 (-33878295119048910726) = true :=
  energyShardOK_dq_of_tab q4D 4 vLogRE 0 1 _ q4DqTab
    (fun i hi => match i, hi with
    | 0, _ => q4DqT00
    | 1, _ => q4DqT01
    | 2, _ => q4DqT02
    | 3, _ => q4DqT03
    | 4, _ => q4DqT04
    | 5, _ => q4DqT05
    | 6, _ => q4DqT06
    | 7, _ => q4DqT07
    | 8, _ => q4DqT08
    | 9, _ => q4DqT09
    | 10, _ => q4DqT10
    | 11, _ => q4DqT11
    | 12, _ => q4DqT12
    | 13, _ => q4DqT13
    | 14, _ => q4DqT14
    | 15, _ => q4DqT15
    | 16, _ => q4DqT16
    | 17, _ => q4DqT17
    | 18, _ => q4DqT18
    | 19, _ => q4DqT19
    | 20, _ => q4DqT20
    | 21, _ => q4DqT21
    | 22, _ => q4DqT22
    | 23, _ => q4DqT23
    | 24, _ => q4DqT24
    | 25, _ => q4DqT25
    | 26, _ => q4DqT26
    | 27, _ => q4DqT27
    | 28, _ => q4DqT28
    | 29, _ => q4DqT29
    | 30, _ => q4DqT30
    | 31, _ => q4DqT31
    | 32, _ => q4DqT32
    | 33, _ => q4DqT33
    | 34, _ => q4DqT34
    | 35, _ => q4DqT35
    | 36, _ => q4DqT36
    | 37, _ => q4DqT37
    | 38, _ => q4DqT38
    | 39, _ => q4DqT39
    | 40, _ => q4DqT40
    | 41, _ => q4DqT41
    | 42, _ => q4DqT42
    | 43, _ => q4DqT43
    | 44, _ => q4DqT44
    | 45, _ => q4DqT45
    | 46, _ => q4DqT46
    | 47, _ => q4DqT47
    | 48, _ => q4DqT48
    | 49, _ => q4DqT49
    | _ + 50, h => absurd h (by omega))
    (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
