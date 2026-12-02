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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitDq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 1428 transcendental evaluations (energy mode). -/
theorem q7E_pp_39_56 :
    energyShardOK q7D 7 vLogRE .pp 39 56 (-289124629846960900) = true := by
  decide +kernel

/-- 1472 transcendental evaluations (energy mode). -/
theorem q7E_pp_56_79 :
    energyShardOK q7D 7 vLogRE .pp 56 79 (-351471461357053725) = true := by
  decide +kernel

/-- 1378 transcendental evaluations (energy mode). -/
theorem q7E_pp_79_131 :
    energyShardOK q7D 7 vLogRE .pp 79 131 (-773854327265080624) = true := by
  decide +kernel

/-- Series terms of `D_q` (q = 7), each checked once. -/
def q7DqTab : List IV := [
  (1172729521569480246, 1172729521569480255),
  (-48798523211825454, -48798523211825453),
  (3260188825842224, 3260188825842225),
  (-268703580738150, -268703580738149),
  (24942788397018, 24942788397019),
  (-2499588072489, -2499588072488),
  (264241103609, 264241103610),
  (-29057234990, -29057234989),
  (3293534019, 3293534020),
  (-382378058, -382378057),
  (45267516, 45267517),
  (-5446141, -5446140),
  (664187, 664188),
  (-81946, -81945),
  (10211, 10212),
  (-1284, -1283),
  (162, 163),
  (-21, -20),
  (2, 3),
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
  (-1, 0),
  (0, 1),
  (-1, 0),
  (0, 1),
  (-1, 0)]

private theorem q7DqT00 : dqTerm 7 q7D 0 = q7DqTab.getD 0 zero := by decide +kernel
private theorem q7DqT01 : dqTerm 7 q7D 1 = q7DqTab.getD 1 zero := by decide +kernel
private theorem q7DqT02 : dqTerm 7 q7D 2 = q7DqTab.getD 2 zero := by decide +kernel
private theorem q7DqT03 : dqTerm 7 q7D 3 = q7DqTab.getD 3 zero := by decide +kernel
private theorem q7DqT04 : dqTerm 7 q7D 4 = q7DqTab.getD 4 zero := by decide +kernel
private theorem q7DqT05 : dqTerm 7 q7D 5 = q7DqTab.getD 5 zero := by decide +kernel
private theorem q7DqT06 : dqTerm 7 q7D 6 = q7DqTab.getD 6 zero := by decide +kernel
private theorem q7DqT07 : dqTerm 7 q7D 7 = q7DqTab.getD 7 zero := by decide +kernel
private theorem q7DqT08 : dqTerm 7 q7D 8 = q7DqTab.getD 8 zero := by decide +kernel
private theorem q7DqT09 : dqTerm 7 q7D 9 = q7DqTab.getD 9 zero := by decide +kernel
private theorem q7DqT10 : dqTerm 7 q7D 10 = q7DqTab.getD 10 zero := by decide +kernel
private theorem q7DqT11 : dqTerm 7 q7D 11 = q7DqTab.getD 11 zero := by decide +kernel
private theorem q7DqT12 : dqTerm 7 q7D 12 = q7DqTab.getD 12 zero := by decide +kernel
private theorem q7DqT13 : dqTerm 7 q7D 13 = q7DqTab.getD 13 zero := by decide +kernel
private theorem q7DqT14 : dqTerm 7 q7D 14 = q7DqTab.getD 14 zero := by decide +kernel
private theorem q7DqT15 : dqTerm 7 q7D 15 = q7DqTab.getD 15 zero := by decide +kernel
private theorem q7DqT16 : dqTerm 7 q7D 16 = q7DqTab.getD 16 zero := by decide +kernel
private theorem q7DqT17 : dqTerm 7 q7D 17 = q7DqTab.getD 17 zero := by decide +kernel
private theorem q7DqT18 : dqTerm 7 q7D 18 = q7DqTab.getD 18 zero := by decide +kernel
private theorem q7DqT19 : dqTerm 7 q7D 19 = q7DqTab.getD 19 zero := by decide +kernel
private theorem q7DqT20 : dqTerm 7 q7D 20 = q7DqTab.getD 20 zero := by decide +kernel
private theorem q7DqT21 : dqTerm 7 q7D 21 = q7DqTab.getD 21 zero := by decide +kernel
private theorem q7DqT22 : dqTerm 7 q7D 22 = q7DqTab.getD 22 zero := by decide +kernel
private theorem q7DqT23 : dqTerm 7 q7D 23 = q7DqTab.getD 23 zero := by decide +kernel
private theorem q7DqT24 : dqTerm 7 q7D 24 = q7DqTab.getD 24 zero := by decide +kernel
private theorem q7DqT25 : dqTerm 7 q7D 25 = q7DqTab.getD 25 zero := by decide +kernel
private theorem q7DqT26 : dqTerm 7 q7D 26 = q7DqTab.getD 26 zero := by decide +kernel
private theorem q7DqT27 : dqTerm 7 q7D 27 = q7DqTab.getD 27 zero := by decide +kernel
private theorem q7DqT28 : dqTerm 7 q7D 28 = q7DqTab.getD 28 zero := by decide +kernel
private theorem q7DqT29 : dqTerm 7 q7D 29 = q7DqTab.getD 29 zero := by decide +kernel
private theorem q7DqT30 : dqTerm 7 q7D 30 = q7DqTab.getD 30 zero := by decide +kernel
private theorem q7DqT31 : dqTerm 7 q7D 31 = q7DqTab.getD 31 zero := by decide +kernel
private theorem q7DqT32 : dqTerm 7 q7D 32 = q7DqTab.getD 32 zero := by decide +kernel
private theorem q7DqT33 : dqTerm 7 q7D 33 = q7DqTab.getD 33 zero := by decide +kernel
private theorem q7DqT34 : dqTerm 7 q7D 34 = q7DqTab.getD 34 zero := by decide +kernel
private theorem q7DqT35 : dqTerm 7 q7D 35 = q7DqTab.getD 35 zero := by decide +kernel
private theorem q7DqT36 : dqTerm 7 q7D 36 = q7DqTab.getD 36 zero := by decide +kernel
private theorem q7DqT37 : dqTerm 7 q7D 37 = q7DqTab.getD 37 zero := by decide +kernel
private theorem q7DqT38 : dqTerm 7 q7D 38 = q7DqTab.getD 38 zero := by decide +kernel
private theorem q7DqT39 : dqTerm 7 q7D 39 = q7DqTab.getD 39 zero := by decide +kernel
private theorem q7DqT40 : dqTerm 7 q7D 40 = q7DqTab.getD 40 zero := by decide +kernel
private theorem q7DqT41 : dqTerm 7 q7D 41 = q7DqTab.getD 41 zero := by decide +kernel
private theorem q7DqT42 : dqTerm 7 q7D 42 = q7DqTab.getD 42 zero := by decide +kernel
private theorem q7DqT43 : dqTerm 7 q7D 43 = q7DqTab.getD 43 zero := by decide +kernel
private theorem q7DqT44 : dqTerm 7 q7D 44 = q7DqTab.getD 44 zero := by decide +kernel
private theorem q7DqT45 : dqTerm 7 q7D 45 = q7DqTab.getD 45 zero := by decide +kernel
private theorem q7DqT46 : dqTerm 7 q7D 46 = q7DqTab.getD 46 zero := by decide +kernel
private theorem q7DqT47 : dqTerm 7 q7D 47 = q7DqTab.getD 47 zero := by decide +kernel
private theorem q7DqT48 : dqTerm 7 q7D 48 = q7DqTab.getD 48 zero := by decide +kernel
private theorem q7DqT49 : dqTerm 7 q7D 49 = q7DqTab.getD 49 zero := by decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q7E_dq_0_1 :
    energyShardOK q7D 7 vLogRE .dq 0 1 (-45996578302510234394) = true :=
  energyShardOK_dq_of_tab q7D 7 vLogRE 0 1 _ q7DqTab
    (fun i hi => match i, hi with
    | 0, _ => q7DqT00
    | 1, _ => q7DqT01
    | 2, _ => q7DqT02
    | 3, _ => q7DqT03
    | 4, _ => q7DqT04
    | 5, _ => q7DqT05
    | 6, _ => q7DqT06
    | 7, _ => q7DqT07
    | 8, _ => q7DqT08
    | 9, _ => q7DqT09
    | 10, _ => q7DqT10
    | 11, _ => q7DqT11
    | 12, _ => q7DqT12
    | 13, _ => q7DqT13
    | 14, _ => q7DqT14
    | 15, _ => q7DqT15
    | 16, _ => q7DqT16
    | 17, _ => q7DqT17
    | 18, _ => q7DqT18
    | 19, _ => q7DqT19
    | 20, _ => q7DqT20
    | 21, _ => q7DqT21
    | 22, _ => q7DqT22
    | 23, _ => q7DqT23
    | 24, _ => q7DqT24
    | 25, _ => q7DqT25
    | 26, _ => q7DqT26
    | 27, _ => q7DqT27
    | 28, _ => q7DqT28
    | 29, _ => q7DqT29
    | 30, _ => q7DqT30
    | 31, _ => q7DqT31
    | 32, _ => q7DqT32
    | 33, _ => q7DqT33
    | 34, _ => q7DqT34
    | 35, _ => q7DqT35
    | 36, _ => q7DqT36
    | 37, _ => q7DqT37
    | 38, _ => q7DqT38
    | 39, _ => q7DqT39
    | 40, _ => q7DqT40
    | 41, _ => q7DqT41
    | 42, _ => q7DqT42
    | 43, _ => q7DqT43
    | 44, _ => q7DqT44
    | 45, _ => q7DqT45
    | 46, _ => q7DqT46
    | 47, _ => q7DqT47
    | 48, _ => q7DqT48
    | 49, _ => q7DqT49
    | _ + 50, h => absurd h (by omega))
    (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
