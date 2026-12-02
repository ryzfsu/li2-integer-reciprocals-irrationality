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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitDq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 1408 transcendental evaluations (energy mode). -/
theorem q3E_pp_10_21 :
    energyShardOK q3D 3 vLogRE .pp 10 21 (-361576179906989236) = true := by
  decide +kernel

/-- 1398 transcendental evaluations (energy mode). -/
theorem q3E_pp_21_33 :
    energyShardOK q3D 3 vLogRE .pp 21 33 (-411675747315085978) = true := by
  decide +kernel

/-- 1449 transcendental evaluations (energy mode). -/
theorem q3E_pp_33_47 :
    energyShardOK q3D 3 vLogRE .pp 33 47 (-423233599707317869) = true := by
  decide +kernel

/-- 1496 transcendental evaluations (energy mode). -/
theorem q3E_pp_47_64 :
    energyShardOK q3D 3 vLogRE .pp 47 64 (-383304215215984894) = true := by
  decide +kernel

/-- 1449 transcendental evaluations (energy mode). -/
theorem q3E_pp_64_85 :
    energyShardOK q3D 3 vLogRE .pp 64 85 (-428103208573222284) = true := by
  decide +kernel

/-- 1480 transcendental evaluations (energy mode). -/
theorem q3E_pp_85_122 :
    energyShardOK q3D 3 vLogRE .pp 85 122 (-1261227154343536876) = true := by
  decide +kernel

/-- 231 transcendental evaluations (energy mode). -/
theorem q3E_pp_122_143 :
    energyShardOK q3D 3 vLogRE .pp 122 143 (-276634794603940973) = true := by
  decide +kernel

/-- Series terms of `D_q` (q = 3), each checked once. -/
def q3DqTab : List IV := [
  (2717999741140768815, 2717999741140768836),
  (-263463038097603757, -263463038097603754),
  (41048849194445193, 41048849194445195),
  (-7892248075221577, -7892248075221576),
  (1709161100197041, 1709161100197042),
  (-399609611866393, -399609611866392),
  (98561649070685, 98561649070686),
  (-25287677092136, -25287677092135),
  (6687577655528, 6687577655529),
  (-1811571212194, -1811571212193),
  (500389027329, 500389027330),
  (-140465899532, -140465899531),
  (39970107479, 39970107480),
  (-11506299164, -11506299163),
  (3345676665, 3345676666),
  (-981350728, -981350727),
  (290068633, 290068634),
  (-86324745, -86324744),
  (25847021, 25847022),
  (-7781396, -7781395),
  (2354216, 2354217),
  (-715451, -715450),
  (218315, 218316),
  (-66868, -66867),
  (20550, 20551),
  (-6337, -6336),
  (1959, 1960),
  (-608, -607),
  (188, 189),
  (-59, -58),
  (18, 19),
  (-6, -5),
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
  (-1, 0)]

private theorem q3DqT00 : dqTerm 3 q3D 0 = q3DqTab.getD 0 zero := by decide +kernel
private theorem q3DqT01 : dqTerm 3 q3D 1 = q3DqTab.getD 1 zero := by decide +kernel
private theorem q3DqT02 : dqTerm 3 q3D 2 = q3DqTab.getD 2 zero := by decide +kernel
private theorem q3DqT03 : dqTerm 3 q3D 3 = q3DqTab.getD 3 zero := by decide +kernel
private theorem q3DqT04 : dqTerm 3 q3D 4 = q3DqTab.getD 4 zero := by decide +kernel
private theorem q3DqT05 : dqTerm 3 q3D 5 = q3DqTab.getD 5 zero := by decide +kernel
private theorem q3DqT06 : dqTerm 3 q3D 6 = q3DqTab.getD 6 zero := by decide +kernel
private theorem q3DqT07 : dqTerm 3 q3D 7 = q3DqTab.getD 7 zero := by decide +kernel
private theorem q3DqT08 : dqTerm 3 q3D 8 = q3DqTab.getD 8 zero := by decide +kernel
private theorem q3DqT09 : dqTerm 3 q3D 9 = q3DqTab.getD 9 zero := by decide +kernel
private theorem q3DqT10 : dqTerm 3 q3D 10 = q3DqTab.getD 10 zero := by decide +kernel
private theorem q3DqT11 : dqTerm 3 q3D 11 = q3DqTab.getD 11 zero := by decide +kernel
private theorem q3DqT12 : dqTerm 3 q3D 12 = q3DqTab.getD 12 zero := by decide +kernel
private theorem q3DqT13 : dqTerm 3 q3D 13 = q3DqTab.getD 13 zero := by decide +kernel
private theorem q3DqT14 : dqTerm 3 q3D 14 = q3DqTab.getD 14 zero := by decide +kernel
private theorem q3DqT15 : dqTerm 3 q3D 15 = q3DqTab.getD 15 zero := by decide +kernel
private theorem q3DqT16 : dqTerm 3 q3D 16 = q3DqTab.getD 16 zero := by decide +kernel
private theorem q3DqT17 : dqTerm 3 q3D 17 = q3DqTab.getD 17 zero := by decide +kernel
private theorem q3DqT18 : dqTerm 3 q3D 18 = q3DqTab.getD 18 zero := by decide +kernel
private theorem q3DqT19 : dqTerm 3 q3D 19 = q3DqTab.getD 19 zero := by decide +kernel
private theorem q3DqT20 : dqTerm 3 q3D 20 = q3DqTab.getD 20 zero := by decide +kernel
private theorem q3DqT21 : dqTerm 3 q3D 21 = q3DqTab.getD 21 zero := by decide +kernel
private theorem q3DqT22 : dqTerm 3 q3D 22 = q3DqTab.getD 22 zero := by decide +kernel
private theorem q3DqT23 : dqTerm 3 q3D 23 = q3DqTab.getD 23 zero := by decide +kernel
private theorem q3DqT24 : dqTerm 3 q3D 24 = q3DqTab.getD 24 zero := by decide +kernel
private theorem q3DqT25 : dqTerm 3 q3D 25 = q3DqTab.getD 25 zero := by decide +kernel
private theorem q3DqT26 : dqTerm 3 q3D 26 = q3DqTab.getD 26 zero := by decide +kernel
private theorem q3DqT27 : dqTerm 3 q3D 27 = q3DqTab.getD 27 zero := by decide +kernel
private theorem q3DqT28 : dqTerm 3 q3D 28 = q3DqTab.getD 28 zero := by decide +kernel
private theorem q3DqT29 : dqTerm 3 q3D 29 = q3DqTab.getD 29 zero := by decide +kernel
private theorem q3DqT30 : dqTerm 3 q3D 30 = q3DqTab.getD 30 zero := by decide +kernel
private theorem q3DqT31 : dqTerm 3 q3D 31 = q3DqTab.getD 31 zero := by decide +kernel
private theorem q3DqT32 : dqTerm 3 q3D 32 = q3DqTab.getD 32 zero := by decide +kernel
private theorem q3DqT33 : dqTerm 3 q3D 33 = q3DqTab.getD 33 zero := by decide +kernel
private theorem q3DqT34 : dqTerm 3 q3D 34 = q3DqTab.getD 34 zero := by decide +kernel
private theorem q3DqT35 : dqTerm 3 q3D 35 = q3DqTab.getD 35 zero := by decide +kernel
private theorem q3DqT36 : dqTerm 3 q3D 36 = q3DqTab.getD 36 zero := by decide +kernel
private theorem q3DqT37 : dqTerm 3 q3D 37 = q3DqTab.getD 37 zero := by decide +kernel
private theorem q3DqT38 : dqTerm 3 q3D 38 = q3DqTab.getD 38 zero := by decide +kernel
private theorem q3DqT39 : dqTerm 3 q3D 39 = q3DqTab.getD 39 zero := by decide +kernel
private theorem q3DqT40 : dqTerm 3 q3D 40 = q3DqTab.getD 40 zero := by decide +kernel
private theorem q3DqT41 : dqTerm 3 q3D 41 = q3DqTab.getD 41 zero := by decide +kernel
private theorem q3DqT42 : dqTerm 3 q3D 42 = q3DqTab.getD 42 zero := by decide +kernel
private theorem q3DqT43 : dqTerm 3 q3D 43 = q3DqTab.getD 43 zero := by decide +kernel
private theorem q3DqT44 : dqTerm 3 q3D 44 = q3DqTab.getD 44 zero := by decide +kernel
private theorem q3DqT45 : dqTerm 3 q3D 45 = q3DqTab.getD 45 zero := by decide +kernel
private theorem q3DqT46 : dqTerm 3 q3D 46 = q3DqTab.getD 46 zero := by decide +kernel
private theorem q3DqT47 : dqTerm 3 q3D 47 = q3DqTab.getD 47 zero := by decide +kernel
private theorem q3DqT48 : dqTerm 3 q3D 48 = q3DqTab.getD 48 zero := by decide +kernel
private theorem q3DqT49 : dqTerm 3 q3D 49 = q3DqTab.getD 49 zero := by decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q3E_dq_0_1 :
    energyShardOK q3D 3 vLogRE .dq 0 1 (-27821356053220193299) = true :=
  energyShardOK_dq_of_tab q3D 3 vLogRE 0 1 _ q3DqTab
    (fun i hi => match i, hi with
    | 0, _ => q3DqT00
    | 1, _ => q3DqT01
    | 2, _ => q3DqT02
    | 3, _ => q3DqT03
    | 4, _ => q3DqT04
    | 5, _ => q3DqT05
    | 6, _ => q3DqT06
    | 7, _ => q3DqT07
    | 8, _ => q3DqT08
    | 9, _ => q3DqT09
    | 10, _ => q3DqT10
    | 11, _ => q3DqT11
    | 12, _ => q3DqT12
    | 13, _ => q3DqT13
    | 14, _ => q3DqT14
    | 15, _ => q3DqT15
    | 16, _ => q3DqT16
    | 17, _ => q3DqT17
    | 18, _ => q3DqT18
    | 19, _ => q3DqT19
    | 20, _ => q3DqT20
    | 21, _ => q3DqT21
    | 22, _ => q3DqT22
    | 23, _ => q3DqT23
    | 24, _ => q3DqT24
    | 25, _ => q3DqT25
    | 26, _ => q3DqT26
    | 27, _ => q3DqT27
    | 28, _ => q3DqT28
    | 29, _ => q3DqT29
    | 30, _ => q3DqT30
    | 31, _ => q3DqT31
    | 32, _ => q3DqT32
    | 33, _ => q3DqT33
    | 34, _ => q3DqT34
    | 35, _ => q3DqT35
    | 36, _ => q3DqT36
    | 37, _ => q3DqT37
    | 38, _ => q3DqT38
    | 39, _ => q3DqT39
    | 40, _ => q3DqT40
    | 41, _ => q3DqT41
    | 42, _ => q3DqT42
    | 43, _ => q3DqT43
    | 44, _ => q3DqT44
    | 45, _ => q3DqT45
    | 46, _ => q3DqT46
    | 47, _ => q3DqT47
    | 48, _ => q3DqT48
    | 49, _ => q3DqT49
    | _ + 50, h => absurd h (by omega))
    (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
