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
public import Li2Lean.V.EnergyCertI.NKitDq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 990 transcendental evaluations (energy mode). -/
theorem q2E_pp_105_149 :
    energyShardOK q2D 2 vLogRE .pp 105 149 (-1341488163676611499) = true := by
  decide +kernel

/-- Series terms of `D_q` (q = 2), each checked once. -/
def q2DqTab : List IV := [
  (4040233673411911685, 4040233673411911716),
  (-585999309391184655, -585999309391184648),
  (136824363746317804, 136824363746317807),
  (-39441119567055519, -39441119567055518),
  (12808494505177895, 12808494505177896),
  (-4491149488171362, -4491149488171360),
  (1661341383289185, 1661341383289186),
  (-639298360980739, -639298360980738),
  (253581134403920, 253581134403921),
  (-103030039130697, -103030039130696),
  (42685629159275, 42685629159276),
  (-17972734689579, -17972734689578),
  (7670982173901, 7670982173902),
  (-3312273245970, -3312273245969),
  (1444612225952, 1444612225953),
  (-635579720277, -635579720276),
  (281790526879, 281790526880),
  (-125788784746, -125788784745),
  (56493581378, 56493581379),
  (-25511085187, -25511085186),
  (11577145404, 11577145405),
  (-5277384503, -5277384502),
  (2415510275, 2415510276),
  (-1109741823, -1109741822),
  (511594895, 511594896),
  (-236594869, -236594868),
  (109737760, 109737761),
  (-51037161, -51037160),
  (23796560, 23796561),
  (-11121545, -11121544),
  (5209217, 5209218),
  (-2444983, -2444982),
  (1149794, 1149795),
  (-541697, -541696),
  (255644, 255645),
  (-120843, -120842),
  (57209, 57210),
  (-27124, -27123),
  (12877, 12878),
  (-6122, -6121),
  (2913, 2914),
  (-1389, -1388),
  (662, 663),
  (-317, -316),
  (151, 152),
  (-73, -72),
  (34, 35),
  (-17, -16),
  (7, 8),
  (-4, -3)]

private theorem q2DqT00 : dqTerm 2 q2D 0 = q2DqTab.getD 0 zero := by decide +kernel
private theorem q2DqT01 : dqTerm 2 q2D 1 = q2DqTab.getD 1 zero := by decide +kernel
private theorem q2DqT02 : dqTerm 2 q2D 2 = q2DqTab.getD 2 zero := by decide +kernel
private theorem q2DqT03 : dqTerm 2 q2D 3 = q2DqTab.getD 3 zero := by decide +kernel
private theorem q2DqT04 : dqTerm 2 q2D 4 = q2DqTab.getD 4 zero := by decide +kernel
private theorem q2DqT05 : dqTerm 2 q2D 5 = q2DqTab.getD 5 zero := by decide +kernel
private theorem q2DqT06 : dqTerm 2 q2D 6 = q2DqTab.getD 6 zero := by decide +kernel
private theorem q2DqT07 : dqTerm 2 q2D 7 = q2DqTab.getD 7 zero := by decide +kernel
private theorem q2DqT08 : dqTerm 2 q2D 8 = q2DqTab.getD 8 zero := by decide +kernel
private theorem q2DqT09 : dqTerm 2 q2D 9 = q2DqTab.getD 9 zero := by decide +kernel
private theorem q2DqT10 : dqTerm 2 q2D 10 = q2DqTab.getD 10 zero := by decide +kernel
private theorem q2DqT11 : dqTerm 2 q2D 11 = q2DqTab.getD 11 zero := by decide +kernel
private theorem q2DqT12 : dqTerm 2 q2D 12 = q2DqTab.getD 12 zero := by decide +kernel
private theorem q2DqT13 : dqTerm 2 q2D 13 = q2DqTab.getD 13 zero := by decide +kernel
private theorem q2DqT14 : dqTerm 2 q2D 14 = q2DqTab.getD 14 zero := by decide +kernel
private theorem q2DqT15 : dqTerm 2 q2D 15 = q2DqTab.getD 15 zero := by decide +kernel
private theorem q2DqT16 : dqTerm 2 q2D 16 = q2DqTab.getD 16 zero := by decide +kernel
private theorem q2DqT17 : dqTerm 2 q2D 17 = q2DqTab.getD 17 zero := by decide +kernel
private theorem q2DqT18 : dqTerm 2 q2D 18 = q2DqTab.getD 18 zero := by decide +kernel
private theorem q2DqT19 : dqTerm 2 q2D 19 = q2DqTab.getD 19 zero := by decide +kernel
private theorem q2DqT20 : dqTerm 2 q2D 20 = q2DqTab.getD 20 zero := by decide +kernel
private theorem q2DqT21 : dqTerm 2 q2D 21 = q2DqTab.getD 21 zero := by decide +kernel
private theorem q2DqT22 : dqTerm 2 q2D 22 = q2DqTab.getD 22 zero := by decide +kernel
private theorem q2DqT23 : dqTerm 2 q2D 23 = q2DqTab.getD 23 zero := by decide +kernel
private theorem q2DqT24 : dqTerm 2 q2D 24 = q2DqTab.getD 24 zero := by decide +kernel
private theorem q2DqT25 : dqTerm 2 q2D 25 = q2DqTab.getD 25 zero := by decide +kernel
private theorem q2DqT26 : dqTerm 2 q2D 26 = q2DqTab.getD 26 zero := by decide +kernel
private theorem q2DqT27 : dqTerm 2 q2D 27 = q2DqTab.getD 27 zero := by decide +kernel
private theorem q2DqT28 : dqTerm 2 q2D 28 = q2DqTab.getD 28 zero := by decide +kernel
private theorem q2DqT29 : dqTerm 2 q2D 29 = q2DqTab.getD 29 zero := by decide +kernel
private theorem q2DqT30 : dqTerm 2 q2D 30 = q2DqTab.getD 30 zero := by decide +kernel
private theorem q2DqT31 : dqTerm 2 q2D 31 = q2DqTab.getD 31 zero := by decide +kernel
private theorem q2DqT32 : dqTerm 2 q2D 32 = q2DqTab.getD 32 zero := by decide +kernel
private theorem q2DqT33 : dqTerm 2 q2D 33 = q2DqTab.getD 33 zero := by decide +kernel
private theorem q2DqT34 : dqTerm 2 q2D 34 = q2DqTab.getD 34 zero := by decide +kernel
private theorem q2DqT35 : dqTerm 2 q2D 35 = q2DqTab.getD 35 zero := by decide +kernel
private theorem q2DqT36 : dqTerm 2 q2D 36 = q2DqTab.getD 36 zero := by decide +kernel
private theorem q2DqT37 : dqTerm 2 q2D 37 = q2DqTab.getD 37 zero := by decide +kernel
private theorem q2DqT38 : dqTerm 2 q2D 38 = q2DqTab.getD 38 zero := by decide +kernel
private theorem q2DqT39 : dqTerm 2 q2D 39 = q2DqTab.getD 39 zero := by decide +kernel
private theorem q2DqT40 : dqTerm 2 q2D 40 = q2DqTab.getD 40 zero := by decide +kernel
private theorem q2DqT41 : dqTerm 2 q2D 41 = q2DqTab.getD 41 zero := by decide +kernel
private theorem q2DqT42 : dqTerm 2 q2D 42 = q2DqTab.getD 42 zero := by decide +kernel
private theorem q2DqT43 : dqTerm 2 q2D 43 = q2DqTab.getD 43 zero := by decide +kernel
private theorem q2DqT44 : dqTerm 2 q2D 44 = q2DqTab.getD 44 zero := by decide +kernel
private theorem q2DqT45 : dqTerm 2 q2D 45 = q2DqTab.getD 45 zero := by decide +kernel
private theorem q2DqT46 : dqTerm 2 q2D 46 = q2DqTab.getD 46 zero := by decide +kernel
private theorem q2DqT47 : dqTerm 2 q2D 47 = q2DqTab.getD 47 zero := by decide +kernel
private theorem q2DqT48 : dqTerm 2 q2D 48 = q2DqTab.getD 48 zero := by decide +kernel
private theorem q2DqT49 : dqTerm 2 q2D 49 = q2DqTab.getD 49 zero := by decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q2E_dq_0_1 :
    energyShardOK q2D 2 vLogRE .dq 0 1 (-19544023429413489940) = true :=
  energyShardOK_dq_of_tab q2D 2 vLogRE 0 1 _ q2DqTab
    (fun i hi => match i, hi with
    | 0, _ => q2DqT00
    | 1, _ => q2DqT01
    | 2, _ => q2DqT02
    | 3, _ => q2DqT03
    | 4, _ => q2DqT04
    | 5, _ => q2DqT05
    | 6, _ => q2DqT06
    | 7, _ => q2DqT07
    | 8, _ => q2DqT08
    | 9, _ => q2DqT09
    | 10, _ => q2DqT10
    | 11, _ => q2DqT11
    | 12, _ => q2DqT12
    | 13, _ => q2DqT13
    | 14, _ => q2DqT14
    | 15, _ => q2DqT15
    | 16, _ => q2DqT16
    | 17, _ => q2DqT17
    | 18, _ => q2DqT18
    | 19, _ => q2DqT19
    | 20, _ => q2DqT20
    | 21, _ => q2DqT21
    | 22, _ => q2DqT22
    | 23, _ => q2DqT23
    | 24, _ => q2DqT24
    | 25, _ => q2DqT25
    | 26, _ => q2DqT26
    | 27, _ => q2DqT27
    | 28, _ => q2DqT28
    | 29, _ => q2DqT29
    | 30, _ => q2DqT30
    | 31, _ => q2DqT31
    | 32, _ => q2DqT32
    | 33, _ => q2DqT33
    | 34, _ => q2DqT34
    | 35, _ => q2DqT35
    | 36, _ => q2DqT36
    | 37, _ => q2DqT37
    | 38, _ => q2DqT38
    | 39, _ => q2DqT39
    | 40, _ => q2DqT40
    | 41, _ => q2DqT41
    | 42, _ => q2DqT42
    | 43, _ => q2DqT43
    | 44, _ => q2DqT44
    | 45, _ => q2DqT45
    | 46, _ => q2DqT46
    | 47, _ => q2DqT47
    | 48, _ => q2DqT48
    | 49, _ => q2DqT49
    | _ + 50, h => absurd h (by omega))
    (by decide +kernel)

end Li2Lean.V.EnergyCertI

end
