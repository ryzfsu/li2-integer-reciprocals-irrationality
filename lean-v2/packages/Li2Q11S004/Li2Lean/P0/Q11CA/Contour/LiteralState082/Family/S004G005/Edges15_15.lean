/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
private theorem root158_natMulPowRatCast (m k : Nat) :
    (((m * 2 ^ k : Nat) : Int) : Rat) = (m : Rat) * (2 : Rat) ^ k := by
  norm_num [Int.ofNat_eq_coe, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G005082E2U : Rat := ((45939050856926778209 : Rat) / 216436121822655205000)
def q11EdgeS004G005082E2LogArgument : Rat := ((19348929683672537063387826111656677247681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082E2AtanArgument : Rat := ((45939050856926778209 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082E2U_exact : q11EdgeS004G005082X - 2 = q11EdgeS004G005082E2U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 1 - (2 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (45939050856926778209 : Int) * 216436121822655205000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082X - (2 : Rat)) = N3.frac (45939050856926778209) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082E2U = N3.frac (45939050856926778209) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45939050856926778209 : Int) * 216436121822655205000 = (45939050856926778209 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X - (2 : Rat)) = q11EdgeS004G005082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082E2LogArgument_exact : q11EdgeS004G005082E2U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082E2LogArgument := by
  have hBridge1 : q11EdgeS004G005082E2U = N3.frac (45939050856926778209) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45939050856926778209 : Int) * (45939050856926778209 : Int) * (46844594829631244658081196313592025000000 : Int) = (2110396393635304955287826111656677247681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082E2U * q11EdgeS004G005082E2U) = N3.frac (2110396393635304955287826111656677247681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2U ^ 2) = (q11EdgeS004G005082E2U * q11EdgeS004G005082E2U) := pow_two q11EdgeS004G005082E2U
  have hBridge8 : (q11EdgeS004G005082E2U ^ 2) = N3.frac (2110396393635304955287826111656677247681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2110396393635304955287826111656677247681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (19348929683672537063387826111656677247681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082E2U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (19348929683672537063387826111656677247681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082E2LogArgument = N3.frac (19348929683672537063387826111656677247681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19348929683672537063387826111656677247681 : Int) * 46844594829631244658081196313592025000000 = (19348929683672537063387826111656677247681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082E2U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082E2AtanArgument_exact : q11EdgeS004G005082E2U / q11EdgeS004G005082Y = q11EdgeS004G005082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G005082E2U = N3.frac (45939050856926778209) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45939050856926778209 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (45939050856926778209 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082E2U / q11EdgeS004G005082Y) = N3.frac (45939050856926778209) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082E2AtanArgument = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45939050856926778209 : Int) * 131295595090000000000 = (45939050856926778209 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082E2U / q11EdgeS004G005082Y) = q11EdgeS004G005082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082E2LogK : Int := -1
def q11EdgeS004G005082E2LogDown : Rat := ((908295748937 : Rat) / 1099511627776)
def q11EdgeS004G005082E2LogUp : Rat := ((454147874469 : Rat) / 549755813888)
def q11EdgeS004G005082E2LogY : Rat := ((-191215878839 : Rat) / 2007807376713)
theorem q11EdgeS004G005082E2LogK_exact : logRed q11EdgeS004G005082E2LogArgument = q11EdgeS004G005082E2LogK := by
  have hBridge1 : q11EdgeS004G005082E2LogArgument = N3.frac (19348929683672537063387826111656677247681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5771841780267452309416970835570922737279 : Int) * 19348929683672537063387826111656677247681 + (2384030882492262412272070955358357924655 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082E2LogArgument.num = (19348929683672537063387826111656677247681 : Int) ∧ q11EdgeS004G005082E2LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-5771841780267452309416970835570922737279) (2384030882492262412272070955358357924655) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19348929683672537063387826111656677247681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19348929683672537063387826111656677247681 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19348929683672537063387826111656677247681 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11711148707407811164520299078398006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19348929683672537063387826111656677247681 : Int) * 4 * (11711148707407811164520299078398006250000 : Int) = (19348929683672537063387826111656677247681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G005082E2LogArgument / pow2z (-2 : Int)) = N3.frac (19348929683672537063387826111656677247681) (11711148707407811164520299078398006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (11711148707407811164520299078398006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11711148707407811164520299078398006249999 rfl
  have hInt42 : (4 : Int) * 11711148707407811164520299078398006250000 < (19348929683672537063387826111656677247681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11202194221386366532082282021378006743042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 135 = -2 := rfl
  have he : (Nat.log2 q11EdgeS004G005082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19348929683672537063387826111656677247681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS004G005082E2LogArgument (-2) he hBridge43
theorem q11EdgeS004G005082E2LogDown_exact : rdn (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK) = q11EdgeS004G005082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G005082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G005082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G005082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G005082E2LogArgument = N3.frac (19348929683672537063387826111656677247681) (46844594829631244658081196313592025000000) := rfl
  have hInt11 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23422297414815622329040598156796012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19348929683672537063387826111656677247681 : Int) * 2 * (23422297414815622329040598156796012500000 : Int) = (19348929683672537063387826111656677247681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK) = N3.frac (19348929683672537063387826111656677247681) (23422297414815622329040598156796012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (23422297414815622329040598156796012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (908295748937 : Int) * 23422297414815622329040598156796012500000 ≤ (19348929683672537063387826111656677247681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3041353189569233704173998634486118687456 rfl
  have hInt19 : (19348929683672537063387826111656677247681 : Int) * 1099511627776 < ((908295748937 : Int)+1) * 23422297414815622329040598156796012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20380944225246388624866599522309893812543 rfl
  have hBridge20 : (rdn (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK)) = N3.frac (908295748937) 1099511627776 := root129_rdn_cert (908295748937 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G005082E2LogDown = N3.frac (908295748937) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (908295748937 : Int) * 1099511627776 = (908295748937 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK)) = q11EdgeS004G005082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G005082E2LogUp_exact : rup (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK) = q11EdgeS004G005082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G005082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G005082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G005082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G005082E2LogArgument = N3.frac (19348929683672537063387826111656677247681) (46844594829631244658081196313592025000000) := rfl
  have hInt18 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23422297414815622329040598156796012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19348929683672537063387826111656677247681 : Int) * 2 * (23422297414815622329040598156796012500000 : Int) = (19348929683672537063387826111656677247681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK) = N3.frac (19348929683672537063387826111656677247681) (23422297414815622329040598156796012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (23422297414815622329040598156796012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((908295748938 : Int)-1) * 23422297414815622329040598156796012500000 < (19348929683672537063387826111656677247681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041353189569233704173998634486118687455 rfl
  have hInt26 : (19348929683672537063387826111656677247681 : Int) * 1099511627776 ≤ (908295748938 : Int) * 23422297414815622329040598156796012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20380944225246388624866599522309893812544 rfl
  have hBridge27 : (rup (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK)) = N3.frac (908295748938) 1099511627776 := root129_rup_cert (908295748938 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G005082E2LogUp = N3.frac (454147874469) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (908295748938 : Int) * 549755813888 = (454147874469 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G005082E2LogArgument / pow2z q11EdgeS004G005082E2LogK)) = q11EdgeS004G005082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G005082E2LogY_exact : logCoordinate q11EdgeS004G005082E2LogDown = q11EdgeS004G005082E2LogY := by
  have hBridge1 : q11EdgeS004G005082E2LogDown = N3.frac (908295748937) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((908295748937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-191215878839 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082E2LogDown - (1 : Rat)) = N3.frac (-191215878839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((908295748937 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2007807376713 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082E2LogDown + (1 : Rat)) = N3.frac (2007807376713) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-191215878839 : Int) * 1099511627776 * (2007807376713 : Int) = (-191215878839 : Int) * 1099511627776 * (2007807376713 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082E2LogDown - (1 : Rat)) / (q11EdgeS004G005082E2LogDown + (1 : Rat))) = N3.frac (-191215878839) (2007807376713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082E2LogDown = ((q11EdgeS004G005082E2LogDown - (1 : Rat)) / (q11EdgeS004G005082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082E2LogDown = N3.frac (-191215878839) (2007807376713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt23 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-191215878839 : Int) * 2007807376713 = (-191215878839 : Int) * 2007807376713 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082E2LogDown = q11EdgeS004G005082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082E2LogH0 : Rat := ((137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516 : Rat) / 136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955)
def q11EdgeS004G005082E2LogH1 : Rat := ((11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841 : Rat) / 33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195)
def q11EdgeS004G005082E2LogH2 : Rat := ((1692490034864663124210106849227872453186071020529530424913469755374352628256 : Rat) / 8407594314041578896289206836156076154069770812926426655077079085773315644155)
def q11EdgeS004G005082E2LogH3 : Rat := ((60011587291053753127731053698586263134359169694685 : Rat) / 417116771581156513672157608769176841772891011822799)
def q11EdgeS004G005082E2LogH4 : Rat := ((1654565433062817251608124 : Rat) / 14781398360604841880509353)
def q11EdgeS004G005082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082E2LogP1 : Rat := ((36563512320171127987921 : Rat) / 4031290461983138694684369)
def q11EdgeS004G005082E2LogP2 : Rat := ((1336890433187305862989321874161689889921902241 : Rat) / 16251302788876227805408738003993902926216532928161)
def q11EdgeS004G005082E2LogP3 : Rat := ((48881409824562974158920480109608607116812439176122612226331190830961 : Rat) / 65513721927596718672383429892125268733011201139686441468133083785246615409)
def q11EdgeS004G005082E2LogP4 : Rat := ((1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081 : Rat) / 264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921)
def q11EdgeS004G005082E2LogP5 : Rat := ((65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601 : Rat) / 1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849)
def q11EdgeS004G005082E2LogP6 : Rat := ((2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521 : Rat) / 4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281)
theorem q11EdgeS004G005082E2LogH6_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 6 0 = q11EdgeS004G005082E2LogH6 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082E2LogH5_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 5 1 = q11EdgeS004G005082E2LogH5 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36563512320171127987921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4031290461983138694684369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH6)) = q11EdgeS004G005082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 5 0 q11EdgeS004G005082E2LogH6 q11EdgeS004G005082E2LogH5 q11EdgeS004G005082E2LogH6_exact hBridge32
theorem q11EdgeS004G005082E2LogH4_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 4 2 = q11EdgeS004G005082E2LogH4 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH4 = N3.frac (1654565433062817251608124) (14781398360604841880509353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44344195081814525641528059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36563512320171127987921 : Int) * (1 : Int) * (44344195081814525641528059 : Int) = (36563512320171127987921 : Int) * 4031290461983138694684369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH5) = N3.frac (36563512320171127987921) (44344195081814525641528059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44344195081814525641528059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14781398360604841880509353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44344195081814525641528059 + (36563512320171127987921 : Int) * 9) * (14781398360604841880509353 : Int) = (1654565433062817251608124 : Int) * 9 * 44344195081814525641528059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH5)) = N3.frac (1654565433062817251608124) (14781398360604841880509353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14781398360604841880509353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14781398360604841880509353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1654565433062817251608124 : Int) * 14781398360604841880509353 = (1654565433062817251608124 : Int) * 14781398360604841880509353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH5)) = q11EdgeS004G005082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 4 1 q11EdgeS004G005082E2LogH5 q11EdgeS004G005082E2LogH4 q11EdgeS004G005082E2LogH5_exact hBridge32
theorem q11EdgeS004G005082E2LogH3_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 3 3 = q11EdgeS004G005082E2LogH3 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH3 = N3.frac (60011587291053753127731053698586263134359169694685) (417116771581156513672157608769176841772891011822799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E2LogH4 = N3.frac (1654565433062817251608124) (14781398360604841880509353) := rfl
  have hInt19 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14781398360604841880509353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59588110225879501953165372681310977396127287403257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36563512320171127987921 : Int) * (1654565433062817251608124 : Int) * (59588110225879501953165372681310977396127287403257 : Int) = (60496723596321596366525859610755105461697470204 : Int) * 4031290461983138694684369 * 14781398360604841880509353 := rfl
  have hBridge23 : ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH4) = N3.frac (60496723596321596366525859610755105461697470204) (59588110225879501953165372681310977396127287403257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59588110225879501953165372681310977396127287403257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (417116771581156513672157608769176841772891011822799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59588110225879501953165372681310977396127287403257 + (60496723596321596366525859610755105461697470204 : Int) * 7) * (417116771581156513672157608769176841772891011822799 : Int) = (60011587291053753127731053698586263134359169694685 : Int) * 7 * 59588110225879501953165372681310977396127287403257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH4)) = N3.frac (60011587291053753127731053698586263134359169694685) (417116771581156513672157608769176841772891011822799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (417116771581156513672157608769176841772891011822799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (417116771581156513672157608769176841772891011822799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60011587291053753127731053698586263134359169694685 : Int) * 417116771581156513672157608769176841772891011822799 = (60011587291053753127731053698586263134359169694685 : Int) * 417116771581156513672157608769176841772891011822799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH4)) = q11EdgeS004G005082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 3 2 q11EdgeS004G005082E2LogH4 q11EdgeS004G005082E2LogH3 q11EdgeS004G005082E2LogH4_exact hBridge32
theorem q11EdgeS004G005082E2LogH2_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 2 4 = q11EdgeS004G005082E2LogH2 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH2 = N3.frac (1692490034864663124210106849227872453186071020529530424913469755374352628256) (8407594314041578896289206836156076154069770812926426655077079085773315644155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E2LogH3 = N3.frac (60011587291053753127731053698586263134359169694685) (417116771581156513672157608769176841772891011822799) := rfl
  have hInt19 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (417116771581156513672157608769176841772891011822799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1681518862808315779257841367231215230813954162585285331015415817154663128831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36563512320171127987921 : Int) * (60011587291053753127731053698586263134359169694685 : Int) * (1681518862808315779257841367231215230813954162585285331015415817154663128831 : Int) = (2194234411269468990453096399331444474423371588849018779610787643937899885 : Int) * 4031290461983138694684369 * 417116771581156513672157608769176841772891011822799 := rfl
  have hBridge23 : ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH3) = N3.frac (2194234411269468990453096399331444474423371588849018779610787643937899885) (1681518862808315779257841367231215230813954162585285331015415817154663128831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1681518862808315779257841367231215230813954162585285331015415817154663128831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8407594314041578896289206836156076154069770812926426655077079085773315644155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1681518862808315779257841367231215230813954162585285331015415817154663128831 + (2194234411269468990453096399331444474423371588849018779610787643937899885 : Int) * 5) * (8407594314041578896289206836156076154069770812926426655077079085773315644155 : Int) = (1692490034864663124210106849227872453186071020529530424913469755374352628256 : Int) * 5 * 1681518862808315779257841367231215230813954162585285331015415817154663128831 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH3)) = N3.frac (1692490034864663124210106849227872453186071020529530424913469755374352628256) (8407594314041578896289206836156076154069770812926426655077079085773315644155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8407594314041578896289206836156076154069770812926426655077079085773315644155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8407594314041578896289206836156076154069770812926426655077079085773315644155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1692490034864663124210106849227872453186071020529530424913469755374352628256 : Int) * 8407594314041578896289206836156076154069770812926426655077079085773315644155 = (1692490034864663124210106849227872453186071020529530424913469755374352628256 : Int) * 8407594314041578896289206836156076154069770812926426655077079085773315644155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH3)) = q11EdgeS004G005082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 2 3 q11EdgeS004G005082E2LogH3 q11EdgeS004G005082E2LogH2 q11EdgeS004G005082E2LogH3_exact hBridge32
theorem q11EdgeS004G005082E2LogH1_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 1 5 = q11EdgeS004G005082E2LogH1 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH1 = N3.frac (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841) (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E2LogH2 = N3.frac (1692490034864663124210106849227872453186071020529530424913469755374352628256) (8407594314041578896289206836156076154069770812926426655077079085773315644155) := rfl
  have hInt19 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8407594314041578896289206836156076154069770812926426655077079085773315644155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36563512320171127987921 : Int) * (1692490034864663124210106849227872453186071020529530424913469755374352628256 : Int) * (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) = (61883380241540972088948664990249258217018317736871813214705111960155922785030537155321387371295776 : Int) * 4031290461983138694684369 * 8407594314041578896289206836156076154069770812926426655077079085773315644155 := rfl
  have hBridge23 : ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH2) = N3.frac (61883380241540972088948664990249258217018317736871813214705111960155922785030537155321387371295776) (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 + (61883380241540972088948664990249258217018317736871813214705111960155922785030537155321387371295776 : Int) * 3) * (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) = (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841 : Int) * 3 * 33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH2)) = N3.frac (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841) (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841 : Int) * 33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 = (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841 : Int) * 33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH2)) = q11EdgeS004G005082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 1 4 q11EdgeS004G005082E2LogH2 q11EdgeS004G005082E2LogH1 q11EdgeS004G005082E2LogH2_exact hBridge32
theorem q11EdgeS004G005082E2LogH0_exact : hsum (q11EdgeS004G005082E2LogY ^ 2) 0 6 = q11EdgeS004G005082E2LogH0 := by
  have hBridge1 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt2 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge6 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge8 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082E2LogH0 = N3.frac (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516) (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082E2LogH1 = N3.frac (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841) (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195) := rfl
  have hInt19 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36563512320171127987921 : Int) * (11359701635714703192532998153908260348203664414449043217485620625110649872736516858738959283252866841 : Int) * (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) = (415350590710922665069626359677095820436788101762662697632711702554671234247333190039099752261412459903739588534355269427561 : Int) * 4031290461983138694684369 * 33893454766419486661332148466754033269959938290136514212812746539451481849854458964750913687644713195 := rfl
  have hBridge23 : ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH1) = N3.frac (415350590710922665069626359677095820436788101762662697632711702554671234247333190039099752261412459903739588534355269427561) (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 + (415350590710922665069626359677095820436788101762662697632711702554671234247333190039099752261412459903739588534355269427561 : Int) * 1) * (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) = (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516 : Int) * 1 * 136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH1)) = N3.frac (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516) (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516 : Int) * 136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 = (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516 : Int) * 136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082E2LogY ^ 2) * q11EdgeS004G005082E2LogH1)) = q11EdgeS004G005082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 0 5 q11EdgeS004G005082E2LogH1 q11EdgeS004G005082E2LogH0 q11EdgeS004G005082E2LogH1_exact hBridge32
theorem q11EdgeS004G005082E2LogP0_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082E2LogP0 := by
  have hBridge1 : q11EdgeS004G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082E2LogP1_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082E2LogP1 := by
  have hBridge1 : q11EdgeS004G005082E2LogP1 = N3.frac (36563512320171127987921) (4031290461983138694684369) := rfl
  have hBridge2 : q11EdgeS004G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt4 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge8 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge10 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36563512320171127987921 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 1 * 4031290461983138694684369 := rfl
  have hBridge15 : (q11EdgeS004G005082E2LogP0 * (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36563512320171127987921 : Int) * 4031290461983138694684369 = (36563512320171127987921 : Int) * 4031290461983138694684369 := rfl
  have hBridge19 : (q11EdgeS004G005082E2LogP0 * (q11EdgeS004G005082E2LogY ^ 2)) = q11EdgeS004G005082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 0 q11EdgeS004G005082E2LogP0 q11EdgeS004G005082E2LogP1 q11EdgeS004G005082E2LogP0_exact hBridge19
theorem q11EdgeS004G005082E2LogP2_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082E2LogP2 := by
  have hBridge1 : q11EdgeS004G005082E2LogP2 = N3.frac (1336890433187305862989321874161689889921902241) (16251302788876227805408738003993902926216532928161) := rfl
  have hBridge2 : q11EdgeS004G005082E2LogP1 = N3.frac (36563512320171127987921) (4031290461983138694684369) := rfl
  have hBridge3 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt4 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge8 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge10 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge9.trans hBridge8
  have hInt11 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16251302788876227805408738003993902926216532928161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36563512320171127987921 : Int) * (36563512320171127987921 : Int) * (16251302788876227805408738003993902926216532928161 : Int) = (1336890433187305862989321874161689889921902241 : Int) * 4031290461983138694684369 * 4031290461983138694684369 := rfl
  have hBridge15 : (q11EdgeS004G005082E2LogP1 * (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (1336890433187305862989321874161689889921902241) (16251302788876227805408738003993902926216532928161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16251302788876227805408738003993902926216532928161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16251302788876227805408738003993902926216532928161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336890433187305862989321874161689889921902241 : Int) * 16251302788876227805408738003993902926216532928161 = (1336890433187305862989321874161689889921902241 : Int) * 16251302788876227805408738003993902926216532928161 := rfl
  have hBridge19 : (q11EdgeS004G005082E2LogP1 * (q11EdgeS004G005082E2LogY ^ 2)) = q11EdgeS004G005082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 1 q11EdgeS004G005082E2LogP1 q11EdgeS004G005082E2LogP2 q11EdgeS004G005082E2LogP1_exact hBridge19
theorem q11EdgeS004G005082E2LogP3_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082E2LogP3 := by
  have hBridge1 : q11EdgeS004G005082E2LogP3 = N3.frac (48881409824562974158920480109608607116812439176122612226331190830961) (65513721927596718672383429892125268733011201139686441468133083785246615409) := rfl
  have hBridge2 : q11EdgeS004G005082E2LogP2 = N3.frac (1336890433187305862989321874161689889921902241) (16251302788876227805408738003993902926216532928161) := rfl
  have hBridge3 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt4 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge8 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge10 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge9.trans hBridge8
  have hInt11 : (16251302788876227805408738003993902926216532928161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65513721927596718672383429892125268733011201139686441468133083785246615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1336890433187305862989321874161689889921902241 : Int) * (36563512320171127987921 : Int) * (65513721927596718672383429892125268733011201139686441468133083785246615409 : Int) = (48881409824562974158920480109608607116812439176122612226331190830961 : Int) * 16251302788876227805408738003993902926216532928161 * 4031290461983138694684369 := rfl
  have hBridge15 : (q11EdgeS004G005082E2LogP2 * (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (48881409824562974158920480109608607116812439176122612226331190830961) (65513721927596718672383429892125268733011201139686441468133083785246615409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65513721927596718672383429892125268733011201139686441468133083785246615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65513721927596718672383429892125268733011201139686441468133083785246615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48881409824562974158920480109608607116812439176122612226331190830961 : Int) * 65513721927596718672383429892125268733011201139686441468133083785246615409 = (48881409824562974158920480109608607116812439176122612226331190830961 : Int) * 65513721927596718672383429892125268733011201139686441468133083785246615409 := rfl
  have hBridge19 : (q11EdgeS004G005082E2LogP2 * (q11EdgeS004G005082E2LogY ^ 2)) = q11EdgeS004G005082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 2 q11EdgeS004G005082E2LogP2 q11EdgeS004G005082E2LogP3 q11EdgeS004G005082E2LogP2_exact hBridge19
theorem q11EdgeS004G005082E2LogP4_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082E2LogP4 := by
  have hBridge1 : q11EdgeS004G005082E2LogP4 = N3.frac (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081) (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921) := rfl
  have hBridge2 : q11EdgeS004G005082E2LogP3 = N3.frac (48881409824562974158920480109608607116812439176122612226331190830961) (65513721927596718672383429892125268733011201139686441468133083785246615409) := rfl
  have hBridge3 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt4 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge8 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge10 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge9.trans hBridge8
  have hInt11 : (65513721927596718672383429892125268733011201139686441468133083785246615409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48881409824562974158920480109608607116812439176122612226331190830961 : Int) * (36563512320171127987921 : Int) * (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 : Int) = (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081 : Int) * 65513721927596718672383429892125268733011201139686441468133083785246615409 * 4031290461983138694684369 := rfl
  have hBridge15 : (q11EdgeS004G005082E2LogP3 * (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081) (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081 : Int) * 264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 = (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081 : Int) * 264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 := rfl
  have hBridge19 : (q11EdgeS004G005082E2LogP3 * (q11EdgeS004G005082E2LogY ^ 2)) = q11EdgeS004G005082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 3 q11EdgeS004G005082E2LogP3 q11EdgeS004G005082E2LogP4 q11EdgeS004G005082E2LogP3_exact hBridge19
theorem q11EdgeS004G005082E2LogP5_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082E2LogP5 := by
  have hBridge1 : q11EdgeS004G005082E2LogP5 = N3.frac (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601) (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849) := rfl
  have hBridge2 : q11EdgeS004G005082E2LogP4 = N3.frac (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081) (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921) := rfl
  have hBridge3 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt4 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge8 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge10 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge9.trans hBridge8
  have hInt11 : (264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1787276030347742321585549875758960835748207921420133295695397181924796131882186239960822081 : Int) * (36563512320171127987921 : Int) * (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 : Int) = (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601 : Int) * 264104842335736259698692065974706752752934584078985825034904518489232326102762017907149976786841921 * 4031290461983138694684369 := rfl
  have hBridge15 : (q11EdgeS004G005082E2LogP4 * (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601) (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601 : Int) * 1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 = (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601 : Int) * 1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 := rfl
  have hBridge19 : (q11EdgeS004G005082E2LogP4 * (q11EdgeS004G005082E2LogY ^ 2)) = q11EdgeS004G005082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 4 q11EdgeS004G005082E2LogP4 q11EdgeS004G005082E2LogP5 q11EdgeS004G005082E2LogP4_exact hBridge19
theorem q11EdgeS004G005082E2LogP6_exact : (q11EdgeS004G005082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082E2LogP6 := by
  have hBridge1 : q11EdgeS004G005082E2LogP6 = N3.frac (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521) (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281) := rfl
  have hBridge2 : q11EdgeS004G005082E2LogP5 = N3.frac (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601) (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849) := rfl
  have hBridge3 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hInt4 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge8 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge10 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge9.trans hBridge8
  have hInt11 : (1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65349089155166223210411496093725146344984119253374067043375038916392536531806385325329116765838625888590598083601 : Int) * (36563512320171127987921 : Int) * (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 : Int) = (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521 : Int) * 1064683331871614233088932882473300439209459902988163124351045982672320390246421121103413882977828447315659986060025392632849 * 4031290461983138694684369 := rfl
  have hBridge15 : (q11EdgeS004G005082E2LogP5 * (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521) (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521 : Int) * 4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 = (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521 : Int) * 4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 := rfl
  have hBridge19 : (q11EdgeS004G005082E2LogP5 * (q11EdgeS004G005082E2LogY ^ 2)) = q11EdgeS004G005082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2LogY ^ 2) 5 q11EdgeS004G005082E2LogP5 q11EdgeS004G005082E2LogP6 q11EdgeS004G005082E2LogP5_exact hBridge19
def q11EdgeS004G005082E2LogPositive : QI := ⟨((-972186560331 : Rat) / 1099511627776), ((-121523320041 : Rat) / 137438953472)⟩
theorem q11EdgeS004G005082E2LogPositive_exact : logPos q11EdgeS004G005082E2LogArgument q11EdgeS004G005082E2LogK = q11EdgeS004G005082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082E2LogArgument q11EdgeS004G005082E2LogK q11EdgeS004G005082E2LogDown q11EdgeS004G005082E2LogUp q11EdgeS004G005082E2LogY q11EdgeS004G005082E2LogH0 q11EdgeS004G005082E2LogP6 q11EdgeS004G005082E2LogPositive
    q11EdgeS004G005082E2LogDown_exact q11EdgeS004G005082E2LogUp_exact q11EdgeS004G005082E2LogY_exact q11EdgeS004G005082E2LogH0_exact q11EdgeS004G005082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E2LogDown = N3.frac (908295748937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082E2LogUp = N3.frac (454147874469) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082E2LogY = N3.frac (-191215878839) (2007807376713) := rfl
  have hBridge7 : q11EdgeS004G005082E2LogH0 = N3.frac (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516) (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955) := rfl
  have hBridge8 : q11EdgeS004G005082E2LogP6 = N3.frac (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521) (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (908295748937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908295748936 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2007807376713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2007807376712 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-191215878839 : Int) * 1 < (0 : Int) * 2007807376713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191215878838 rfl
  have hBridge16 : q11EdgeS004G005082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082E2LogY) = N3.frac (191215878839) (2007807376713) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-191215878839) (2007807376713))
  have hInt18 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-191215878839 : Int) * (137049711514234749244816012943750652185650808985243596989350279478835787982538043731643881401082729865413437799570947323976516 : Int) * (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) = (-26206081031825815035400285479899280430558635625284672180816148214155852099646086817898099856285120837360262698925221029685944763137344924 : Int) * 2007807376713 * 136634360923523826579746386584073556365214020883480934291717567776281116748290710541604781648821317405509698211036592054548955 := rfl
  have hBridge22 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0) = N3.frac (-26206081031825815035400285479899280430558635625284672180816148214155852099646086817898099856285120837360262698925221029685944763137344924) (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26206081031825815035400285479899280430558635625284672180816148214155852099646086817898099856285120837360262698925221029685944763137344924 : Int) * (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) = (-52412162063651630070800570959798560861117271250569344361632296428311704199292173635796199712570241674720525397850442059371889526274689848 : Int) * 1 * 274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) = N3.frac (-52412162063651630070800570959798560861117271250569344361632296428311704199292173635796199712570241674720525397850442059371889526274689848) (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8617605155351738436802114288409891785412129494621806224995312260351685325320871653496898210381315991468103358450185056595815482440025721872490371401736781837353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191215878839 : Int) * (2389392226436881652141344327232849751423596350052710301567477430683491287279510168617847883262722745558607311422411523224884637676183521 : Int) * (8617605155351738436802114288409891785412129494621806224995312260351685325320871653496898210381315991468103358450185056595815482440025721872490371401736781837353 : Int) = (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * 2007807376713 * 4292047760806467115671709353724359968785502079397552348858816741200849632123607591425028213311669234238774504052792579842666328073198905289956237281 := rfl
  have hBridge32 : ((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) = N3.frac (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119) (8617605155351738436802114288409891785412129494621806224995312260351685325320871653496898210381315991468103358450185056595815482440025721872490371401736781837353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2007807376713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-191215878839 : Int) * (-191215878839 : Int) * (4031290461983138694684369 : Int) = (36563512320171127987921 : Int) * 2007807376713 * 2007807376713 := rfl
  have hBridge37 : (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) = N3.frac (36563512320171127987921) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082E2LogY ^ 2) = (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogY) := pow_two q11EdgeS004G005082E2LogY
  have hBridge39 : (q11EdgeS004G005082E2LogY ^ 2) = N3.frac (36563512320171127987921) (4031290461983138694684369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4031290461983138694684369 - (36563512320171127987921 : Int) * 1) * (4031290461983138694684369 : Int) = (3994726949662967566696448 : Int) * 1 * 4031290461983138694684369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2)) = N3.frac (3994726949662967566696448) (4031290461983138694684369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8617605155351738436802114288409891785412129494621806224995312260351685325320871653496898210381315991468103358450185056595815482440025721872490371401736781837353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4031290461983138694684369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8539444101158419579616548939107757768578799795914505664882257844907489748425884632000534415211980112794957872679836636283914566642255562020741401691180264062976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3994726949662967566696448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * 4031290461983138694684369 * (8539444101158419579616548939107757768578799795914505664882257844907489748425884632000534415211980112794957872679836636283914566642255562020741401691180264062976 : Int) = (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * 8617605155351738436802114288409891785412129494621806224995312260351685325320871653496898210381315991468103358450185056595815482440025721872490371401736781837353 * (3994726949662967566696448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))) = N3.frac (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119) (8539444101158419579616548939107757768578799795914505664882257844907489748425884632000534415211980112794957872679836636283914566642255562020741401691180264062976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8539444101158419579616548939107757768578799795914505664882257844907489748425884632000534415211980112794957872679836636283914566642255562020741401691180264062976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * (4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 : Int) = (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * 1 * 8539444101158419579616548939107757768578799795914505664882257844907489748425884632000534415211980112794957872679836636283914566642255562020741401691180264062976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2)))) = N3.frac (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119) (4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G005082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G005082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G005082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G005082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((454147874469 : Int) * 1099511627776 - (908295748937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082E2LogUp - q11EdgeS004G005082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (908295748937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (908295748937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (908295748937 : Int) = (1 : Int) * 1099511627776 * (908295748937 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082E2LogUp - q11EdgeS004G005082E2LogDown) / q11EdgeS004G005082E2LogDown) = N3.frac (1) (908295748937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52412162063651630070800570959798560861117271250569344361632296428311704199292173635796199712570241674720525397850442059371889526274689848 : Int) * 4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 - (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * 274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915) * (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) = (-314058414428834177858137877021507412970332805831290220168206676615196292301325809503400087780885250881328314414440380411096985212393505593304099453319611543555671 : Int) * 274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 * 4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) = N3.frac (-314058414428834177858137877021507412970332805831290220168206676615196292301325809503400087780885250881328314414440380411096985212393505593304099453319611543555671) (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-314058414428834177858137877021507412970332805831290220168206676615196292301325809503400087780885250881328314414440380411096985212393505593304099453319611543555671 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880) * (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 : Int) = (-138614992891814523002652541403639304351002745664438235243151838735627427450288135774990743796655760781121459920577622840600388338428631174258401951679210824261046291650039969959 : Int) * 1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogK : Rat) * L2.hi)) = N3.frac (-138614992891814523002652541403639304351002745664438235243151838735627427450288135774990743796655760781121459920577622840600388338428631174258401951679210824261046291650039969959) (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52412162063651630070800570959798560861117271250569344361632296428311704199292173635796199712570241674720525397850442059371889526274689848 : Int) * 4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 + (456889734469203214676841441778736566208905667437321684288093916168441490945950958329698860938897408519984081034527382574166975427641522667464412119 : Int) * 274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915) * (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) = (-314058414428482372762596590546206245060163178675309362804279938918294459985876109555371705542971382758405363409879992668700399127811397022224815480865663946224041 : Int) * 274335477774717610257032135544209504231072906636868653316203774439991769881223660259246312087537092108429154417781688957495476336985484915 * 4269722050579209789808274469553878884289399897957252832441128922453744874212942316000267207605990056397478936339918318141957283321127781010370700845590132031488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) = N3.frac (-314058414428482372762596590546206245060163178675309362804279938918294459985876109555371705542971382758405363409879992668700399127811397022224815480865663946224041) (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (908295748937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-314058414428482372762596590546206245060163178675309362804279938918294459985876109555371705542971382758405363409879992668700399127811397022224815480865663946224041 : Int) * 908295748937 + (1 : Int) * 1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880) * (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) = (-314058414426672562476247871966971592117545447117659701219388528157835210591047526592966820921749170469855606533398493167914776689503422768244203078275005888229801 : Int) * 1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 * 908295748937 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogUp - q11EdgeS004G005082E2LogDown) / q11EdgeS004G005082E2LogDown)) = N3.frac (-314058414426672562476247871966971592117545447117659701219388528157835210591047526592966820921749170469855606533398493167914776689503422768244203078275005888229801) (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-314058414426672562476247871966971592117545447117659701219388528157835210591047526592966820921749170469855606533398493167914776689503422768244203078275005888229801 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880) * (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 : Int) = (-138614992891608375295330053759061437165232372855561362005611634933702280961071510795439623168708138176452574617464620691505307208078427528786395160648018058928360561686207858521 : Int) * 1643842989472995769076185670778243370451418960713542340489834635144691776571982791660102874928306171713029390490868552484653554078634195688992719825552200832122880 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogUp - q11EdgeS004G005082E2LogDown) / q11EdgeS004G005082E2LogDown)) + ((q11EdgeS004G005082E2LogK : Rat) * L2.lo)) = N3.frac (-138614992891608375295330053759061437165232372855561362005611634933702280961071510795439623168708138176452574617464620691505307208078427528786395160648018058928360561686207858521) (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-972186560331 : Int) * 156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 ≤ (-138614992891814523002652541403639304351002745664438235243151838735627427450288135774990743796655760781121459920577622840600388338428631174258401951679210824261046291650039969959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95178128156080259697730678149970565515600848515013646795727148702146075182496336332176532313150019084610419114823970964520762290283021779849160154050329246976115694917770018816 rfl
  have hInt115 : (-138614992891814523002652541403639304351002745664438235243151838735627427450288135774990743796655760781121459920577622840600388338428631174258401951679210824261046291650039969959 : Int) * 1099511627776 < ((-972186560331 : Int)+1) * 156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61590955770406305804072307115593720759444447268367084833628723942725805975567818451082179971730253944052204337445445127841980522697076533386382126676313441023884305082229981183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogK : Rat) * L2.hi))) = N3.frac (-972186560331) 1099511627776 := root129_rdn_cert (-972186560331 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-972186560328 : Int)-1) * 156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 < (-138614992891608375295330053759061437165232372855561362005611634933702280961071510795439623168708138176452574617464620691505307208078427528786395160648018058928360561686207858521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8301761543545953353583597427560784608090492717292776034517102278225275213563382205280915872208490152505325232004037805929723830338223801411110594373113001355938148892178120703 rfl
  have hInt119 : (-138614992891608375295330053759061437165232372855561362005611634933702280961071510795439623168708138176452574617464620691505307208078427528786395160648018058928360561686207858521 : Int) * 1099511627776 ≤ (-972186560328 : Int) * 156769083926486565501802985265564286275045295783380731629355872644871881158064154783258712284880273028662623452269416092362742812980098313235542280726642688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148467322382940612148219387838003501666954803066087955594838770366646605944500772577977796412671782876157298220265378286433018982641874511824431686353529686644061851107821879296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogUp - q11EdgeS004G005082E2LogDown) / q11EdgeS004G005082E2LogDown)) + ((q11EdgeS004G005082E2LogK : Rat) * L2.lo))) = N3.frac (-972186560328) 1099511627776 := root129_rup_cert (-972186560328 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082E2LogPositive.lo = N3.frac (-972186560331) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082E2LogPositive.hi = N3.frac (-121523320041) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-972186560331 : Int) * 1099511627776 = (-972186560331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogK : Rat) * L2.hi))) = q11EdgeS004G005082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-972186560328 : Int) * 137438953472 = (-121523320041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082E2LogY * q11EdgeS004G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082E2LogY) * q11EdgeS004G005082E2LogP6) / ((1 : Rat) - (q11EdgeS004G005082E2LogY ^ 2))))) + ((q11EdgeS004G005082E2LogUp - q11EdgeS004G005082E2LogDown) / q11EdgeS004G005082E2LogDown)) + ((q11EdgeS004G005082E2LogK : Rat) * L2.lo))) = q11EdgeS004G005082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082E2LogValue : QI := ⟨((-972186560331 : Rat) / 1099511627776), ((-121523320041 : Rat) / 137438953472)⟩
theorem q11EdgeS004G005082E2LogValue_exact : logI q11EdgeS004G005082E2LogArgument = q11EdgeS004G005082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082E2LogArgument q11EdgeS004G005082E2LogK q11EdgeS004G005082E2LogPositive q11EdgeS004G005082E2LogValue q11EdgeS004G005082E2LogK_exact q11EdgeS004G005082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E2LogArgument = N3.frac (19348929683672537063387826111656677247681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (19348929683672537063387826111656677247681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19348929683672537063387826111656677247680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082E2LogPositive.lo = N3.frac (-972186560331) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082E2LogPositive.hi = N3.frac (-121523320041) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G005082E2LogValue.lo = N3.frac (-972186560331) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082E2LogValue.hi = N3.frac (-121523320041) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-972186560331 : Int) * 1099511627776 = (-972186560331 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082E2LogPositive.lo = q11EdgeS004G005082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-121523320041 : Int) * 137438953472 = (-121523320041 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G005082E2LogPositive.hi = q11EdgeS004G005082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082E2AtanMagnitude : Rat := ((45939050856926778209 : Rat) / 131295595090000000000)
def q11EdgeS004G005082E2AtanReduced : Rat := ((45939050856926778209 : Rat) / 131295595090000000000)
def q11EdgeS004G005082E2AtanRatio : Rat := ((3085918137512183108 : Rat) / 33595378306878045777)
def q11EdgeS004G005082E2AtanDown : Rat := ((100996120465 : Rat) / 1099511627776)
def q11EdgeS004G005082E2AtanUp : Rat := ((50498060233 : Rat) / 549755813888)
def q11EdgeS004G005082E2AtanIndex : Nat := 1
theorem q11EdgeS004G005082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082E2AtanArgument = q11EdgeS004G005082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082E2AtanArgument = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (45939050856926778209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45939050856926778209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082E2AtanMagnitude = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45939050856926778209 : Int) * 131295595090000000000 = (45939050856926778209 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082E2AtanArgument = q11EdgeS004G005082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082E2AtanMagnitude = q11EdgeS004G005082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G005082E2AtanMagnitude = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (45939050856926778209 : Int) * 1 ≤ (1 : Int) * 131295595090000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85356544233073221791 rfl
  have hBridge6 : q11EdgeS004G005082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082E2AtanReduced = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45939050856926778209 : Int) * 131295595090000000000 = (45939050856926778209 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082E2AtanMagnitude = q11EdgeS004G005082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082E2AtanIndex_exact : atIdx q11EdgeS004G005082E2AtanReduced = q11EdgeS004G005082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G005082E2AtanReduced = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt12 : (1 : Int) * 131295595090000000000 ≤ (45939050856926778209 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236216811765414225672 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (45939050856926778209 : Int) * 8 < (3 : Int) * 131295595090000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26374378414585774327 rfl
  have hBridge25 : q11EdgeS004G005082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082E2AtanIndex]
theorem q11EdgeS004G005082E2AtanRatio_exact : (q11EdgeS004G005082E2AtanReduced - (q11EdgeS004G005082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082E2AtanReduced * ((q11EdgeS004G005082E2AtanIndex : Rat) / 4)) = q11EdgeS004G005082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G005082E2AtanReduced = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((45939050856926778209 : Int) * 4 - (1 : Int) * 131295595090000000000) * (131295595090000000000 : Int) = (13115152084426778209 : Int) * 131295595090000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082E2AtanReduced - ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (13115152084426778209) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (525182380360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45939050856926778209 : Int) * (1 : Int) * (525182380360000000000 : Int) = (45939050856926778209 : Int) * 131295595090000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082E2AtanReduced * ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (45939050856926778209) (525182380360000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (525182380360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525182380360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 525182380360000000000 + (45939050856926778209 : Int) * 1) * (525182380360000000000 : Int) = (571121431216926778209 : Int) * 1 * 525182380360000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082E2AtanReduced * ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (571121431216926778209) (525182380360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (525182380360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33595378306878045777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (571121431216926778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13115152084426778209 : Int) * 525182380360000000000 * (33595378306878045777 : Int) = (3085918137512183108 : Int) * 131295595090000000000 * (571121431216926778209 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082E2AtanReduced - ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082E2AtanReduced * ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3085918137512183108) (33595378306878045777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082E2AtanRatio = N3.frac (3085918137512183108) (33595378306878045777) := rfl
  have hInt35 : (33595378306878045777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (33595378306878045777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3085918137512183108 : Int) * 33595378306878045777 = (3085918137512183108 : Int) * 33595378306878045777 := rfl
  have hBridge38 : ((q11EdgeS004G005082E2AtanReduced - ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082E2AtanReduced * ((q11EdgeS004G005082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082E2AtanDown_exact : rdn q11EdgeS004G005082E2AtanRatio = q11EdgeS004G005082E2AtanDown := by
  have hBridge1 : q11EdgeS004G005082E2AtanRatio = N3.frac (3085918137512183108) (33595378306878045777) := rfl
  have hInt2 : 0 < (33595378306878045777 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100996120465 : Int) * 33595378306878045777 ≤ (3085918137512183108 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10799806750774281503 rfl
  have hInt4 : (3085918137512183108 : Int) * 1099511627776 < ((100996120465 : Int)+1) * 33595378306878045777 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22795571556103764273 rfl
  have hBridge5 : (rdn q11EdgeS004G005082E2AtanRatio) = N3.frac (100996120465) 1099511627776 := root129_rdn_cert (100996120465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100996120465 : Int) * 1099511627776 = (100996120465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082E2AtanRatio) = q11EdgeS004G005082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082E2AtanUp_exact : rup q11EdgeS004G005082E2AtanRatio = q11EdgeS004G005082E2AtanUp := by
  have hBridge1 : q11EdgeS004G005082E2AtanRatio = N3.frac (3085918137512183108) (33595378306878045777) := rfl
  have hInt2 : 0 < (33595378306878045777 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100996120466 : Int)-1) * 33595378306878045777 < (3085918137512183108 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10799806750774281502 rfl
  have hInt4 : (3085918137512183108 : Int) * 1099511627776 ≤ (100996120466 : Int) * 33595378306878045777 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22795571556103764274 rfl
  have hBridge5 : (rup q11EdgeS004G005082E2AtanRatio) = N3.frac (100996120466) 1099511627776 := root129_rup_cert (100996120466 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082E2AtanUp = N3.frac (50498060233) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100996120466 : Int) * 549755813888 = (50498060233 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082E2AtanRatio) = q11EdgeS004G005082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082E2AtanH0 : Rat := ((1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G005082E2AtanH1 : Rat := ((490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G005082E2AtanH2 : Rat := ((1217093829368031769818391767688454202868351571686014138618985605089706185893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G005082E2AtanH3 : Rat := ((143745706415748810752247404609322819782178369612799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G005082E2AtanH4 : Rat := ((13206382068620093795421911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082E2AtanP1 : Rat := ((10200216348980791816225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082E2AtanP2 : Rat := ((104044413566015034540647665879373934173250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082E2AtanP3 : Rat := ((1061275528276185441884775906673609732164705012089923574305866390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082E2AtanP4 : Rat := ((10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082E2AtanP5 : Rat := ((110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082E2AtanP6 : Rat := ((1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082E2AtanH6_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 6 0 = q11EdgeS004G005082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082E2AtanH5_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 5 1 = q11EdgeS004G005082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10200216348980791816225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH6)) = q11EdgeS004G005082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E2AtanDown ^ 2) 5 0 q11EdgeS004G005082E2AtanH6 q11EdgeS004G005082E2AtanH5 q11EdgeS004G005082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b1b040c44decd4f : q11EdgeS004G005082E2AtanH4 = N3.frac (13206382068620093795421911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanH4_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 4 2 = q11EdgeS004G005082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH4 = N3.frac (13206382068620093795421911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b1b040c44decd4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10200216348980791816225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10200216348980791816225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH5) = N3.frac (-10200216348980791816225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10200216348980791816225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206382068620093795421911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH5)) = N3.frac (13206382068620093795421911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206382068620093795421911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206382068620093795421911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH5)) = q11EdgeS004G005082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E2AtanDown ^ 2) 4 1 q11EdgeS004G005082E2AtanH5 q11EdgeS004G005082E2AtanH4 q11EdgeS004G005082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b60737429b0a715e : q11EdgeS004G005082E2AtanH3 = N3.frac (143745706415748810752247404609322819782178369612799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanH3_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 3 3 = q11EdgeS004G005082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH3 = N3.frac (143745706415748810752247404609322819782178369612799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b60737429b0a715e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E2AtanH4 = N3.frac (13206382068620093795421911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b1b040c44decd4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10200216348980791816225 : Int) * (13206382068620093795421911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-134707954287225449988199118512742737679850305975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH4) = N3.frac (-134707954287225449988199118512742737679850305975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-134707954287225449988199118512742737679850305975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143745706415748810752247404609322819782178369612799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH4)) = N3.frac (143745706415748810752247404609322819782178369612799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143745706415748810752247404609322819782178369612799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143745706415748810752247404609322819782178369612799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH4)) = q11EdgeS004G005082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E2AtanDown ^ 2) 3 2 q11EdgeS004G005082E2AtanH4 q11EdgeS004G005082E2AtanH3 q11EdgeS004G005082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72702141e54be2ee : q11EdgeS004G005082E2AtanH2 = N3.frac (1217093829368031769818391767688454202868351571686014138618985605089706185893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanH2_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 2 4 = q11EdgeS004G005082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH2 = N3.frac (1217093829368031769818391767688454202868351571686014138618985605089706185893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72702141e54be2ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E2AtanH3 = N3.frac (143745706415748810752247404609322819782178369612799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b60737429b0a715e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10200216348980791816225 : Int) * (143745706415748810752247404609322819782178369612799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1466237304677714116566680065277665720018953769757959871857498481215863775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH3) = N3.frac (-1466237304677714116566680065277665720018953769757959871857498481215863775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1466237304677714116566680065277665720018953769757959871857498481215863775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217093829368031769818391767688454202868351571686014138618985605089706185893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH3)) = N3.frac (1217093829368031769818391767688454202868351571686014138618985605089706185893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217093829368031769818391767688454202868351571686014138618985605089706185893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217093829368031769818391767688454202868351571686014138618985605089706185893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH3)) = q11EdgeS004G005082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E2AtanDown ^ 2) 2 3 q11EdgeS004G005082E2AtanH3 q11EdgeS004G005082E2AtanH2 q11EdgeS004G005082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d79c0cdcb279be8 : q11EdgeS004G005082E2AtanH1 = N3.frac (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanH1_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 1 5 = q11EdgeS004G005082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH1 = N3.frac (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d79c0cdcb279be8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E2AtanH2 = N3.frac (1217093829368031769818391767688454202868351571686014138618985605089706185893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72702141e54be2ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10200216348980791816225 : Int) * (1217093829368031769818391767688454202868351571686014138618985605089706185893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2482924075312687166901408964663614066237363092183432096453254840931967369749113822575522588702785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH2) = N3.frac (-2482924075312687166901408964663614066237363092183432096453254840931967369749113822575522588702785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2482924075312687166901408964663614066237363092183432096453254840931967369749113822575522588702785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH2)) = N3.frac (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH2)) = q11EdgeS004G005082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E2AtanDown ^ 2) 1 4 q11EdgeS004G005082E2AtanH2 q11EdgeS004G005082E2AtanH1 q11EdgeS004G005082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f02e7cb303c2a11 : q11EdgeS004G005082E2AtanH0 = N3.frac (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanH0_exact : hsum (-q11EdgeS004G005082E2AtanDown ^ 2) 0 6 = q11EdgeS004G005082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge8 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (-10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082E2AtanH0 = N3.frac (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f02e7cb303c2a11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082E2AtanH1 = N3.frac (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d79c0cdcb279be8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10200216348980791816225 : Int) * (490930081222417541866348605160502924406987381572203357761313356566000789285578853232728719493646271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5007593040691371440628725142497555118102325965806055667270299608829036368879383602595758536890777688988330196481788546975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH1) = N3.frac (-5007593040691371440628725142497555118102325965806055667270299608829036368879383602595758536890777688988330196481788546975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5007593040691371440628725142497555118102325965806055667270299608829036368879383602595758536890777688988330196481788546975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH1)) = N3.frac (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082E2AtanDown ^ 2)) * q11EdgeS004G005082E2AtanH1)) = q11EdgeS004G005082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082E2AtanDown ^ 2) 0 5 q11EdgeS004G005082E2AtanH1 q11EdgeS004G005082E2AtanH0 q11EdgeS004G005082E2AtanH1_exact hBridge33
theorem q11EdgeS004G005082E2AtanP0_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fdf270d1257a4c6 : q11EdgeS004G005082E2AtanP1 = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanP1_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP1 = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fdf270d1257a4c6
  have hBridge2 : q11EdgeS004G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge10 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10200216348980791816225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E2AtanP0 * (q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10200216348980791816225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10200216348980791816225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E2AtanP0 * (q11EdgeS004G005082E2AtanDown ^ 2)) = q11EdgeS004G005082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2AtanDown ^ 2) 0 q11EdgeS004G005082E2AtanP0 q11EdgeS004G005082E2AtanP1 q11EdgeS004G005082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d8aecc56b6c48e6 : q11EdgeS004G005082E2AtanP2 = N3.frac (104044413566015034540647665879373934173250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanP2_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP2 = N3.frac (104044413566015034540647665879373934173250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d8aecc56b6c48e6
  have hBridge2 : q11EdgeS004G005082E2AtanP1 = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fdf270d1257a4c6
  have hBridge3 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge10 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10200216348980791816225 : Int) * (10200216348980791816225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (104044413566015034540647665879373934173250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E2AtanP1 * (q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (104044413566015034540647665879373934173250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104044413566015034540647665879373934173250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (104044413566015034540647665879373934173250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E2AtanP1 * (q11EdgeS004G005082E2AtanDown ^ 2)) = q11EdgeS004G005082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2AtanDown ^ 2) 1 q11EdgeS004G005082E2AtanP1 q11EdgeS004G005082E2AtanP2 q11EdgeS004G005082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ea3d3b261277f1e2 : q11EdgeS004G005082E2AtanP3 = N3.frac (1061275528276185441884775906673609732164705012089923574305866390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanP3_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP3 = N3.frac (1061275528276185441884775906673609732164705012089923574305866390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea3d3b261277f1e2
  have hBridge2 : q11EdgeS004G005082E2AtanP2 = N3.frac (104044413566015034540647665879373934173250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d8aecc56b6c48e6
  have hBridge3 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge10 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104044413566015034540647665879373934173250625 : Int) * (10200216348980791816225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1061275528276185441884775906673609732164705012089923574305866390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E2AtanP2 * (q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (1061275528276185441884775906673609732164705012089923574305866390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1061275528276185441884775906673609732164705012089923574305866390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1061275528276185441884775906673609732164705012089923574305866390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E2AtanP2 * (q11EdgeS004G005082E2AtanDown ^ 2)) = q11EdgeS004G005082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2AtanDown ^ 2) 2 q11EdgeS004G005082E2AtanP2 q11EdgeS004G005082E2AtanP3 q11EdgeS004G005082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe5e2daaf25efcf8 : q11EdgeS004G005082E2AtanP4 = N3.frac (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanP4_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP4 = N3.frac (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe5e2daaf25efcf8
  have hBridge2 : q11EdgeS004G005082E2AtanP3 = N3.frac (1061275528276185441884775906673609732164705012089923574305866390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea3d3b261277f1e2
  have hBridge3 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge10 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1061275528276185441884775906673609732164705012089923574305866390625 : Int) * (10200216348980791816225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E2AtanP3 * (q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E2AtanP3 * (q11EdgeS004G005082E2AtanDown ^ 2)) = q11EdgeS004G005082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2AtanDown ^ 2) 3 q11EdgeS004G005082E2AtanP3 q11EdgeS004G005082E2AtanP4 q11EdgeS004G005082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_85882d9dfad78879 : q11EdgeS004G005082E2AtanP5 = N3.frac (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanP5_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP5 = N3.frac (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85882d9dfad78879
  have hBridge2 : q11EdgeS004G005082E2AtanP4 = N3.frac (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe5e2daaf25efcf8
  have hBridge3 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge10 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10825239994295973356285841398529749838881856280403832918354327835421773378433279062890625 : Int) * (10200216348980791816225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E2AtanP4 * (q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E2AtanP4 * (q11EdgeS004G005082E2AtanDown ^ 2)) = q11EdgeS004G005082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2AtanDown ^ 2) 4 q11EdgeS004G005082E2AtanP4 q11EdgeS004G005082E2AtanP5 q11EdgeS004G005082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_60c5a8ba43da008e : q11EdgeS004G005082E2AtanP6 = N3.frac (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanP6_exact : (q11EdgeS004G005082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G005082E2AtanP6 = N3.frac (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_60c5a8ba43da008e
  have hBridge2 : q11EdgeS004G005082E2AtanP5 = N3.frac (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85882d9dfad78879
  have hBridge3 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100996120465 : Int) * (100996120465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10200216348980791816225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082E2AtanDown ^ 2) = (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanDown) := pow_two q11EdgeS004G005082E2AtanDown
  have hBridge10 : (q11EdgeS004G005082E2AtanDown ^ 2) = N3.frac (10200216348980791816225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110419789971458520974436324342534136876429363861133485520115062207864809625638717725287003278012262092275390625 : Int) * (10200216348980791816225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082E2AtanP5 * (q11EdgeS004G005082E2AtanDown ^ 2)) = N3.frac (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082E2AtanP5 * (q11EdgeS004G005082E2AtanDown ^ 2)) = q11EdgeS004G005082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082E2AtanDown ^ 2) 5 q11EdgeS004G005082E2AtanP5 q11EdgeS004G005082E2AtanP6 q11EdgeS004G005082E2AtanP5_exact hBridge19
def q11EdgeS004G005082E2AtanSeries : QI := ⟨((2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435 : Rat) / (9009 * 2 ^ 520)), ((2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G005082E2AtanShifted : QI := ⟨((4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082E2AtanPositive : QI := ⟨((4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082E2AtanValue : QI := ⟨((5782349837 : Rat) / 17179869184), ((185035194785 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b2e9f5f8182af2e5 : q11EdgeS004G005082E2AtanSeries.lo = N3.frac (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77dbc1e75c03f2e0 : q11EdgeS004G005082E2AtanSeries.hi = N3.frac (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanSeries_exact : atser q11EdgeS004G005082E2AtanRatio = q11EdgeS004G005082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082E2AtanRatio q11EdgeS004G005082E2AtanDown q11EdgeS004G005082E2AtanUp q11EdgeS004G005082E2AtanH0 q11EdgeS004G005082E2AtanP6 q11EdgeS004G005082E2AtanSeries
    q11EdgeS004G005082E2AtanDown_exact q11EdgeS004G005082E2AtanUp_exact q11EdgeS004G005082E2AtanH0_exact q11EdgeS004G005082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E2AtanDown = N3.frac (100996120465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082E2AtanUp = N3.frac (50498060233) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082E2AtanH0 = N3.frac (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f02e7cb303c2a11
  have hBridge7 : q11EdgeS004G005082E2AtanP6 = N3.frac (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_60c5a8ba43da008e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100996120465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100996120465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G005082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (100996120465 : Int) * (1784491572473536281190923261055589673792383788464845838724376634473839765688791564275748471286244739496092567980632224362593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (180226725822314548279706599338140977755945646499308647745461104507351192866612566525869283084065167207619908392563133918585350467765745 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanH0) = N3.frac (180226725822314548279706599338140977755945646499308647745461104507351192866612566525869283084065167207619908392563133918585350467765745) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100996120465 : Int) * (1126305746917896485400636129342516714062551688249670084986781430324137995951178393595223924111774605292517299116514436413965087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) = N3.frac (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) / (13 : Rat)) = N3.frac (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((180226725822314548279706599338140977755945646499308647745461104507351192866612566525869283084065167207619908392563133918585350467765745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanH0) - ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) / (13 : Rat))) = N3.frac (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((180226725822314548279706599338140977755945646499308647745461104507351192866612566525869283084065167207619908392563133918585350467765745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (113752510896141675903922760306708139299737429851752804899831765269641645036368895298248419888242806161050903704667930090976400624905875244140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2832449649005713508078773316932065456870536498840833949121053767346210863109122933288082933158589029008696853333199776789493759878303710750870999819548635087685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanH0) + ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) / (13 : Rat))) = N3.frac (2832449649005713508078773316932065456870536498840833949121053767346210863109122933288082933158589029008696853333199776789493759878303710750870999819548635087685) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50498060233 : Int) * 1099511627776 - (100996120465 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G005082E2AtanUp - q11EdgeS004G005082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2832449649005713508078773316932065456870536498840833949121053767346210863109122933288082933158589029008696853333199776789493759878303710750870999819548635087685 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanH0) + ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G005082E2AtanUp - q11EdgeS004G005082E2AtanDown)) = N3.frac (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G005082E2AtanSeries.lo = N3.frac (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e9f5f8182af2e5
  have hBridge52 : q11EdgeS004G005082E2AtanSeries.hi = N3.frac (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77dbc1e75c03f2e0
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanH0) - ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) / (13 : Rat))) = q11EdgeS004G005082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanH0) + ((q11EdgeS004G005082E2AtanDown * q11EdgeS004G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G005082E2AtanUp - q11EdgeS004G005082E2AtanDown)) = q11EdgeS004G005082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5cbfd4ceb7d374ca : q11EdgeS004G005082E2AtanShifted.lo = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_822d64a9af9fcf19 : q11EdgeS004G005082E2AtanShifted.hi = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanShifted_exact : atanS q11EdgeS004G005082E2AtanReduced = q11EdgeS004G005082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082E2AtanReduced q11EdgeS004G005082E2AtanRatio q11EdgeS004G005082E2AtanIndex q11EdgeS004G005082E2AtanSeries q11EdgeS004G005082E2AtanShifted
    q11EdgeS004G005082E2AtanIndex_exact q11EdgeS004G005082E2AtanRatio_exact q11EdgeS004G005082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082E2AtanSeries.lo = N3.frac (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2e9f5f8182af2e5
  have hBridge9 : q11EdgeS004G005082E2AtanSeries.hi = N3.frac (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77dbc1e75c03f2e0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2832449649005555847098671264569262619924751401359764513043279237958619696282459209968062525869705656698731748803860560236959090127197617459604880276460256181435 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082E2AtanSeries.lo) = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2832449649033837340768570090944582266313743134089323069788322492444301008158387907283110201630252866691195852501378657611966512143968801563765707981873003283269 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082E2AtanSeries.hi) = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082E2AtanShifted.lo = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cbfd4ceb7d374ca
  have hBridge21 : q11EdgeS004G005082E2AtanShifted.hi = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_822d64a9af9fcf19
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082E2AtanSeries.lo) = q11EdgeS004G005082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082E2AtanSeries.hi) = q11EdgeS004G005082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0f4239fb7e5145ec : q11EdgeS004G005082E2AtanPositive.lo = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dedbeb8490522a4 : q11EdgeS004G005082E2AtanPositive.hi = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082E2AtanPositive_exact : atanP q11EdgeS004G005082E2AtanMagnitude = q11EdgeS004G005082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082E2AtanMagnitude q11EdgeS004G005082E2AtanReduced q11EdgeS004G005082E2AtanShifted q11EdgeS004G005082E2AtanPositive
    q11EdgeS004G005082E2AtanReduced_exact q11EdgeS004G005082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E2AtanMagnitude = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hInt5 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (45939050856926778209 : Int) * 1 ≤ (1 : Int) * 131295595090000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85356544233073221791 rfl
  have hBridge8 : q11EdgeS004G005082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082E2AtanShifted.lo = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cbfd4ceb7d374ca
  have hBridge10 : q11EdgeS004G005082E2AtanShifted.hi = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_822d64a9af9fcf19
  have hBridge11 : q11EdgeS004G005082E2AtanPositive.lo = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f4239fb7e5145ec
  have hBridge12 : q11EdgeS004G005082E2AtanPositive.hi = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dedbeb8490522a4
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G005082E2AtanShifted.lo = q11EdgeS004G005082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G005082E2AtanShifted.hi = q11EdgeS004G005082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G005082E2AtanValue_exact : atanI q11EdgeS004G005082E2AtanArgument = q11EdgeS004G005082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082E2AtanArgument q11EdgeS004G005082E2AtanMagnitude q11EdgeS004G005082E2AtanPositive q11EdgeS004G005082E2AtanValue
    q11EdgeS004G005082E2AtanMagnitude_exact q11EdgeS004G005082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E2AtanArgument = N3.frac (45939050856926778209) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (45939050856926778209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45939050856926778209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082E2AtanPositive.lo = N3.frac (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f4239fb7e5145ec
  have hBridge10 : q11EdgeS004G005082E2AtanPositive.hi = N3.frac (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dedbeb8490522a4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (370070389568 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3186379970751579004581510585788044706035857064732560891430320167817017336869925119781051195043876707909314074366175272061873962658205729459932446410118707716075137647062810624 rfl
  have hInt13 : (4962824687797748086472791832327062988958534332184249078765839724774521353634274230800490780699580457799090091036565934955984008838512615169349259803562094532666658564008753399 : Int) * 1099511627776 < ((370070389568 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11558608022516592048892902403571875675124007031668424452797165799772017349034931412690638935838158567976854994286419067799145169452735023548785906116225484283924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS004G005082E2AtanPositive.lo) = N3.frac (370070389568) 1099511627776 := root129_rdn_cert (370070389568 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((370070389570 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3269039763111895333802409332611935026785198020322494426017291399118653071804820227870684075654251464275475427912382193647697197481523627581810963128740878327606546583789764607 rfl
  have hInt17 : (4962824687811233753573576033231640391698661741655991150031739190862183263838762707848816431057674050140530407952191097777180509848499986210750769896918319711357320671893473033 : Int) * 1099511627776 ≤ (370070389570 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11475948230156275719672003656747985354374666076078490918210194568470381614100036304601006055227783811610693640740212146213321934629417125426907389397603313672393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS004G005082E2AtanPositive.hi) = N3.frac (370070389570) 1099511627776 := root129_rup_cert (370070389570 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082E2AtanValue.lo = N3.frac (5782349837) (17179869184) := rfl
  have hBridge20 : q11EdgeS004G005082E2AtanValue.hi = N3.frac (185035194785) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (370070389568 : Int) * 17179869184 = (5782349837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082E2AtanPositive.lo) = q11EdgeS004G005082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (370070389570 : Int) * 549755813888 = (185035194785 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082E2AtanPositive.hi) = q11EdgeS004G005082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082E2 : EV := ⟨⟨((-112054181517 : Rat) / 1099511627776), ((-56027090757 : Rat) / 549755813888)⟩, ⟨((-972186560331 : Rat) / 2199023255552), ((-121523320041 : Rat) / 274877906944)⟩, ⟨((5782349837 : Rat) / 17179869184), ((185035194785 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G005082E2AtU_exact : edge q11EdgeS004G005082E2U q11EdgeS004G005082Y = q11EdgeS004G005082E2 := by
  refine q11Edge082_exact q11EdgeS004G005082E2U q11EdgeS004G005082Y q11EdgeS004G005082E2LogArgument q11EdgeS004G005082E2AtanArgument q11EdgeS004G005082E2LogValue q11EdgeS004G005082E2AtanValue q11EdgeS004G005082E2
    q11EdgeS004G005082E2LogArgument_exact q11EdgeS004G005082E2AtanArgument_exact q11EdgeS004G005082E2LogValue_exact q11EdgeS004G005082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082E2U = N3.frac (45939050856926778209) (216436121822655205000) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (216436121822655205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216436121822655204999 rfl
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (45939050856926778209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45939050856926778209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082E2LogValue.lo = N3.frac (-972186560331) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082E2LogValue.hi = N3.frac (-121523320041) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-972186560331 : Int) * (2199023255552 : Int) = (-972186560331 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) = N3.frac (-972186560331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-121523320041 : Int) * (274877906944 : Int) = (-121523320041 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) = N3.frac (-121523320041) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082E2AtanValue.lo = N3.frac (5782349837) (17179869184) := rfl
  have hBridge37 : q11EdgeS004G005082E2AtanValue.hi = N3.frac (185035194785) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-972186560331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3171209815883 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3171209815883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45939050856926778209 : Int) * (-3171209815883 : Int) * (475948065229504520887897948160000 : Int) = (-145682369009834541699375266493547 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) - (1 : Rat))) = N3.frac (-145682369009834541699375266493547) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5809912905633600108494848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (5782349837 : Int) * (5809912905633600108494848 : Int) = (1186245410730436719265625 : Int) * 43287224364531041 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.lo) = N3.frac (1186245410730436719265625) (5809912905633600108494848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5809912905633600108494848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-145682369009834541699375266493547 : Int) * 5809912905633600108494848 + (1186245410730436719265625 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (-48505144962797165657135266493547 : Int) * 475948065229504520887897948160000 * 5809912905633600108494848 := rfl
  have hBridge57 : ((q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.lo)) = N3.frac (-48505144962797165657135266493547) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-121523320041 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-396401226985 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) - (1 : Rat)) = N3.frac (-396401226985) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11898701630737613022197448704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (45939050856926778209 : Int) * (-396401226985 : Int) * (11898701630737613022197448704000 : Int) = (-3642059225242418113670112153973 : Int) * 216436121822655205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3642059225242418113670112153973) (11898701630737613022197448704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (185035194785 : Int) * (185917212980275203471835136 : Int) = (37959853143579124383828125 : Int) * 43287224364531041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.hi) = N3.frac (37959853143579124383828125) (185917212980275203471835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11898701630737613022197448704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (185917212980275203471835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11898701630737613022197448704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3642059225242418113670112153973 : Int) * 185917212980275203471835136 + (37959853143579124383828125 : Int) * 11898701630737613022197448704000) * (11898701630737613022197448704000 : Int) = (-1212628624053354153105112153973 : Int) * 11898701630737613022197448704000 * 185917212980275203471835136 := rfl
  have hBridge77 : ((q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.hi)) = N3.frac (-1212628624053354153105112153973) (11898701630737613022197448704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-112054181517 : Int) * 475948065229504520887897948160000 ≤ (-48505144962797165657135266493547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335897273748713120357082388758528 rfl
  have hInt80 : (-48505144962797165657135266493547 : Int) * 1099511627776 < ((-112054181517 : Int)+1) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140050791480791400530815559401471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.lo))) = N3.frac (-112054181517) 1099511627776 := root129_rdn_cert (-112054181517 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11898701630737613022197448704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-112054181514 : Int)-1) * 11898701630737613022197448704000 < (-1212628624053354153105112153973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2824420973928852006022731005951 rfl
  have hInt84 : (-1212628624053354153105112153973 : Int) * 1099511627776 ≤ (-112054181514 : Int) * 11898701630737613022197448704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9074280656808761016174717698048 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.hi))) = N3.frac (-112054181514) 1099511627776 := root129_rup_cert (-112054181514 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082E2.g.lo = N3.frac (-112054181517) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-112054181517 : Int) * 1099511627776 = (-112054181517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.lo))) = q11EdgeS004G005082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082E2.g.hi = N3.frac (-56027090757) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-112054181514 : Int) * 549755813888 = (-56027090757 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082E2AtanValue.hi))) = q11EdgeS004G005082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082E2.l.lo = N3.frac (-972186560331) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-972186560331 : Int) * 2199023255552 = (-972186560331 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.lo) = q11EdgeS004G005082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082E2.l.hi = N3.frac (-121523320041) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-121523320041 : Int) * 274877906944 = (-121523320041 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082E2LogValue.hi) = q11EdgeS004G005082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082E2.a.lo = N3.frac (5782349837) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5782349837 : Int) * 17179869184 = (5782349837 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS004G005082E2AtanValue.lo = q11EdgeS004G005082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082E2.a.hi = N3.frac (185035194785) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (185035194785 : Int) * 549755813888 = (185035194785 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G005082E2AtanValue.hi = q11EdgeS004G005082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082E2_exact : edge (q11EdgeS004G005082X - 2) q11EdgeS004G005082Y = q11EdgeS004G005082E2 := by
  rw [q11EdgeS004G005082E2U_exact]
  exact q11EdgeS004G005082E2AtU_exact

end Li2Lean.P0.Q11Data
end
