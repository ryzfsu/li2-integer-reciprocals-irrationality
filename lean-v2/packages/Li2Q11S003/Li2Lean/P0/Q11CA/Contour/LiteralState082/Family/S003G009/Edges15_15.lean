/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082E2U : Rat := ((1917632089790259037121 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082E2LogArgument : Rat := ((5071966254570080550257952897289410055968641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082E2AtanArgument : Rat := ((1917632089790259037121 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082E2U_exact : q11EdgeS003G009082X - 2 = q11EdgeS003G009082E2U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 1 - (2 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (1917632089790259037121 : Int) * 5053189428987880645000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082X - (2 : Rat)) = N3.frac (1917632089790259037121) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082E2U = N3.frac (1917632089790259037121) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1917632089790259037121 : Int) * 5053189428987880645000 = (1917632089790259037121 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X - (2 : Rat)) = q11EdgeS003G009082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082E2LogArgument_exact : q11EdgeS003G009082E2U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082E2LogArgument := by
  have hBridge1 : q11EdgeS003G009082E2U = N3.frac (1917632089790259037121) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917632089790259037121 : Int) * (1917632089790259037121 : Int) * (25534723405234863247855550288765616025000000 : Int) = (3677312831793356098035452897289410055968641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082E2U * q11EdgeS003G009082E2U) = N3.frac (3677312831793356098035452897289410055968641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2U ^ 2) = (q11EdgeS003G009082E2U * q11EdgeS003G009082E2U) := pow_two q11EdgeS003G009082E2U
  have hBridge8 : (q11EdgeS003G009082E2U ^ 2) = N3.frac (3677312831793356098035452897289410055968641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3677312831793356098035452897289410055968641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (5071966254570080550257952897289410055968641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082E2U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (5071966254570080550257952897289410055968641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082E2LogArgument = N3.frac (5071966254570080550257952897289410055968641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5071966254570080550257952897289410055968641 : Int) * 25534723405234863247855550288765616025000000 = (5071966254570080550257952897289410055968641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082E2U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082E2AtanArgument_exact : q11EdgeS003G009082E2U / q11EdgeS003G009082Y = q11EdgeS003G009082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G009082E2U = N3.frac (1917632089790259037121) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1917632089790259037121 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (1917632089790259037121 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082E2U / q11EdgeS003G009082Y) = N3.frac (1917632089790259037121) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082E2AtanArgument = N3.frac (1917632089790259037121) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1917632089790259037121 : Int) * 1180954454150000000000 = (1917632089790259037121 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082E2U / q11EdgeS003G009082Y) = q11EdgeS003G009082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082E2LogK : Int := -2
def q11EdgeS003G009082E2LogDown : Rat := ((873584692355 : Rat) / 1099511627776)
def q11EdgeS003G009082E2LogUp : Rat := ((218396173089 : Rat) / 274877906944)
def q11EdgeS003G009082E2LogY : Rat := ((-225926935421 : Rat) / 1973096320131)
theorem q11EdgeS003G009082E2LogK_exact : logRed q11EdgeS003G009082E2LogArgument = q11EdgeS003G009082E2LogK := by
  have hBridge1 : q11EdgeS003G009082E2LogArgument = N3.frac (5071966254570080550257952897289410055968641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8449633559644176114483594250930597359303039 : Int) * 5071966254570080550257952897289410055968641 + (1678352085427805558312251373685326928255112 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082E2LogArgument.num = (5071966254570080550257952897289410055968641 : Int) ∧ q11EdgeS003G009082E2LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-8449633559644176114483594250930597359303039) (1678352085427805558312251373685326928255112) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5071966254570080550257952897289410055968641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5071966254570080550257952897289410055968641 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5071966254570080550257952897289410055968641 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3191840425654357905981943786095702003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5071966254570080550257952897289410055968641 : Int) * 8 * (3191840425654357905981943786095702003125000 : Int) = (5071966254570080550257952897289410055968641 : Int) * 25534723405234863247855550288765616025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G009082E2LogArgument / pow2z (-3 : Int)) = N3.frac (5071966254570080550257952897289410055968641) (3191840425654357905981943786095702003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3191840425654357905981943786095702003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3191840425654357905981943786095702003124999 rfl
  have hInt42 : (4 : Int) * 3191840425654357905981943786095702003125000 < (5071966254570080550257952897289410055968641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2448537061092810026846083547485422155405922 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G009082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5071966254570080550257952897289410055968641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G009082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G009082E2LogDown_exact : rdn (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK) = q11EdgeS003G009082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G009082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G009082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G009082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G009082E2LogArgument = N3.frac (5071966254570080550257952897289410055968641) (25534723405234863247855550288765616025000000) := rfl
  have hInt11 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5071966254570080550257952897289410055968641 : Int) * 4 * (6383680851308715811963887572191404006250000 : Int) = (5071966254570080550257952897289410055968641 : Int) * 25534723405234863247855550288765616025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK) = N3.frac (5071966254570080550257952897289410055968641) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6383680851308715811963887572191404006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (873584692355 : Int) * 6383680851308715811963887572191404006250000 ≤ (5071966254570080550257952897289410055968641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4262263156962813665579066829402983101822416 rfl
  have hInt19 : (5071966254570080550257952897289410055968641 : Int) * 1099511627776 < ((873584692355 : Int)+1) * 6383680851308715811963887572191404006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2121417694345902146384820742788420904427583 rfl
  have hBridge20 : (rdn (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK)) = N3.frac (873584692355) 1099511627776 := root129_rdn_cert (873584692355 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G009082E2LogDown = N3.frac (873584692355) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (873584692355 : Int) * 1099511627776 = (873584692355 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK)) = q11EdgeS003G009082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G009082E2LogUp_exact : rup (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK) = q11EdgeS003G009082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G009082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G009082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G009082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G009082E2LogArgument = N3.frac (5071966254570080550257952897289410055968641) (25534723405234863247855550288765616025000000) := rfl
  have hInt18 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5071966254570080550257952897289410055968641 : Int) * 4 * (6383680851308715811963887572191404006250000 : Int) = (5071966254570080550257952897289410055968641 : Int) * 25534723405234863247855550288765616025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK) = N3.frac (5071966254570080550257952897289410055968641) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6383680851308715811963887572191404006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((873584692356 : Int)-1) * 6383680851308715811963887572191404006250000 < (5071966254570080550257952897289410055968641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4262263156962813665579066829402983101822415 rfl
  have hInt26 : (5071966254570080550257952897289410055968641 : Int) * 1099511627776 ≤ (873584692356 : Int) * 6383680851308715811963887572191404006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2121417694345902146384820742788420904427584 rfl
  have hBridge27 : (rup (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK)) = N3.frac (873584692356) 1099511627776 := root129_rup_cert (873584692356 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G009082E2LogUp = N3.frac (218396173089) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (873584692356 : Int) * 274877906944 = (218396173089 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G009082E2LogArgument / pow2z q11EdgeS003G009082E2LogK)) = q11EdgeS003G009082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G009082E2LogY_exact : logCoordinate q11EdgeS003G009082E2LogDown = q11EdgeS003G009082E2LogY := by
  have hBridge1 : q11EdgeS003G009082E2LogDown = N3.frac (873584692355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((873584692355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-225926935421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082E2LogDown - (1 : Rat)) = N3.frac (-225926935421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((873584692355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1973096320131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082E2LogDown + (1 : Rat)) = N3.frac (1973096320131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-225926935421 : Int) * 1099511627776 * (1973096320131 : Int) = (-225926935421 : Int) * 1099511627776 * (1973096320131 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082E2LogDown - (1 : Rat)) / (q11EdgeS003G009082E2LogDown + (1 : Rat))) = N3.frac (-225926935421) (1973096320131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082E2LogDown = ((q11EdgeS003G009082E2LogDown - (1 : Rat)) / (q11EdgeS003G009082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082E2LogDown = N3.frac (-225926935421) (1973096320131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt23 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-225926935421 : Int) * 1973096320131 = (-225926935421 : Int) * 1973096320131 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082E2LogDown = q11EdgeS003G009082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082E2LogH0 : Rat := ((31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612 : Rat) / 31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035)
def q11EdgeS003G009082E2LogH1 : Rat := ((2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297 : Rat) / 8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435)
def q11EdgeS003G009082E2LogH2 : Rat := ((416943842189674761193061874051534618708327464960400424179490363872274979872 : Rat) / 2065179303328352075010476842467249198938759197952219923157485857745667249835)
def q11EdgeS003G009082E2LogH3 : Rat := ((15312513151142826015352029927131155498196719445141 : Rat) / 106094088625519060102484392135070998881526364859447)
def q11EdgeS003G009082E2LogH4 : Rat := ((437207947424221740752060 : Rat) / 3893109088514493635857161)
def q11EdgeS003G009082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082E2LogP1 : Rat := ((51042980148724704447241 : Rat) / 3893109088514493635857161)
def q11EdgeS003G009082E2LogP2 : Rat := ((2605385822463104251331904549279186883352512081 : Rat) / 15156298375074151443212056019295856983075194979921)
def q11EdgeS003G009082E2LogP3 : Rat := ((132986656815753017455506468595466868820957412211699087800609879618521 : Rat) / 59005122952238630714585052641921405683964548512920569233071024507019064281)
def q11EdgeS003G009082E2LogP4 : Rat := ((6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561 : Rat) / 229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241)
def q11EdgeS003G009082E2LogP5 : Rat := ((346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201 : Rat) / 894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801)
def q11EdgeS003G009082E2LogP6 : Rat := ((17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441 : Rat) / 3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961)
theorem q11EdgeS003G009082E2LogH6_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 6 0 = q11EdgeS003G009082E2LogH6 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082E2LogH5_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 5 1 = q11EdgeS003G009082E2LogH5 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51042980148724704447241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3893109088514493635857161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH6)) = q11EdgeS003G009082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 5 0 q11EdgeS003G009082E2LogH6 q11EdgeS003G009082E2LogH5 q11EdgeS003G009082E2LogH6_exact hBridge32
theorem q11EdgeS003G009082E2LogH4_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 4 2 = q11EdgeS003G009082E2LogH4 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH4 = N3.frac (437207947424221740752060) (3893109088514493635857161) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51042980148724704447241 : Int) * (1 : Int) * (3893109088514493635857161 : Int) = (4640270922611336767931 : Int) * 3893109088514493635857161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH5) = N3.frac (4640270922611336767931) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3893109088514493635857161 + (4640270922611336767931 : Int) * 9) * (3893109088514493635857161 : Int) = (437207947424221740752060 : Int) * 9 * 3893109088514493635857161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH5)) = N3.frac (437207947424221740752060) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (437207947424221740752060 : Int) * 3893109088514493635857161 = (437207947424221740752060 : Int) * 3893109088514493635857161 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH5)) = q11EdgeS003G009082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 4 1 q11EdgeS003G009082E2LogH5 q11EdgeS003G009082E2LogH4 q11EdgeS003G009082E2LogH5_exact hBridge32
theorem q11EdgeS003G009082E2LogH3_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 3 3 = q11EdgeS003G009082E2LogH3 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH3 = N3.frac (15312513151142826015352029927131155498196719445141) (106094088625519060102484392135070998881526364859447) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E2LogH4 = N3.frac (437207947424221740752060) (3893109088514493635857161) := rfl
  have hInt19 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15156298375074151443212056019295856983075194979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51042980148724704447241 : Int) * (437207947424221740752060 : Int) * (15156298375074151443212056019295856983075194979921 : Int) = (22316396581239224591424843976471216445932066460 : Int) * 3893109088514493635857161 * 3893109088514493635857161 := rfl
  have hBridge23 : ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH4) = N3.frac (22316396581239224591424843976471216445932066460) (15156298375074151443212056019295856983075194979921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15156298375074151443212056019295856983075194979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106094088625519060102484392135070998881526364859447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15156298375074151443212056019295856983075194979921 + (22316396581239224591424843976471216445932066460 : Int) * 7) * (106094088625519060102484392135070998881526364859447 : Int) = (15312513151142826015352029927131155498196719445141 : Int) * 7 * 15156298375074151443212056019295856983075194979921 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH4)) = N3.frac (15312513151142826015352029927131155498196719445141) (106094088625519060102484392135070998881526364859447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106094088625519060102484392135070998881526364859447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106094088625519060102484392135070998881526364859447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15312513151142826015352029927131155498196719445141 : Int) * 106094088625519060102484392135070998881526364859447 = (15312513151142826015352029927131155498196719445141 : Int) * 106094088625519060102484392135070998881526364859447 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH4)) = q11EdgeS003G009082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 3 2 q11EdgeS003G009082E2LogH4 q11EdgeS003G009082E2LogH3 q11EdgeS003G009082E2LogH4_exact hBridge32
theorem q11EdgeS003G009082E2LogH2_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 2 4 = q11EdgeS003G009082E2LogH2 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH2 = N3.frac (416943842189674761193061874051534618708327464960400424179490363872274979872) (2065179303328352075010476842467249198938759197952219923157485857745667249835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E2LogH3 = N3.frac (15312513151142826015352029927131155498196719445141) (106094088625519060102484392135070998881526364859447) := rfl
  have hInt19 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106094088625519060102484392135070998881526364859447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (413035860665670415002095368493449839787751839590443984631497171549133449967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51042980148724704447241 : Int) * (15312513151142826015352029927131155498196719445141 : Int) * (413035860665670415002095368493449839787751839590443984631497171549133449967 : Int) = (781596304800869238193301111616955784115125073991287909598638464628305981 : Int) * 3893109088514493635857161 * 106094088625519060102484392135070998881526364859447 := rfl
  have hBridge23 : ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH3) = N3.frac (781596304800869238193301111616955784115125073991287909598638464628305981) (413035860665670415002095368493449839787751839590443984631497171549133449967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (413035860665670415002095368493449839787751839590443984631497171549133449967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2065179303328352075010476842467249198938759197952219923157485857745667249835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 413035860665670415002095368493449839787751839590443984631497171549133449967 + (781596304800869238193301111616955784115125073991287909598638464628305981 : Int) * 5) * (2065179303328352075010476842467249198938759197952219923157485857745667249835 : Int) = (416943842189674761193061874051534618708327464960400424179490363872274979872 : Int) * 5 * 413035860665670415002095368493449839787751839590443984631497171549133449967 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH3)) = N3.frac (416943842189674761193061874051534618708327464960400424179490363872274979872) (2065179303328352075010476842467249198938759197952219923157485857745667249835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2065179303328352075010476842467249198938759197952219923157485857745667249835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2065179303328352075010476842467249198938759197952219923157485857745667249835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (416943842189674761193061874051534618708327464960400424179490363872274979872 : Int) * 2065179303328352075010476842467249198938759197952219923157485857745667249835 = (416943842189674761193061874051534618708327464960400424179490363872274979872 : Int) * 2065179303328352075010476842467249198938759197952219923157485857745667249835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH3)) = q11EdgeS003G009082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 2 3 q11EdgeS003G009082E2LogH3 q11EdgeS003G009082E2LogH2 q11EdgeS003G009082E2LogH3_exact hBridge32
theorem q11EdgeS003G009082E2LogH1_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 1 5 = q11EdgeS003G009082E2LogH1 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH1 = N3.frac (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297) (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E2LogH2 = N3.frac (416943842189674761193061874051534618708327464960400424179490363872274979872) (2065179303328352075010476842467249198938759197952219923157485857745667249835) := rfl
  have hInt19 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2065179303328352075010476842467249198938759197952219923157485857745667249835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51042980148724704447241 : Int) * (416943842189674761193061874051534618708327464960400424179490363872274979872 : Int) * (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) = (21282056260020574742838705015436144454782737153255678610422251617248847700322738576669292160933152 : Int) * 3893109088514493635857161 * 2065179303328352075010476842467249198938759197952219923157485857745667249835 := rfl
  have hBridge23 : ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH2) = N3.frac (21282056260020574742838705015436144454782737153255678610422251617248847700322738576669292160933152) (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 + (21282056260020574742838705015436144454782737153255678610422251617248847700322738576669292160933152 : Int) * 3) * (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) = (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297 : Int) * 3 * 8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH2)) = N3.frac (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297) (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297 : Int) * 8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 = (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297 : Int) * 8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH2)) = q11EdgeS003G009082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 1 4 q11EdgeS003G009082E2LogH2 q11EdgeS003G009082E2LogH1 q11EdgeS003G009082E2LogH2_exact hBridge32
theorem q11EdgeS003G009082E2LogH0_exact : hsum (q11EdgeS003G009082E2LogY ^ 2) 0 6 = q11EdgeS003G009082E2LogH0 := by
  have hBridge1 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt2 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge6 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge8 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082E2LogH0 = N3.frac (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612) (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082E2LogH1 = N3.frac (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297) (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435) := rfl
  have hInt19 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51042980148724704447241 : Int) * (2701271494659899814660607940040422372948634783343351853735334853444505754674609400129734687414539297 : Int) * (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) = (137880947278241177716775663019566507725156227436880899659940126169573835181603388098286142631345916753667613576659057729577 : Int) * 3893109088514493635857161 * 8039968315199637719753307705074958685481556138570288525374737805481770720922859984659196185760818435 := rfl
  have hBridge23 : ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH1) = N3.frac (137880947278241177716775663019566507725156227436880899659940126169573835181603388098286142631345916753667613576659057729577) (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 + (137880947278241177716775663019566507725156227436880899659940126169573835181603388098286142631345916753667613576659057729577 : Int) * 1) * (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) = (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612 : Int) * 1 * 31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH1)) = N3.frac (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612) (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612 : Int) * 31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 = (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612 : Int) * 31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082E2LogY ^ 2) * q11EdgeS003G009082E2LogH1)) = q11EdgeS003G009082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 0 5 q11EdgeS003G009082E2LogH1 q11EdgeS003G009082E2LogH0 q11EdgeS003G009082E2LogH1_exact hBridge32
theorem q11EdgeS003G009082E2LogP0_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082E2LogP0 := by
  have hBridge1 : q11EdgeS003G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082E2LogP1_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082E2LogP1 := by
  have hBridge1 : q11EdgeS003G009082E2LogP1 = N3.frac (51042980148724704447241) (3893109088514493635857161) := rfl
  have hBridge2 : q11EdgeS003G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt4 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge8 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge10 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51042980148724704447241 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1 * 3893109088514493635857161 := rfl
  have hBridge15 : (q11EdgeS003G009082E2LogP0 * (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51042980148724704447241 : Int) * 3893109088514493635857161 = (51042980148724704447241 : Int) * 3893109088514493635857161 := rfl
  have hBridge19 : (q11EdgeS003G009082E2LogP0 * (q11EdgeS003G009082E2LogY ^ 2)) = q11EdgeS003G009082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 0 q11EdgeS003G009082E2LogP0 q11EdgeS003G009082E2LogP1 q11EdgeS003G009082E2LogP0_exact hBridge19
theorem q11EdgeS003G009082E2LogP2_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082E2LogP2 := by
  have hBridge1 : q11EdgeS003G009082E2LogP2 = N3.frac (2605385822463104251331904549279186883352512081) (15156298375074151443212056019295856983075194979921) := rfl
  have hBridge2 : q11EdgeS003G009082E2LogP1 = N3.frac (51042980148724704447241) (3893109088514493635857161) := rfl
  have hBridge3 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt4 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge8 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge10 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge9.trans hBridge8
  have hInt11 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15156298375074151443212056019295856983075194979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51042980148724704447241 : Int) * (51042980148724704447241 : Int) * (15156298375074151443212056019295856983075194979921 : Int) = (2605385822463104251331904549279186883352512081 : Int) * 3893109088514493635857161 * 3893109088514493635857161 := rfl
  have hBridge15 : (q11EdgeS003G009082E2LogP1 * (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (2605385822463104251331904549279186883352512081) (15156298375074151443212056019295856983075194979921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15156298375074151443212056019295856983075194979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15156298375074151443212056019295856983075194979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2605385822463104251331904549279186883352512081 : Int) * 15156298375074151443212056019295856983075194979921 = (2605385822463104251331904549279186883352512081 : Int) * 15156298375074151443212056019295856983075194979921 := rfl
  have hBridge19 : (q11EdgeS003G009082E2LogP1 * (q11EdgeS003G009082E2LogY ^ 2)) = q11EdgeS003G009082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 1 q11EdgeS003G009082E2LogP1 q11EdgeS003G009082E2LogP2 q11EdgeS003G009082E2LogP1_exact hBridge19
theorem q11EdgeS003G009082E2LogP3_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082E2LogP3 := by
  have hBridge1 : q11EdgeS003G009082E2LogP3 = N3.frac (132986656815753017455506468595466868820957412211699087800609879618521) (59005122952238630714585052641921405683964548512920569233071024507019064281) := rfl
  have hBridge2 : q11EdgeS003G009082E2LogP2 = N3.frac (2605385822463104251331904549279186883352512081) (15156298375074151443212056019295856983075194979921) := rfl
  have hBridge3 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt4 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge8 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge10 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge9.trans hBridge8
  have hInt11 : (15156298375074151443212056019295856983075194979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59005122952238630714585052641921405683964548512920569233071024507019064281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2605385822463104251331904549279186883352512081 : Int) * (51042980148724704447241 : Int) * (59005122952238630714585052641921405683964548512920569233071024507019064281 : Int) = (132986656815753017455506468595466868820957412211699087800609879618521 : Int) * 15156298375074151443212056019295856983075194979921 * 3893109088514493635857161 := rfl
  have hBridge15 : (q11EdgeS003G009082E2LogP2 * (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (132986656815753017455506468595466868820957412211699087800609879618521) (59005122952238630714585052641921405683964548512920569233071024507019064281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59005122952238630714585052641921405683964548512920569233071024507019064281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59005122952238630714585052641921405683964548512920569233071024507019064281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132986656815753017455506468595466868820957412211699087800609879618521 : Int) * 59005122952238630714585052641921405683964548512920569233071024507019064281 = (132986656815753017455506468595466868820957412211699087800609879618521 : Int) * 59005122952238630714585052641921405683964548512920569233071024507019064281 := rfl
  have hBridge19 : (q11EdgeS003G009082E2LogP2 * (q11EdgeS003G009082E2LogY ^ 2)) = q11EdgeS003G009082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 2 q11EdgeS003G009082E2LogP2 q11EdgeS003G009082E2LogP3 q11EdgeS003G009082E2LogP2_exact hBridge19
theorem q11EdgeS003G009082E2LogP4_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082E2LogP4 := by
  have hBridge1 : q11EdgeS003G009082E2LogP4 = N3.frac (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561) (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241) := rfl
  have hBridge2 : q11EdgeS003G009082E2LogP3 = N3.frac (132986656815753017455506468595466868820957412211699087800609879618521) (59005122952238630714585052641921405683964548512920569233071024507019064281) := rfl
  have hBridge3 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt4 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge8 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge10 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge9.trans hBridge8
  have hInt11 : (59005122952238630714585052641921405683964548512920569233071024507019064281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132986656815753017455506468595466868820957412211699087800609879618521 : Int) * (51042980148724704447241 : Int) * (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 : Int) = (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561 : Int) * 59005122952238630714585052641921405683964548512920569233071024507019064281 * 3893109088514493635857161 := rfl
  have hBridge15 : (q11EdgeS003G009082E2LogP3 * (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561) (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561 : Int) * 229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 = (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561 : Int) * 229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 := rfl
  have hBridge19 : (q11EdgeS003G009082E2LogP3 * (q11EdgeS003G009082E2LogY ^ 2)) = q11EdgeS003G009082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 3 q11EdgeS003G009082E2LogP3 q11EdgeS003G009082E2LogP4 q11EdgeS003G009082E2LogP3_exact hBridge19
theorem q11EdgeS003G009082E2LogP5_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082E2LogP5 := by
  have hBridge1 : q11EdgeS003G009082E2LogP5 = N3.frac (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201) (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801) := rfl
  have hBridge2 : q11EdgeS003G009082E2LogP4 = N3.frac (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561) (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241) := rfl
  have hBridge3 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt4 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge8 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge10 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge9.trans hBridge8
  have hInt11 : (229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6788035283891746185270603005500271467655027100682430310769520238358802125352731813250950561 : Int) * (51042980148724704447241 : Int) * (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 : Int) = (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201 : Int) * 229713380434275363421523077287855962442330175387722529296421080156622020597795999561691319593166241 * 3893109088514493635857161 := rfl
  have hBridge15 : (q11EdgeS003G009082E2LogP4 * (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201) (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201 : Int) * 894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 = (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201 : Int) * 894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 := rfl
  have hBridge19 : (q11EdgeS003G009082E2LogP4 * (q11EdgeS003G009082E2LogY ^ 2)) = q11EdgeS003G009082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 4 q11EdgeS003G009082E2LogP4 q11EdgeS003G009082E2LogP5 q11EdgeS003G009082E2LogP4_exact hBridge19
theorem q11EdgeS003G009082E2LogP6_exact : (q11EdgeS003G009082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082E2LogP6 := by
  have hBridge1 : q11EdgeS003G009082E2LogP6 = N3.frac (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441) (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961) := rfl
  have hBridge2 : q11EdgeS003G009082E2LogP5 = N3.frac (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201) (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801) := rfl
  have hBridge3 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hInt4 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge8 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge10 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge9.trans hBridge8
  have hInt11 : (894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346481550244529264074087291648218294059234199929177667830477027642279293999130275700616960328123808793527323852201 : Int) * (51042980148724704447241 : Int) * (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 : Int) = (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441 : Int) * 894299249122064876335503828195187789475193379623090336854690226967146956724859220850199717559448346077631921685174003301801 * 3893109088514493635857161 := rfl
  have hBridge15 : (q11EdgeS003G009082E2LogP5 * (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441) (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441 : Int) * 3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 = (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441 : Int) * 3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 := rfl
  have hBridge19 : (q11EdgeS003G009082E2LogP5 * (q11EdgeS003G009082E2LogY ^ 2)) = q11EdgeS003G009082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2LogY ^ 2) 5 q11EdgeS003G009082E2LogP5 q11EdgeS003G009082E2LogP6 q11EdgeS003G009082E2LogP5_exact hBridge19
def q11EdgeS003G009082E2LogPositive : QI := ⟨((-444288092353 : Rat) / 274877906944), ((-1777152369407 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082E2LogPositive_exact : logPos q11EdgeS003G009082E2LogArgument q11EdgeS003G009082E2LogK = q11EdgeS003G009082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082E2LogArgument q11EdgeS003G009082E2LogK q11EdgeS003G009082E2LogDown q11EdgeS003G009082E2LogUp q11EdgeS003G009082E2LogY q11EdgeS003G009082E2LogH0 q11EdgeS003G009082E2LogP6 q11EdgeS003G009082E2LogPositive
    q11EdgeS003G009082E2LogDown_exact q11EdgeS003G009082E2LogUp_exact q11EdgeS003G009082E2LogY_exact q11EdgeS003G009082E2LogH0_exact q11EdgeS003G009082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E2LogDown = N3.frac (873584692355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082E2LogUp = N3.frac (218396173089) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082E2LogY = N3.frac (-225926935421) (1973096320131) := rfl
  have hBridge7 : q11EdgeS003G009082E2LogH0 = N3.frac (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612) (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035) := rfl
  have hBridge8 : q11EdgeS003G009082E2LogP6 = N3.frac (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441) (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (873584692355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873584692354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1973096320131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973096320130 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-225926935421 : Int) * 1 < (0 : Int) * 1973096320131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225926935420 rfl
  have hBridge16 : q11EdgeS003G009082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082E2LogY) = N3.frac (225926935421) (1973096320131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-225926935421) (1973096320131))
  have hInt18 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-225926935421 : Int) * (31438354666550511849459409649851139139356924514245042689574098070019717320551676117855276257212038029470784872557749173292612 : Int) * (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) = (-7102771124492251479447311317722702534600777404199011554296795404659665411276953686371996983987258701388042108708538312567596089260409652 : Int) * 1973096320131 * 31300473719272270671742633986831572631631768286808161789914157943850143485370072729756990114580692112717117258981090115563035 := rfl
  have hBridge22 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0) = N3.frac (-7102771124492251479447311317722702534600777404199011554296795404659665411276953686371996983987258701388042108708538312567596089260409652) (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7102771124492251479447311317722702534600777404199011554296795404659665411276953686371996983987258701388042108708538312567596089260409652 : Int) * (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) = (-14205542248984502958894622635445405069201554808398023108593590809319330822553907372743993967974517402776084217417076625135192178520819304 : Int) * 1 * 61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) = N3.frac (-14205542248984502958894622635445405069201554808398023108593590809319330822553907372743993967974517402776084217417076625135192178520819304) (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6869541095388022292970675064788443072305373980655989858887636124862143339931776432736078817475104016064198189424920564729356473752996019318045935519662399671891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225926935421 : Int) * (17685450891030868492087853577524152533601422397686380020007414734427676611079908885091337732166890686571425613121787323436687320486227441 : Int) * (6869541095388022292970675064788443072305373980655989858887636124862143339931776432736078817475104016064198189424920564729356473752996019318045935519662399671891 : Int) = (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * 1973096320131 * 3481604534608798063612486246213873316661680548962409350078540767843434272557097741194458775017445634147709936102648330467673034057319032380810046961 := rfl
  have hBridge32 : ((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) = N3.frac (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661) (6869541095388022292970675064788443072305373980655989858887636124862143339931776432736078817475104016064198189424920564729356473752996019318045935519662399671891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1973096320131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-225926935421 : Int) * (-225926935421 : Int) * (3893109088514493635857161 : Int) = (51042980148724704447241 : Int) * 1973096320131 * 1973096320131 := rfl
  have hBridge37 : (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) = N3.frac (51042980148724704447241) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082E2LogY ^ 2) = (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogY) := pow_two q11EdgeS003G009082E2LogY
  have hBridge39 : (q11EdgeS003G009082E2LogY ^ 2) = N3.frac (51042980148724704447241) (3893109088514493635857161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3893109088514493635857161 - (51042980148724704447241 : Int) * 1) * (3893109088514493635857161 : Int) = (3842066108365768931409920 : Int) * 1 * 3893109088514493635857161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2)) = N3.frac (3842066108365768931409920) (3893109088514493635857161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6869541095388022292970675064788443072305373980655989858887636124862143339931776432736078817475104016064198189424920564729356473752996019318045935519662399671891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3893109088514493635857161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6779473788823917011158086912595328442236052680900617645358802062171427830878023350242687236009720147421056266026915838786460065977631550374882764586118304235520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3842066108365768931409920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * 3893109088514493635857161 * (6779473788823917011158086912595328442236052680900617645358802062171427830878023350242687236009720147421056266026915838786460065977631550374882764586118304235520 : Int) = (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * 6869541095388022292970675064788443072305373980655989858887636124862143339931776432736078817475104016064198189424920564729356473752996019318045935519662399671891 * (3842066108365768931409920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))) = N3.frac (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661) (6779473788823917011158086912595328442236052680900617645358802062171427830878023350242687236009720147421056266026915838786460065977631550374882764586118304235520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6779473788823917011158086912595328442236052680900617645358802062171427830878023350242687236009720147421056266026915838786460065977631550374882764586118304235520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * (3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 : Int) = (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * 1 * 6779473788823917011158086912595328442236052680900617645358802062171427830878023350242687236009720147421056266026915838786460065977631550374882764586118304235520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2)))) = N3.frac (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661) (3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G009082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G009082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G009082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G009082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((218396173089 : Int) * 1099511627776 - (873584692355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082E2LogUp - q11EdgeS003G009082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (873584692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (873584692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (873584692355 : Int) = (1 : Int) * 1099511627776 * (873584692355 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082E2LogUp - q11EdgeS003G009082E2LogDown) / q11EdgeS003G009082E2LogDown) = N3.frac (1) (873584692355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4745631652176741907810660838816729909565236876630432351751161443519999481614616345169881065206804103194739386218841087150522046184342085262417935210282812964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14205542248984502958894622635445405069201554808398023108593590809319330822553907372743993967974517402776084217417076625135192178520819304 : Int) * 3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 - (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * 61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585) * (4745631652176741907810660838816729909565236876630432351751161443519999481614616345169881065206804103194739386218841087150522046184342085262417935210282812964864 : Int) = (-1091572648521221912491974479760288882935255735877059261556854064792191747007804102521711045096737985505980152743120591000710158482480656536114486970085780584639 : Int) * 61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 * 3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) = N3.frac (-1091572648521221912491974479760288882935255735877059261556854064792191747007804102521711045096737985505980152743120591000710158482480656536114486970085780584639) (4745631652176741907810660838816729909565236876630432351751161443519999481614616345169881065206804103194739386218841087150522046184342085262417935210282812964864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4745631652176741907810660838816729909565236876630432351751161443519999481614616345169881065206804103194739386218841087150522046184342085262417935210282812964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2262893510902758554368334216507306055815332830729690719485836717376708737189586803994122059443857242200250332936687987876187346546336214667519538502828032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1091572648521221912491974479760288882935255735877059261556854064792191747007804102521711045096737985505980152743120591000710158482480656536114486970085780584639 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 4745631652176741907810660838816729909565236876630432351751161443519999481614616345169881065206804103194739386218841087150522046184342085262417935210282812964864) * (2262893510902758554368334216507306055815332830729690719485836717376708737189586803994122059443857242200250332936687987876187346546336214667519538502828032000000000000000000000 : Int) = (-3657538913672403960318305087122500829176632012570727766339115128644117638034069880009804873904581753279052763449069219449094818770997405923789701897141530570542247089784807627 : Int) * 4745631652176741907810660838816729909565236876630432351751161443519999481614616345169881065206804103194739386218841087150522046184342085262417935210282812964864 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogK : Rat) * L2.hi)) = N3.frac (-3657538913672403960318305087122500829176632012570727766339115128644117638034069880009804873904581753279052763449069219449094818770997405923789701897141530570542247089784807627) (2262893510902758554368334216507306055815332830729690719485836717376708737189586803994122059443857242200250332936687987876187346546336214667519538502828032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14205542248984502958894622635445405069201554808398023108593590809319330822553907372743993967974517402776084217417076625135192178520819304 : Int) * 3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 + (3995619721349197933929476144667803026526722090595833758591479876646205559106522707752594769501769706539388826399671374830176896037661437382725087661 : Int) * 61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585) * (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 : Int) = (-1819287747516723628786994542575477249550309812337974066171976217113559338921991211593687969191717866918958662608017170477985131054926935378681724909023583898647 : Int) * 61758849513853192397683986564522589471560293616537650219216107349388239433100033137799351216953707655665239931470018217532321891669957585 * 3389736894411958505579043456297664221118026340450308822679401031085713915439011675121343618004860073710528133013457919393230032988815775187441382293059152117760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) = N3.frac (-1819287747516723628786994542575477249550309812337974066171976217113559338921991211593687969191717866918958662608017170477985131054926935378681724909023583898647) (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873584692355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1819287747516723628786994542575477249550309812337974066171976217113559338921991211593687969191717866918958662608017170477985131054926935378681724909023583898647 : Int) * 873584692355 + (1 : Int) * 7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440) * (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 : Int) = (-1819287747507669685699187909264134365763642192817681018426263175280796615531798648940770816006493692842821396257014647695959505132407023738014680295791553514519 : Int) * 7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 * 873584692355 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogUp - q11EdgeS003G009082E2LogDown) / q11EdgeS003G009082E2LogDown)) = N3.frac (-1819287747507669685699187909264134365763642192817681018426263175280796615531798648940770816006493692842821396257014647695959505132407023738014680295791553514519) (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (754297836967586184789444738835768685271777610243230239828612239125569579063195601331374019814619080733416777645562662625395782182112071555839846167609344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1819287747507669685699187909264134365763642192817681018426263175280796615531798648940770816006493692842821396257014647695959505132407023738014680295791553514519 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440) * (754297836967586184789444738835768685271777610243230239828612239125569579063195601331374019814619080733416777645562662625395782182112071555839846167609344000000000000000000000 : Int) = (-1219179637888159626183112645556603290496943861097120088944972568653312357337665316416110000048108169327107267992244879582180049133262733993574889187497237916409393739448519271 : Int) * 7909386086961236513017768064694549849275394794384053919585269072533332469357693908616468442011340171991232310364735145250870076973903475437363225350471354941440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogUp - q11EdgeS003G009082E2LogDown) / q11EdgeS003G009082E2LogDown)) + ((q11EdgeS003G009082E2LogK : Rat) * L2.lo)) = N3.frac (-1219179637888159626183112645556603290496943861097120088944972568653312357337665316416110000048108169327107267992244879582180049133262733993574889187497237916409393739448519271) (754297836967586184789444738835768685271777610243230239828612239125569579063195601331374019814619080733416777645562662625395782182112071555839846167609344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2262893510902758554368334216507306055815332830729690719485836717376708737189586803994122059443857242200250332936687987876187346546336214667519538502828032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1777152369412 : Int) * 2262893510902758554368334216507306055815332830729690719485836717376708737189586803994122059443857242200250332936687987876187346546336214667519538502828032000000000000000000000 ≤ (-3657538913672403960318305087122500829176632012570727766339115128644117638034069880009804873904581753279052763449069219449094818770997405923789701897141530570542247089784807627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1869199602028438418029177497366683687671206335720705146404697276604048255688883514422900512531505854699748289353070450967481377625975511473720532503985091333907344482210152448 rfl
  have hInt115 : (-3657538913672403960318305087122500829176632012570727766339115128644117638034069880009804873904581753279052763449069219449094818770997405923789701897141530570542247089784807627 : Int) * 1099511627776 < ((-1777152369412 : Int)+1) * 2262893510902758554368334216507306055815332830729690719485836717376708737189586803994122059443857242200250332936687987876187346546336214667519538502828032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393693908874320136339156719140622368144126495008985573081139440772660481500703289571221546912351387500502043583617536908705968920360703193799005998842940666092655517789847551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogK : Rat) * L2.hi))) = N3.frac (-1777152369412) 1099511627776 := root129_rdn_cert (-1777152369412 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (754297836967586184789444738835768685271777610243230239828612239125569579063195601331374019814619080733416777645562662625395782182112071555839846167609344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1777152369407 : Int)-1) * 754297836967586184789444738835768685271777610243230239828612239125569579063195601331374019814619080733416777645562662625395782182112071555839846167609344000000000000000000000 < (-1219179637888159626183112645556603290496943861097120088944972568653312357337665316416110000048108169327107267992244879582180049133262733993574889187497237916409393739448519271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510448371490792452355456931976075807615601681457641142802877239211082146039497979036988676187321964878542608255547633484569920104408060241263863545309220321654951789885128703 rfl
  have hInt119 : (-1219179637888159626183112645556603290496943861097120088944972568653312357337665316416110000048108169327107267992244879582180049133262733993574889187497237916409393739448519271 : Int) * 1099511627776 ≤ (-1777152369407 : Int) * 754297836967586184789444738835768685271777610243230239828612239125569579063195601331374019814619080733416777645562662625395782182112071555839846167609344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243849465476793732433987806859692877656175928785589097025734999914487433023697622294385343627297115854874169390015029140825862077704011314575982622300123678345048210114871296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogUp - q11EdgeS003G009082E2LogDown) / q11EdgeS003G009082E2LogDown)) + ((q11EdgeS003G009082E2LogK : Rat) * L2.lo))) = N3.frac (-1777152369407) 1099511627776 := root129_rup_cert (-1777152369407 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082E2LogPositive.lo = N3.frac (-444288092353) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G009082E2LogPositive.hi = N3.frac (-1777152369407) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1777152369412 : Int) * 274877906944 = (-444288092353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogK : Rat) * L2.hi))) = q11EdgeS003G009082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1777152369407 : Int) * 1099511627776 = (-1777152369407 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082E2LogY * q11EdgeS003G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082E2LogY) * q11EdgeS003G009082E2LogP6) / ((1 : Rat) - (q11EdgeS003G009082E2LogY ^ 2))))) + ((q11EdgeS003G009082E2LogUp - q11EdgeS003G009082E2LogDown) / q11EdgeS003G009082E2LogDown)) + ((q11EdgeS003G009082E2LogK : Rat) * L2.lo))) = q11EdgeS003G009082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082E2LogValue : QI := ⟨((-444288092353 : Rat) / 274877906944), ((-1777152369407 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082E2LogValue_exact : logI q11EdgeS003G009082E2LogArgument = q11EdgeS003G009082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082E2LogArgument q11EdgeS003G009082E2LogK q11EdgeS003G009082E2LogPositive q11EdgeS003G009082E2LogValue q11EdgeS003G009082E2LogK_exact q11EdgeS003G009082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E2LogArgument = N3.frac (5071966254570080550257952897289410055968641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (5071966254570080550257952897289410055968641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5071966254570080550257952897289410055968640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082E2LogPositive.lo = N3.frac (-444288092353) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G009082E2LogPositive.hi = N3.frac (-1777152369407) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082E2LogValue.lo = N3.frac (-444288092353) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G009082E2LogValue.hi = N3.frac (-1777152369407) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-444288092353 : Int) * 274877906944 = (-444288092353 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G009082E2LogPositive.lo = q11EdgeS003G009082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1777152369407 : Int) * 1099511627776 = (-1777152369407 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082E2LogPositive.hi = q11EdgeS003G009082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082E2AtanMagnitude : Rat := ((1917632089790259037121 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082E2AtanReduced : Rat := ((1180954454150000000000 : Rat) / 1917632089790259037121)
def q11EdgeS003G009082E2AtanRatio : Rat := ((444276818509740962879 : Rat) / 5016218633730518074242)
def q11EdgeS003G009082E2AtanDown : Rat := ((97381626195 : Rat) / 1099511627776)
def q11EdgeS003G009082E2AtanUp : Rat := ((24345406549 : Rat) / 274877906944)
def q11EdgeS003G009082E2AtanIndex : Nat := 2
theorem q11EdgeS003G009082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082E2AtanArgument = q11EdgeS003G009082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082E2AtanArgument = N3.frac (1917632089790259037121) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (1917632089790259037121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1917632089790259037121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082E2AtanMagnitude = N3.frac (1917632089790259037121) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1917632089790259037121 : Int) * 1180954454150000000000 = (1917632089790259037121 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082E2AtanArgument = q11EdgeS003G009082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082E2AtanMagnitude = q11EdgeS003G009082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G009082E2AtanMagnitude = N3.frac (1917632089790259037121) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (1917632089790259037121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736677635640259037120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (1917632089790259037121 : Int) = (1180954454150000000000 : Int) * 1 * (1917632089790259037121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082E2AtanMagnitude) = N3.frac (1180954454150000000000) (1917632089790259037121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082E2AtanReduced = N3.frac (1180954454150000000000) (1917632089790259037121) := rfl
  have hInt14 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 1917632089790259037121 = (1180954454150000000000 : Int) * 1917632089790259037121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082E2AtanMagnitude) = q11EdgeS003G009082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082E2AtanIndex_exact : atIdx q11EdgeS003G009082E2AtanReduced = q11EdgeS003G009082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G009082E2AtanReduced = N3.frac (1180954454150000000000) (1917632089790259037121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1917632089790259037121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917632089790259037120 rfl
  have hInt12 : (1 : Int) * 1917632089790259037121 ≤ (1180954454150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7530003543409740962879 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1917632089790259037121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917632089790259037120 rfl
  have hInt24 : (3 : Int) * 1917632089790259037121 ≤ (1180954454150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3694739363829222888637 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1917632089790259037121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917632089790259037120 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1180954454150000000000 : Int) * 8 < (5 : Int) * 1917632089790259037121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140524815751295185604 rfl
  have hBridge37 : q11EdgeS003G009082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G009082E2AtanIndex]
theorem q11EdgeS003G009082E2AtanRatio_exact : (q11EdgeS003G009082E2AtanReduced - (q11EdgeS003G009082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082E2AtanReduced * ((q11EdgeS003G009082E2AtanIndex : Rat) / 4)) = q11EdgeS003G009082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G009082E2AtanReduced = N3.frac (1180954454150000000000) (1917632089790259037121) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G009082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G009082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G009082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3835264179580518074242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 2 - (1 : Int) * 1917632089790259037121) * (3835264179580518074242 : Int) = (444276818509740962879 : Int) * 1917632089790259037121 * 2 := rfl
  have hBridge16 : (q11EdgeS003G009082E2AtanReduced - ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (444276818509740962879) (3835264179580518074242) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (1 : Int) * (1917632089790259037121 : Int) = (590477227075000000000 : Int) * 1917632089790259037121 * 2 := rfl
  have hBridge22 : (q11EdgeS003G009082E2AtanReduced * ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (590477227075000000000) (1917632089790259037121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1917632089790259037121 + (590477227075000000000 : Int) * 1) * (1917632089790259037121 : Int) = (2508109316865259037121 : Int) * 1 * 1917632089790259037121 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082E2AtanReduced * ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2508109316865259037121) (1917632089790259037121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3835264179580518074242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1917632089790259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5016218633730518074242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2508109316865259037121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (444276818509740962879 : Int) * 1917632089790259037121 * (5016218633730518074242 : Int) = (444276818509740962879 : Int) * 3835264179580518074242 * (2508109316865259037121 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082E2AtanReduced - ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082E2AtanReduced * ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (444276818509740962879) (5016218633730518074242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082E2AtanRatio = N3.frac (444276818509740962879) (5016218633730518074242) := rfl
  have hInt35 : (5016218633730518074242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5016218633730518074242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (444276818509740962879 : Int) * 5016218633730518074242 = (444276818509740962879 : Int) * 5016218633730518074242 := rfl
  have hBridge38 : ((q11EdgeS003G009082E2AtanReduced - ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082E2AtanReduced * ((q11EdgeS003G009082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082E2AtanDown_exact : rdn q11EdgeS003G009082E2AtanRatio = q11EdgeS003G009082E2AtanDown := by
  have hBridge1 : q11EdgeS003G009082E2AtanRatio = N3.frac (444276818509740962879) (5016218633730518074242) := rfl
  have hInt2 : 0 < (5016218633730518074242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97381626195 : Int) * 5016218633730518074242 ≤ (444276818509740962879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448883137669179357914 rfl
  have hInt4 : (444276818509740962879 : Int) * 1099511627776 < ((97381626195 : Int)+1) * 5016218633730518074242 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4567335496061338716327 rfl
  have hBridge5 : (rdn q11EdgeS003G009082E2AtanRatio) = N3.frac (97381626195) 1099511627776 := root129_rdn_cert (97381626195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97381626195 : Int) * 1099511627776 = (97381626195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082E2AtanRatio) = q11EdgeS003G009082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082E2AtanUp_exact : rup q11EdgeS003G009082E2AtanRatio = q11EdgeS003G009082E2AtanUp := by
  have hBridge1 : q11EdgeS003G009082E2AtanRatio = N3.frac (444276818509740962879) (5016218633730518074242) := rfl
  have hInt2 : 0 < (5016218633730518074242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97381626196 : Int)-1) * 5016218633730518074242 < (444276818509740962879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448883137669179357913 rfl
  have hInt4 : (444276818509740962879 : Int) * 1099511627776 ≤ (97381626196 : Int) * 5016218633730518074242 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4567335496061338716328 rfl
  have hBridge5 : (rup q11EdgeS003G009082E2AtanRatio) = N3.frac (97381626196) 1099511627776 := root129_rup_cert (97381626196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082E2AtanUp = N3.frac (24345406549) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97381626196 : Int) * 274877906944 = (24345406549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082E2AtanRatio) = q11EdgeS003G009082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082E2AtanH0 : Rat := ((28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711 : Rat) / (11 * 2 ^ 400))
def q11EdgeS003G009082E2AtanH1 : Rat := ((23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371 : Rat) / (33 * 2 ^ 320))
def q11EdgeS003G009082E2AtanH2 : Rat := ((19327080322900428455591229985415577503866252745425961585192311738157813411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G009082E2AtanH3 : Rat := ((15979062679802902238800594538408815261795599649911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G009082E2AtanH4 : Rat := ((13212835385677476530165711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G009082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082E2AtanP1 : Rat := ((9483181120382710178025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082E2AtanP2 : Rat := ((89930724161983074269503504856363927192900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082E2AtanP3 : Rat := ((852829345515263115126063140318417189376710295666383136709883765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082E2AtanP4 : Rat := ((8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082E2AtanP5 : Rat := ((76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082E2AtanP6 : Rat := ((727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082E2AtanH6_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 6 0 = q11EdgeS003G009082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082E2AtanH5_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 5 1 = q11EdgeS003G009082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9483181120382710178025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH6)) = q11EdgeS003G009082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E2AtanDown ^ 2) 5 0 q11EdgeS003G009082E2AtanH6 q11EdgeS003G009082E2AtanH5 q11EdgeS003G009082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea27bd613ee385b7 : q11EdgeS003G009082E2AtanH4 = N3.frac (13212835385677476530165711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanH4_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 4 2 = q11EdgeS003G009082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH4 = N3.frac (13212835385677476530165711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea27bd613ee385b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9483181120382710178025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9483181120382710178025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH5) = N3.frac (-9483181120382710178025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9483181120382710178025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212835385677476530165711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH5)) = N3.frac (13212835385677476530165711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212835385677476530165711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212835385677476530165711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH5)) = q11EdgeS003G009082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E2AtanDown ^ 2) 4 1 q11EdgeS003G009082E2AtanH5 q11EdgeS003G009082E2AtanH4 q11EdgeS003G009082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f228aa7345499ce9 : q11EdgeS003G009082E2AtanH3 = N3.frac (15979062679802902238800594538408815261795599649911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanH3_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 3 3 = q11EdgeS003G009082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH3 = N3.frac (15979062679802902238800594538408815261795599649911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f228aa7345499ce9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E2AtanH4 = N3.frac (13212835385677476530165711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea27bd613ee385b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9483181120382710178025 : Int) * (13212835385677476530165711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13922190119575694491419803067185422059951188975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH4) = N3.frac (-13922190119575694491419803067185422059951188975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13922190119575694491419803067185422059951188975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15979062679802902238800594538408815261795599649911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH4)) = N3.frac (15979062679802902238800594538408815261795599649911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15979062679802902238800594538408815261795599649911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15979062679802902238800594538408815261795599649911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH4)) = q11EdgeS003G009082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E2AtanDown ^ 2) 3 2 q11EdgeS003G009082E2AtanH4 q11EdgeS003G009082E2AtanH3 q11EdgeS003G009082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ce1ef4a8f6cbdea : q11EdgeS003G009082E2AtanH2 = N3.frac (19327080322900428455591229985415577503866252745425961585192311738157813411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanH2_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 2 4 = q11EdgeS003G009082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH2 = N3.frac (19327080322900428455591229985415577503866252745425961585192311738157813411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ce1ef4a8f6cbdea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E2AtanH3 = N3.frac (15979062679802902238800594538408815261795599649911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f228aa7345499ce9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9483181120382710178025 : Int) * (15979062679802902238800594538408815261795599649911 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-21647477932359833965008504551305234047214024041169390829071295212200825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH3) = N3.frac (-21647477932359833965008504551305234047214024041169390829071295212200825) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-21647477932359833965008504551305234047214024041169390829071295212200825 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19327080322900428455591229985415577503866252745425961585192311738157813411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH3)) = N3.frac (19327080322900428455591229985415577503866252745425961585192311738157813411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19327080322900428455591229985415577503866252745425961585192311738157813411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19327080322900428455591229985415577503866252745425961585192311738157813411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH3)) = q11EdgeS003G009082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E2AtanDown ^ 2) 2 3 q11EdgeS003G009082E2AtanH3 q11EdgeS003G009082E2AtanH2 q11EdgeS003G009082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b07e69bbf048ca39 : q11EdgeS003G009082E2AtanH1 = N3.frac (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanH1_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 1 5 = q11EdgeS003G009082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH1 = N3.frac (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b07e69bbf048ca39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E2AtanH2 = N3.frac (19327080322900428455591229985415577503866252745425961585192311738157813411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ce1ef4a8f6cbdea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9483181120382710178025 : Int) * (19327080322900428455591229985415577503866252745425961585192311738157813411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-36656440646049903424210841618771795074581657772136896795306523401435664109769934855213708498655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH2) = N3.frac (-36656440646049903424210841618771795074581657772136896795306523401435664109769934855213708498655) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-36656440646049903424210841618771795074581657772136896795306523401435664109769934855213708498655 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH2)) = N3.frac (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH2)) = q11EdgeS003G009082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E2AtanDown ^ 2) 1 4 q11EdgeS003G009082E2AtanH2 q11EdgeS003G009082E2AtanH1 q11EdgeS003G009082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eaca1e2b95a9369a : q11EdgeS003G009082E2AtanH0 = N3.frac (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanH0_exact : hsum (-q11EdgeS003G009082E2AtanDown ^ 2) 0 6 = q11EdgeS003G009082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge8 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (-9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082E2AtanH0 = N3.frac (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eaca1e2b95a9369a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082E2AtanH1 = N3.frac (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b07e69bbf048ca39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9483181120382710178025 : Int) * (23385888073191861196072606243008757875406004772606769779031538115840109991257736245686941830806371 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-73924204086358751206673446367074940414929714977448388402792263550049551290740490328742639210895518829800415224904732425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH1) = N3.frac (-73924204086358751206673446367074940414929714977448388402792263550049551290740490328742639210895518829800415224904732425) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-73924204086358751206673446367074940414929714977448388402792263550049551290740490328742639210895518829800415224904732425 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH1)) = N3.frac (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082E2AtanDown ^ 2)) * q11EdgeS003G009082E2AtanH1)) = q11EdgeS003G009082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082E2AtanDown ^ 2) 0 5 q11EdgeS003G009082E2AtanH1 q11EdgeS003G009082E2AtanH0 q11EdgeS003G009082E2AtanH1_exact hBridge33
theorem q11EdgeS003G009082E2AtanP0_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01ebcd6004cb4633 : q11EdgeS003G009082E2AtanP1 = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanP1_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP1 = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01ebcd6004cb4633
  have hBridge2 : q11EdgeS003G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge10 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9483181120382710178025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E2AtanP0 * (q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9483181120382710178025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9483181120382710178025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E2AtanP0 * (q11EdgeS003G009082E2AtanDown ^ 2)) = q11EdgeS003G009082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2AtanDown ^ 2) 0 q11EdgeS003G009082E2AtanP0 q11EdgeS003G009082E2AtanP1 q11EdgeS003G009082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32e092f83760ad23 : q11EdgeS003G009082E2AtanP2 = N3.frac (89930724161983074269503504856363927192900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanP2_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP2 = N3.frac (89930724161983074269503504856363927192900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32e092f83760ad23
  have hBridge2 : q11EdgeS003G009082E2AtanP1 = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01ebcd6004cb4633
  have hBridge3 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge10 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9483181120382710178025 : Int) * (9483181120382710178025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (89930724161983074269503504856363927192900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E2AtanP1 * (q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (89930724161983074269503504856363927192900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89930724161983074269503504856363927192900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (89930724161983074269503504856363927192900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E2AtanP1 * (q11EdgeS003G009082E2AtanDown ^ 2)) = q11EdgeS003G009082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2AtanDown ^ 2) 1 q11EdgeS003G009082E2AtanP1 q11EdgeS003G009082E2AtanP2 q11EdgeS003G009082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f61a659e530637b : q11EdgeS003G009082E2AtanP3 = N3.frac (852829345515263115126063140318417189376710295666383136709883765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanP3_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP3 = N3.frac (852829345515263115126063140318417189376710295666383136709883765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f61a659e530637b
  have hBridge2 : q11EdgeS003G009082E2AtanP2 = N3.frac (89930724161983074269503504856363927192900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32e092f83760ad23
  have hBridge3 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge10 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89930724161983074269503504856363927192900625 : Int) * (9483181120382710178025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (852829345515263115126063140318417189376710295666383136709883765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E2AtanP2 * (q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (852829345515263115126063140318417189376710295666383136709883765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (852829345515263115126063140318417189376710295666383136709883765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (852829345515263115126063140318417189376710295666383136709883765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E2AtanP2 * (q11EdgeS003G009082E2AtanDown ^ 2)) = q11EdgeS003G009082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2AtanDown ^ 2) 2 q11EdgeS003G009082E2AtanP2 q11EdgeS003G009082E2AtanP3 q11EdgeS003G009082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b5069fae6e49cae0 : q11EdgeS003G009082E2AtanP4 = N3.frac (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanP4_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP4 = N3.frac (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5069fae6e49cae0
  have hBridge2 : q11EdgeS003G009082E2AtanP3 = N3.frac (852829345515263115126063140318417189376710295666383136709883765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f61a659e530637b
  have hBridge3 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge10 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (852829345515263115126063140318417189376710295666383136709883765625 : Int) * (9483181120382710178025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E2AtanP3 * (q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E2AtanP3 * (q11EdgeS003G009082E2AtanDown ^ 2)) = q11EdgeS003G009082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2AtanDown ^ 2) 3 q11EdgeS003G009082E2AtanP3 q11EdgeS003G009082E2AtanP4 q11EdgeS003G009082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bf816dc1694c3ad7 : q11EdgeS003G009082E2AtanP5 = N3.frac (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanP5_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP5 = N3.frac (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf816dc1694c3ad7
  have hBridge2 : q11EdgeS003G009082E2AtanP4 = N3.frac (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b5069fae6e49cae0
  have hBridge3 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge10 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8087535148298686315842958974340136373329335641305643316776880519827602528719401125390625 : Int) * (9483181120382710178025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E2AtanP4 * (q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E2AtanP4 * (q11EdgeS003G009082E2AtanDown ^ 2)) = q11EdgeS003G009082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2AtanDown ^ 2) 4 q11EdgeS003G009082E2AtanP4 q11EdgeS003G009082E2AtanP5 q11EdgeS003G009082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3078216d638b4112 : q11EdgeS003G009082E2AtanP6 = N3.frac (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanP6_exact : (q11EdgeS003G009082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G009082E2AtanP6 = N3.frac (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3078216d638b4112
  have hBridge2 : q11EdgeS003G009082E2AtanP5 = N3.frac (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf816dc1694c3ad7
  have hBridge3 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97381626195 : Int) * (97381626195 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9483181120382710178025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082E2AtanDown ^ 2) = (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanDown) := pow_two q11EdgeS003G009082E2AtanDown
  have hBridge10 : (q11EdgeS003G009082E2AtanDown ^ 2) = N3.frac (9483181120382710178025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76695560628777684207593140446206835920794512294112416756351752895325737368163458836086269804969631441416015625 : Int) * (9483181120382710178025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082E2AtanP5 * (q11EdgeS003G009082E2AtanDown ^ 2)) = N3.frac (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082E2AtanP5 * (q11EdgeS003G009082E2AtanDown ^ 2)) = q11EdgeS003G009082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082E2AtanDown ^ 2) 5 q11EdgeS003G009082E2AtanP5 q11EdgeS003G009082E2AtanP6 q11EdgeS003G009082E2AtanP5_exact hBridge19
def q11EdgeS003G009082E2AtanSeries : QI := ⟨((43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135 : Rat) / (143 * 2 ^ 520)), ((43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS003G009082E2AtanShifted : QI := ⟨((129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051 : Rat) / (68187713623046875 * 2 ^ 520)), ((25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS003G009082E2AtanPositive : QI := ⟨((47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927 : Rat) / (13637542724609375 * 2 ^ 520)), ((238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G009082E2AtanValue : QI := ⟨((1120194701277 : Rat) / 1099511627776), ((1120194701279 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51f2d1d572ded14e : q11EdgeS003G009082E2AtanSeries.lo = N3.frac (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7f550ed3eea0a67 : q11EdgeS003G009082E2AtanSeries.hi = N3.frac (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanSeries_exact : atser q11EdgeS003G009082E2AtanRatio = q11EdgeS003G009082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082E2AtanRatio q11EdgeS003G009082E2AtanDown q11EdgeS003G009082E2AtanUp q11EdgeS003G009082E2AtanH0 q11EdgeS003G009082E2AtanP6 q11EdgeS003G009082E2AtanSeries
    q11EdgeS003G009082E2AtanDown_exact q11EdgeS003G009082E2AtanUp_exact q11EdgeS003G009082E2AtanH0_exact q11EdgeS003G009082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E2AtanDown = N3.frac (97381626195) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082E2AtanUp = N3.frac (24345406549) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082E2AtanH0 = N3.frac (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eaca1e2b95a9369a
  have hBridge7 : q11EdgeS003G009082E2AtanP6 = N3.frac (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3078216d638b4112
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97381626195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97381626195 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (97381626195 : Int) * (28330824454869635735008437445666055677211834006144010252734460658397074290894512650597356246870620626965134476475317694711 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (2758901756860279514602405730504892456758300399016705339770034724430957476477534123117170389488002916422775262886026408890215730554645 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanH0) = N3.frac (2758901756860279514602405730504892456758300399016705339770034724430957476477534123117170389488002916422775262886026408890215730554645) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97381626195 : Int) * (727317892571992035216736118582212243855952980498353990340929397312044741259937124046804720804172426669912855119287960697929931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) = N3.frac (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) / (13 : Rat)) = N3.frac (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((2758901756860279514602405730504892456758300399016705339770034724430957476477534123117170389488002916422775262886026408890215730554645 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanH0) - ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) / (13 : Rat))) = N3.frac (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((2758901756860279514602405730504892456758300399016705339770034724430957476477534123117170389488002916422775262886026408890215730554645 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (70827399139380895499993472507728186107332598572386833100167027177928178764490690343129283005513259050295502310451692323249663913329246826171875 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (43358998379431978380153682983205375234252882740543747283563757017632318462355941203166217705805260757703944021204957838426976254000871421935206647109118728385 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanH0) + ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) / (13 : Rat))) = N3.frac (43358998379431978380153682983205375234252882740543747283563757017632318462355941203166217705805260757703944021204957838426976254000871421935206647109118728385) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24345406549 : Int) * 1099511627776 - (97381626195 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G009082E2AtanUp - q11EdgeS003G009082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((43358998379431978380153682983205375234252882740543747283563757017632318462355941203166217705805260757703944021204957838426976254000871421935206647109118728385 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanH0) + ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G009082E2AtanUp - q11EdgeS003G009082E2AtanDown)) = N3.frac (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082E2AtanSeries.lo = N3.frac (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51f2d1d572ded14e
  have hBridge52 : q11EdgeS003G009082E2AtanSeries.hi = N3.frac (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f550ed3eea0a67
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanH0) - ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) / (13 : Rat))) = q11EdgeS003G009082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanH0) + ((q11EdgeS003G009082E2AtanDown * q11EdgeS003G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G009082E2AtanUp - q11EdgeS003G009082E2AtanDown)) = q11EdgeS003G009082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c4da1a6cb430a368 : q11EdgeS003G009082E2AtanShifted.lo = N3.frac (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab6ecae5bd577cb1 : q11EdgeS003G009082E2AtanShifted.hi = N3.frac (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanShifted_exact : atanS q11EdgeS003G009082E2AtanReduced = q11EdgeS003G009082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082E2AtanReduced q11EdgeS003G009082E2AtanRatio q11EdgeS003G009082E2AtanIndex q11EdgeS003G009082E2AtanSeries q11EdgeS003G009082E2AtanShifted
    q11EdgeS003G009082E2AtanIndex_exact q11EdgeS003G009082E2AtanRatio_exact q11EdgeS003G009082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082E2AtanSeries.lo = N3.frac (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51f2d1d572ded14e
  have hBridge9 : q11EdgeS003G009082E2AtanSeries.hi = N3.frac (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f550ed3eea0a67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (43358998379430420177372616603504375377857712720449385966395164507304114787758026783233398910617711913477822729505851337376146316769759929329113403678942947135 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G009082E2AtanSeries.lo) = N3.frac (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (43358998379878388422848869872292943638113305522265796817964847892205177907582369361817444189482464530442023373080813089577337401074920482457344871907918223553 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937 : Int) * 1000000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G009082E2AtanSeries.hi) = N3.frac (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082E2AtanShifted.lo = N3.frac (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4da1a6cb430a368
  have hBridge21 : q11EdgeS003G009082E2AtanShifted.hi = N3.frac (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab6ecae5bd577cb1
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G009082E2AtanSeries.lo) = q11EdgeS003G009082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G009082E2AtanSeries.hi) = q11EdgeS003G009082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa14fe28046d04e3 : q11EdgeS003G009082E2AtanPositive.lo = N3.frac (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_571599adcfc60f7a : q11EdgeS003G009082E2AtanPositive.hi = N3.frac (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082E2AtanPositive_exact : atanP q11EdgeS003G009082E2AtanMagnitude = q11EdgeS003G009082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082E2AtanMagnitude q11EdgeS003G009082E2AtanReduced q11EdgeS003G009082E2AtanShifted q11EdgeS003G009082E2AtanPositive
    q11EdgeS003G009082E2AtanReduced_exact q11EdgeS003G009082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E2AtanMagnitude = N3.frac (1917632089790259037121) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (1917632089790259037121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736677635640259037120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS003G009082E2AtanShifted.lo = N3.frac (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4da1a6cb430a368
  have hBridge24 : q11EdgeS003G009082E2AtanShifted.hi = N3.frac (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab6ecae5bd577cb1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (25838142434076424805346280238408636174714768841160793634916017733473997263602349411228674916292157570025468604104635960279510913098743708431752693726144921539824367537885937 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082E2AtanShifted.hi) = N3.frac (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (129190712170168516121359217248538891792535941989392982959104792642636772198770010302719773613825783317937514310976968676556785860807719895194744794557049921052374704900383051 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082E2AtanShifted.lo) = N3.frac (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082E2AtanPositive.lo = N3.frac (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa14fe28046d04e3
  have hBridge46 : q11EdgeS003G009082E2AtanPositive.hi = N3.frac (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_571599adcfc60f7a
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082E2AtanShifted.hi) = q11EdgeS003G009082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082E2AtanShifted.lo) = q11EdgeS003G009082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082E2AtanValue_exact : atanI q11EdgeS003G009082E2AtanArgument = q11EdgeS003G009082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082E2AtanArgument q11EdgeS003G009082E2AtanMagnitude q11EdgeS003G009082E2AtanPositive q11EdgeS003G009082E2AtanValue
    q11EdgeS003G009082E2AtanMagnitude_exact q11EdgeS003G009082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E2AtanArgument = N3.frac (1917632089790259037121) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (1917632089790259037121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1917632089790259037121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082E2AtanPositive.lo = N3.frac (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa14fe28046d04e3
  have hBridge10 : q11EdgeS003G009082E2AtanPositive.hi = N3.frac (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_571599adcfc60f7a
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1120194701277 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20084425339694985575582444938575975014084226624696706293167129980226274237405146680220800712076783020701739601469729977340685752959487570718195712911552909112399563275108352 rfl
  have hInt13 : (47690025751512454337425048738941835117124700409416750993299164255962882590952259009751026504977326085487791160967913545784708818519453419844767217317077123360127758595910927 : Int) * 1099511627776 < ((1120194701277 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26725060353219843165606167726058692862613754633719120196443936583548439051181699454609961608183646426555939981554379038091121015646673549944402231616523890887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS003G009082E2AtanPositive.lo) = N3.frac (1120194701277) 1099511627776 := root129_rdn_cert (1120194701277 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1120194701279 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 101239075262181872245815035983167590403482613343250612522006686528902039105146091578848249095503358356705189404139032547152782206545929175356622217825486955634922051457777663 rfl
  have hInt17 : (238450128757775879593667664780536335385191119580110606878888566836008022736243308466273101324736306112999553572392289589945754786858868471573649929874214331463950874381803189 : Int) * 1099511627776 ≤ (1120194701279 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 132808353202392271460128027340005748980007292948828519926048646289971527337788139095305562505798788879583208510981512530006251636484876427956367504814897044365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS003G009082E2AtanPositive.hi) = N3.frac (1120194701279) 1099511627776 := root129_rup_cert (1120194701279 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082E2AtanValue.lo = N3.frac (1120194701277) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082E2AtanValue.hi = N3.frac (1120194701279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1120194701277 : Int) * 1099511627776 = (1120194701277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082E2AtanPositive.lo) = q11EdgeS003G009082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1120194701279 : Int) * 1099511627776 = (1120194701279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082E2AtanPositive.hi) = q11EdgeS003G009082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082E2 : EV := ⟨⟨((-30791469669 : Rat) / 68719476736), ((-246331757351 : Rat) / 549755813888)⟩, ⟨((-444288092353 : Rat) / 549755813888), ((-1777152369407 : Rat) / 2199023255552)⟩, ⟨((1120194701277 : Rat) / 1099511627776), ((1120194701279 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G009082E2AtU_exact : edge q11EdgeS003G009082E2U q11EdgeS003G009082Y = q11EdgeS003G009082E2 := by
  refine q11Edge082_exact q11EdgeS003G009082E2U q11EdgeS003G009082Y q11EdgeS003G009082E2LogArgument q11EdgeS003G009082E2AtanArgument q11EdgeS003G009082E2LogValue q11EdgeS003G009082E2AtanValue q11EdgeS003G009082E2
    q11EdgeS003G009082E2LogArgument_exact q11EdgeS003G009082E2AtanArgument_exact q11EdgeS003G009082E2LogValue_exact q11EdgeS003G009082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082E2U = N3.frac (1917632089790259037121) (5053189428987880645000) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (5053189428987880645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053189428987880644999 rfl
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (1917632089790259037121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1917632089790259037121 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082E2LogValue.lo = N3.frac (-444288092353) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G009082E2LogValue.hi = N3.frac (-1777152369407) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-444288092353 : Int) * (549755813888 : Int) = (-444288092353 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) = N3.frac (-444288092353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1777152369407 : Int) * (2199023255552 : Int) = (-1777152369407 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) = N3.frac (-1777152369407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082E2AtanValue.lo = N3.frac (1120194701277) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082E2AtanValue.hi = N3.frac (1120194701279) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-444288092353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-994043906241 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) - (1 : Rat)) = N3.frac (-994043906241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1917632089790259037121 : Int) * (-994043906241 : Int) * (2778020267263470304080177397760000 : Int) = (-1906210493268201147651010262572161 : Int) * 5053189428987880645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1906210493268201147651010262572161) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1120194701277 : Int) * (8681313335198344700250554368 : Int) = (2067029565606721629608671875 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.lo) = N3.frac (2067029565606721629608671875) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1906210493268201147651010262572161 : Int) * 8681313335198344700250554368 + (2067029565606721629608671875 : Int) * 2778020267263470304080177397760000) * (2778020267263470304080177397760000 : Int) = (-1244761032274050226176235262572161 : Int) * 2778020267263470304080177397760000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.lo)) = N3.frac (-1244761032274050226176235262572161) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1777152369407 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3976175624959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3976175624959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1917632089790259037121 : Int) * (-3976175624959 : Int) * (11112081069053881216320709591040000 : Int) = (-7624841973063216430155089755103039 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7624841973063216430155089755103039) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (1120194701279 : Int) * (8681313335198344700250554368 : Int) = (2067029565610412112277890625 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.hi) = N3.frac (2067029565610412112277890625) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7624841973063216430155089755103039 : Int) * 8681313335198344700250554368 + (2067029565610412112277890625 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (-4979044129081888926439389755103039 : Int) * 11112081069053881216320709591040000 * 8681313335198344700250554368 := rfl
  have hBridge77 : ((q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.hi)) = N3.frac (-4979044129081888926439389755103039) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2778020267263470304080177397760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-492663514704 : Int) * 2778020267263470304080177397760000 ≤ (-1244761032274050226176235262572161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1191676888858430798014706891096064 rfl
  have hInt80 : (-1244761032274050226176235262572161 : Int) * 1099511627776 < ((-492663514704 : Int)+1) * 2778020267263470304080177397760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586343378405039506065470506663935 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.lo))) = N3.frac (-492663514704) 1099511627776 := root129_rdn_cert (-492663514704 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-492663514702 : Int)-1) * 11112081069053881216320709591040000 < (-4979044129081888926439389755103039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9390813005830879731287743566708735 rfl
  have hInt84 : (-4979044129081888926439389755103039 : Int) * 1099511627776 ≤ (-492663514702 : Int) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1721268063223001485032966024331264 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.hi))) = N3.frac (-492663514702) 1099511627776 := root129_rup_cert (-492663514702 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082E2.g.lo = N3.frac (-30791469669) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-492663514704 : Int) * 68719476736 = (-30791469669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.lo))) = q11EdgeS003G009082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082E2.g.hi = N3.frac (-246331757351) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-492663514702 : Int) * 549755813888 = (-246331757351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082E2AtanValue.hi))) = q11EdgeS003G009082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082E2.l.lo = N3.frac (-444288092353) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-444288092353 : Int) * 549755813888 = (-444288092353 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.lo) = q11EdgeS003G009082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082E2.l.hi = N3.frac (-1777152369407) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1777152369407 : Int) * 2199023255552 = (-1777152369407 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082E2LogValue.hi) = q11EdgeS003G009082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082E2.a.lo = N3.frac (1120194701277) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1120194701277 : Int) * 1099511627776 = (1120194701277 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082E2AtanValue.lo = q11EdgeS003G009082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082E2.a.hi = N3.frac (1120194701279) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1120194701279 : Int) * 1099511627776 = (1120194701279 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G009082E2AtanValue.hi = q11EdgeS003G009082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082E2_exact : edge (q11EdgeS003G009082X - 2) q11EdgeS003G009082Y = q11EdgeS003G009082E2 := by
  rw [q11EdgeS003G009082E2U_exact]
  exact q11EdgeS003G009082E2AtU_exact

end Li2Lean.P0.Q11Data
end
