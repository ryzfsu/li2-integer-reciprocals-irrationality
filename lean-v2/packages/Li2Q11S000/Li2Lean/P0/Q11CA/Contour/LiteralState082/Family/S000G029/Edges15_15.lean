/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G029.Coordinates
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
def q11EdgeS000G029082E2U : Rat := ((2026494192767402363009 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082E2LogArgument : Rat := ((4173818987965306788421034674207797011534081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082E2AtanArgument : Rat := ((2026494192767402363009 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082E2U_exact : q11EdgeS000G029082X - 2 = q11EdgeS000G029082E2U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 1 - (2 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (2026494192767402363009 : Int) * 5002560602377731205000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082X - (2 : Rat)) = N3.frac (2026494192767402363009) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082E2U = N3.frac (2026494192767402363009) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2026494192767402363009 : Int) * 5002560602377731205000 = (2026494192767402363009 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X - (2 : Rat)) = q11EdgeS000G029082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082E2LogArgument_exact : q11EdgeS000G029082E2U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082E2LogArgument := by
  have hBridge1 : q11EdgeS000G029082E2U = N3.frac (2026494192767402363009) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2026494192767402363009 : Int) * (2026494192767402363009 : Int) * (25025612580461848892700651683230752025000000 : Int) = (4106678713320005727718534674207797011534081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082E2U * q11EdgeS000G029082E2U) = N3.frac (4106678713320005727718534674207797011534081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2U ^ 2) = (q11EdgeS000G029082E2U * q11EdgeS000G029082E2U) := pow_two q11EdgeS000G029082E2U
  have hBridge8 : (q11EdgeS000G029082E2U ^ 2) = N3.frac (4106678713320005727718534674207797011534081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4106678713320005727718534674207797011534081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (4173818987965306788421034674207797011534081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082E2U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (4173818987965306788421034674207797011534081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082E2LogArgument = N3.frac (4173818987965306788421034674207797011534081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4173818987965306788421034674207797011534081 : Int) * 25025612580461848892700651683230752025000000 = (4173818987965306788421034674207797011534081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082E2U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082E2AtanArgument_exact : q11EdgeS000G029082E2U / q11EdgeS000G029082Y = q11EdgeS000G029082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G029082E2U = N3.frac (2026494192767402363009) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2026494192767402363009 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (2026494192767402363009 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082E2U / q11EdgeS000G029082Y) = N3.frac (2026494192767402363009) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082E2AtanArgument = N3.frac (2026494192767402363009) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2026494192767402363009 : Int) * 259114404550000000000 = (2026494192767402363009 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082E2U / q11EdgeS000G029082Y) = q11EdgeS000G029082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082E2LogK : Int := -2
def q11EdgeS000G029082E2LogDown : Rat := ((183378628385 : Rat) / 274877906944)
def q11EdgeS000G029082E2LogUp : Rat := ((733514513541 : Rat) / 1099511627776)
def q11EdgeS000G029082E2LogY : Rat := ((-91499278559 : Rat) / 458256535329)
theorem q11EdgeS000G029082E2LogK_exact : logRed q11EdgeS000G029082E2LogArgument = q11EdgeS000G029082E2LogK := by
  have hBridge1 : q11EdgeS000G029082E2LogArgument = N3.frac (4173818987965306788421034674207797011534081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8355062933546680360112801157927543808239679 : Int) * 4173818987965306788421034674207797011534081 + (1393473194934222811068865809304689899439357 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082E2LogArgument.num = (4173818987965306788421034674207797011534081 : Int) ∧ q11EdgeS000G029082E2LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-8355062933546680360112801157927543808239679) (1393473194934222811068865809304689899439357) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4173818987965306788421034674207797011534081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4173818987965306788421034674207797011534081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4173818987965306788421034674207797011534081 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3128201572557731111587581460403844003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4173818987965306788421034674207797011534081 : Int) * 8 * (3128201572557731111587581460403844003125000 : Int) = (4173818987965306788421034674207797011534081 : Int) * 25025612580461848892700651683230752025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G029082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4173818987965306788421034674207797011534081) (3128201572557731111587581460403844003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3128201572557731111587581460403844003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3128201572557731111587581460403844003124999 rfl
  have hInt42 : (4 : Int) * 3128201572557731111587581460403844003125000 < (4173818987965306788421034674207797011534081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8650673664995918912778181008015022102242 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G029082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4173818987965306788421034674207797011534081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G029082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G029082E2LogDown_exact : rdn (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK) = q11EdgeS000G029082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G029082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G029082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G029082E2LogArgument = N3.frac (4173818987965306788421034674207797011534081) (25025612580461848892700651683230752025000000) := rfl
  have hInt11 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4173818987965306788421034674207797011534081 : Int) * 4 * (6256403145115462223175162920807688006250000 : Int) = (4173818987965306788421034674207797011534081 : Int) * 25025612580461848892700651683230752025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK) = N3.frac (4173818987965306788421034674207797011534081) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6256403145115462223175162920807688006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (733514513540 : Int) * 6256403145115462223175162920807688006250000 ≤ (4173818987965306788421034674207797011534081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617121387458119409855923626264417585233856 rfl
  have hInt19 : (4173818987965306788421034674207797011534081 : Int) * 1099511627776 < ((733514513540 : Int)+1) * 6256403145115462223175162920807688006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5639281757657342813319239294543270421016143 rfl
  have hBridge20 : (rdn (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK)) = N3.frac (733514513540) 1099511627776 := root129_rdn_cert (733514513540 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G029082E2LogDown = N3.frac (183378628385) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (733514513540 : Int) * 274877906944 = (183378628385 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK)) = q11EdgeS000G029082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G029082E2LogUp_exact : rup (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK) = q11EdgeS000G029082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G029082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G029082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G029082E2LogArgument = N3.frac (4173818987965306788421034674207797011534081) (25025612580461848892700651683230752025000000) := rfl
  have hInt18 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4173818987965306788421034674207797011534081 : Int) * 4 * (6256403145115462223175162920807688006250000 : Int) = (4173818987965306788421034674207797011534081 : Int) * 25025612580461848892700651683230752025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK) = N3.frac (4173818987965306788421034674207797011534081) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6256403145115462223175162920807688006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((733514513541 : Int)-1) * 6256403145115462223175162920807688006250000 < (4173818987965306788421034674207797011534081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617121387458119409855923626264417585233855 rfl
  have hInt26 : (4173818987965306788421034674207797011534081 : Int) * 1099511627776 ≤ (733514513541 : Int) * 6256403145115462223175162920807688006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5639281757657342813319239294543270421016144 rfl
  have hBridge27 : (rup (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK)) = N3.frac (733514513541) 1099511627776 := root129_rup_cert (733514513541 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G029082E2LogUp = N3.frac (733514513541) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (733514513541 : Int) * 1099511627776 = (733514513541 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G029082E2LogArgument / pow2z q11EdgeS000G029082E2LogK)) = q11EdgeS000G029082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G029082E2LogY_exact : logCoordinate q11EdgeS000G029082E2LogDown = q11EdgeS000G029082E2LogY := by
  have hBridge1 : q11EdgeS000G029082E2LogDown = N3.frac (183378628385) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183378628385 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91499278559 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082E2LogDown - (1 : Rat)) = N3.frac (-91499278559) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183378628385 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458256535329 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082E2LogDown + (1 : Rat)) = N3.frac (458256535329) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91499278559 : Int) * 274877906944 * (458256535329 : Int) = (-91499278559 : Int) * 274877906944 * (458256535329 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082E2LogDown - (1 : Rat)) / (q11EdgeS000G029082E2LogDown + (1 : Rat))) = N3.frac (-91499278559) (458256535329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082E2LogDown = ((q11EdgeS000G029082E2LogDown - (1 : Rat)) / (q11EdgeS000G029082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082E2LogDown = N3.frac (-91499278559) (458256535329) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt23 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91499278559 : Int) * 458256535329 = (-91499278559 : Int) * 458256535329 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082E2LogDown = q11EdgeS000G029082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082E2LogH0 : Rat := ((53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524 : Rat) / 52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795)
def q11EdgeS000G029082E2LogH1 : Rat := ((85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409 : Rat) / 249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995)
def q11EdgeS000G029082E2LogH2 : Rat := ((244681310736250193298308117633306591225197127592163322410118397880968224 : Rat) / 1188478907370504823667374983722209889276917581865641437162897236471545195)
def q11EdgeS000G029082E2LogH3 : Rat := ((166876034988810861577159959690435771067267938877 : Rat) / 1131889782434405070239338833362765935981788068079)
def q11EdgeS000G029082E2LogH4 : Rat := ((88345875395573576687740 : Rat) / 769996524629709758840217)
def q11EdgeS000G029082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082E2LogP1 : Rat := ((8372117976817477116481 : Rat) / 209999052171739025138241)
def q11EdgeS000G029082E2LogP2 : Rat := ((70092359417750366300386720760882090441823361 : Rat) / 44099601913028768970363850650497374129160574081)
def q11EdgeS000G029082E2LogP3 : Rat := ((586821502318899635048224714164994999367236372441254548434223912641 : Rat) / 9260874602887050574031493379653583552807149988563439770100497946531521)
def q11EdgeS000G029082E2LogP4 : Rat := ((4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321 : Rat) / 1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561)
def q11EdgeS000G029082E2LogP5 : Rat := ((41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401 : Rat) / 408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201)
def q11EdgeS000G029082E2LogP6 : Rat := ((344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881 : Rat) / 85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441)
theorem q11EdgeS000G029082E2LogH6_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 6 0 = q11EdgeS000G029082E2LogH6 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082E2LogH5_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 5 1 = q11EdgeS000G029082E2LogH5 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8372117976817477116481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 209999052171739025138241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH6)) = q11EdgeS000G029082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 5 0 q11EdgeS000G029082E2LogH6 q11EdgeS000G029082E2LogH5 q11EdgeS000G029082E2LogH6_exact hBridge32
theorem q11EdgeS000G029082E2LogH4_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 4 2 = q11EdgeS000G029082E2LogH4 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH4 = N3.frac (88345875395573576687740) (769996524629709758840217) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2309989573889129276520651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8372117976817477116481 : Int) * (1 : Int) * (2309989573889129276520651 : Int) = (8372117976817477116481 : Int) * 209999052171739025138241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH5) = N3.frac (8372117976817477116481) (2309989573889129276520651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2309989573889129276520651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (769996524629709758840217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2309989573889129276520651 + (8372117976817477116481 : Int) * 9) * (769996524629709758840217 : Int) = (88345875395573576687740 : Int) * 9 * 2309989573889129276520651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH5)) = N3.frac (88345875395573576687740) (769996524629709758840217) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (769996524629709758840217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (769996524629709758840217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88345875395573576687740 : Int) * 769996524629709758840217 = (88345875395573576687740 : Int) * 769996524629709758840217 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH5)) = q11EdgeS000G029082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 4 1 q11EdgeS000G029082E2LogH5 q11EdgeS000G029082E2LogH4 q11EdgeS000G029082E2LogH5_exact hBridge32
theorem q11EdgeS000G029082E2LogH3_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 3 3 = q11EdgeS000G029082E2LogH3 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH3 = N3.frac (166876034988810861577159959690435771067267938877) (1131889782434405070239338833362765935981788068079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E2LogH4 = N3.frac (88345875395573576687740) (769996524629709758840217) := rfl
  have hInt19 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (769996524629709758840217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161698540347772152891334119051823705140255438297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8372117976817477116481 : Int) * (88345875395573576687740 : Int) * (161698540347772152891334119051823705140255438297 : Int) = (739642091576958383689405805516009418144642940 : Int) * 209999052171739025138241 * 769996524629709758840217 := rfl
  have hBridge23 : ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH4) = N3.frac (739642091576958383689405805516009418144642940) (161698540347772152891334119051823705140255438297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161698540347772152891334119051823705140255438297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1131889782434405070239338833362765935981788068079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161698540347772152891334119051823705140255438297 + (739642091576958383689405805516009418144642940 : Int) * 7) * (1131889782434405070239338833362765935981788068079 : Int) = (166876034988810861577159959690435771067267938877 : Int) * 7 * 161698540347772152891334119051823705140255438297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH4)) = N3.frac (166876034988810861577159959690435771067267938877) (1131889782434405070239338833362765935981788068079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1131889782434405070239338833362765935981788068079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1131889782434405070239338833362765935981788068079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166876034988810861577159959690435771067267938877 : Int) * 1131889782434405070239338833362765935981788068079 = (166876034988810861577159959690435771067267938877 : Int) * 1131889782434405070239338833362765935981788068079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH4)) = q11EdgeS000G029082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 3 2 q11EdgeS000G029082E2LogH4 q11EdgeS000G029082E2LogH3 q11EdgeS000G029082E2LogH4_exact hBridge32
theorem q11EdgeS000G029082E2LogH2_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 2 4 = q11EdgeS000G029082E2LogH2 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH2 = N3.frac (244681310736250193298308117633306591225197127592163322410118397880968224) (1188478907370504823667374983722209889276917581865641437162897236471545195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E2LogH3 = N3.frac (166876034988810861577159959690435771067267938877) (1131889782434405070239338833362765935981788068079) := rfl
  have hInt19 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1131889782434405070239338833362765935981788068079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237695781474100964733474996744441977855383516373128287432579447294309039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8372117976817477116481 : Int) * (166876034988810861577159959690435771067267938877 : Int) * (237695781474100964733474996744441977855383516373128287432579447294309039 : Int) = (1397105852429845712966624177772922673962722243807006995507790117331837 : Int) * 209999052171739025138241 * 1131889782434405070239338833362765935981788068079 := rfl
  have hBridge23 : ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH3) = N3.frac (1397105852429845712966624177772922673962722243807006995507790117331837) (237695781474100964733474996744441977855383516373128287432579447294309039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237695781474100964733474996744441977855383516373128287432579447294309039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1188478907370504823667374983722209889276917581865641437162897236471545195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237695781474100964733474996744441977855383516373128287432579447294309039 + (1397105852429845712966624177772922673962722243807006995507790117331837 : Int) * 5) * (1188478907370504823667374983722209889276917581865641437162897236471545195 : Int) = (244681310736250193298308117633306591225197127592163322410118397880968224 : Int) * 5 * 237695781474100964733474996744441977855383516373128287432579447294309039 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH3)) = N3.frac (244681310736250193298308117633306591225197127592163322410118397880968224) (1188478907370504823667374983722209889276917581865641437162897236471545195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1188478907370504823667374983722209889276917581865641437162897236471545195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1188478907370504823667374983722209889276917581865641437162897236471545195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244681310736250193298308117633306591225197127592163322410118397880968224 : Int) * 1188478907370504823667374983722209889276917581865641437162897236471545195 = (244681310736250193298308117633306591225197127592163322410118397880968224 : Int) * 1188478907370504823667374983722209889276917581865641437162897236471545195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH3)) = q11EdgeS000G029082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 2 3 q11EdgeS000G029082E2LogH3 q11EdgeS000G029082E2LogH2 q11EdgeS000G029082E2LogH3_exact hBridge32
theorem q11EdgeS000G029082E2LogH1_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 1 5 = q11EdgeS000G029082E2LogH1 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH1 = N3.frac (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409) (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E2LogH2 = N3.frac (244681310736250193298308117633306591225197127592163322410118397880968224) (1188478907370504823667374983722209889276917581865641437162897236471545195) := rfl
  have hInt19 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1188478907370504823667374983722209889276917581865641437162897236471545195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8372117976817477116481 : Int) * (244681310736250193298308117633306591225197127592163322410118397880968224 : Int) * (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) = (2048500800206223410503701477160608479374507158378101673052481398564206691632735988423907699744 : Int) * 209999052171739025138241 * 1188478907370504823667374983722209889276917581865641437162897236471545195 := rfl
  have hBridge23 : ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH2) = N3.frac (2048500800206223410503701477160608479374507158378101673052481398564206691632735988423907699744) (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 + (2048500800206223410503701477160608479374507158378101673052481398564206691632735988423907699744 : Int) * 3) * (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) = (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409 : Int) * 3 * 249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH2)) = N3.frac (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409) (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409 : Int) * 249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 = (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409 : Int) * 249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH2)) = q11EdgeS000G029082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 1 4 q11EdgeS000G029082E2LogH2 q11EdgeS000G029082E2LogH1 q11EdgeS000G029082E2LogH2_exact hBridge32
theorem q11EdgeS000G029082E2LogH0_exact : hsum (q11EdgeS000G029082E2LogY ^ 2) 0 6 = q11EdgeS000G029082E2LogH0 := by
  have hBridge1 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt2 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge6 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge8 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E2LogH0 = N3.frac (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524) (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E2LogH1 = N3.frac (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409) (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995) := rfl
  have hInt19 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8372117976817477116481 : Int) * (85241648824842901637419779716633064957915320501189732004592246093593270493902345621689825800409 : Int) * (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) = (713653140500029629460060569491962904221845947469549666522554783919387227521391989379295834271934031138077547150440729 : Int) * 209999052171739025138241 * 249579444073910034680748234718417369435622440028434890994619294085087191406808828899797754301995 := rfl
  have hBridge23 : ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH1) = N3.frac (713653140500029629460060569491962904221845947469549666522554783919387227521391989379295834271934031138077547150440729) (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 + (713653140500029629460060569491962904221845947469549666522554783919387227521391989379295834271934031138077547150440729 : Int) * 1) * (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) = (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524 : Int) * 1 * 52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH1)) = N3.frac (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524) (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524 : Int) * 52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 = (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524 : Int) * 52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082E2LogY ^ 2) * q11EdgeS000G029082E2LogH1)) = q11EdgeS000G029082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 0 5 q11EdgeS000G029082E2LogH1 q11EdgeS000G029082E2LogH0 q11EdgeS000G029082E2LogH1_exact hBridge32
theorem q11EdgeS000G029082E2LogP0_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082E2LogP0 := by
  have hBridge1 : q11EdgeS000G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082E2LogP1_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082E2LogP1 := by
  have hBridge1 : q11EdgeS000G029082E2LogP1 = N3.frac (8372117976817477116481) (209999052171739025138241) := rfl
  have hBridge2 : q11EdgeS000G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt4 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge8 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge10 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8372117976817477116481 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 1 * 209999052171739025138241 := rfl
  have hBridge15 : (q11EdgeS000G029082E2LogP0 * (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8372117976817477116481 : Int) * 209999052171739025138241 = (8372117976817477116481 : Int) * 209999052171739025138241 := rfl
  have hBridge19 : (q11EdgeS000G029082E2LogP0 * (q11EdgeS000G029082E2LogY ^ 2)) = q11EdgeS000G029082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 0 q11EdgeS000G029082E2LogP0 q11EdgeS000G029082E2LogP1 q11EdgeS000G029082E2LogP0_exact hBridge19
theorem q11EdgeS000G029082E2LogP2_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082E2LogP2 := by
  have hBridge1 : q11EdgeS000G029082E2LogP2 = N3.frac (70092359417750366300386720760882090441823361) (44099601913028768970363850650497374129160574081) := rfl
  have hBridge2 : q11EdgeS000G029082E2LogP1 = N3.frac (8372117976817477116481) (209999052171739025138241) := rfl
  have hBridge3 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt4 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge8 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge10 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge9.trans hBridge8
  have hInt11 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44099601913028768970363850650497374129160574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8372117976817477116481 : Int) * (8372117976817477116481 : Int) * (44099601913028768970363850650497374129160574081 : Int) = (70092359417750366300386720760882090441823361 : Int) * 209999052171739025138241 * 209999052171739025138241 := rfl
  have hBridge15 : (q11EdgeS000G029082E2LogP1 * (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (70092359417750366300386720760882090441823361) (44099601913028768970363850650497374129160574081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44099601913028768970363850650497374129160574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44099601913028768970363850650497374129160574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70092359417750366300386720760882090441823361 : Int) * 44099601913028768970363850650497374129160574081 = (70092359417750366300386720760882090441823361 : Int) * 44099601913028768970363850650497374129160574081 := rfl
  have hBridge19 : (q11EdgeS000G029082E2LogP1 * (q11EdgeS000G029082E2LogY ^ 2)) = q11EdgeS000G029082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 1 q11EdgeS000G029082E2LogP1 q11EdgeS000G029082E2LogP2 q11EdgeS000G029082E2LogP1_exact hBridge19
theorem q11EdgeS000G029082E2LogP3_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082E2LogP3 := by
  have hBridge1 : q11EdgeS000G029082E2LogP3 = N3.frac (586821502318899635048224714164994999367236372441254548434223912641) (9260874602887050574031493379653583552807149988563439770100497946531521) := rfl
  have hBridge2 : q11EdgeS000G029082E2LogP2 = N3.frac (70092359417750366300386720760882090441823361) (44099601913028768970363850650497374129160574081) := rfl
  have hBridge3 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt4 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge8 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge10 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge9.trans hBridge8
  have hInt11 : (44099601913028768970363850650497374129160574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9260874602887050574031493379653583552807149988563439770100497946531521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70092359417750366300386720760882090441823361 : Int) * (8372117976817477116481 : Int) * (9260874602887050574031493379653583552807149988563439770100497946531521 : Int) = (586821502318899635048224714164994999367236372441254548434223912641 : Int) * 44099601913028768970363850650497374129160574081 * 209999052171739025138241 := rfl
  have hBridge15 : (q11EdgeS000G029082E2LogP2 * (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (586821502318899635048224714164994999367236372441254548434223912641) (9260874602887050574031493379653583552807149988563439770100497946531521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9260874602887050574031493379653583552807149988563439770100497946531521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9260874602887050574031493379653583552807149988563439770100497946531521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586821502318899635048224714164994999367236372441254548434223912641 : Int) * 9260874602887050574031493379653583552807149988563439770100497946531521 = (586821502318899635048224714164994999367236372441254548434223912641 : Int) * 9260874602887050574031493379653583552807149988563439770100497946531521 := rfl
  have hBridge19 : (q11EdgeS000G029082E2LogP2 * (q11EdgeS000G029082E2LogY ^ 2)) = q11EdgeS000G029082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 2 q11EdgeS000G029082E2LogP2 q11EdgeS000G029082E2LogP3 q11EdgeS000G029082E2LogP2_exact hBridge19
theorem q11EdgeS000G029082E2LogP4_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082E2LogP4 := by
  have hBridge1 : q11EdgeS000G029082E2LogP4 = N3.frac (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321) (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561) := rfl
  have hBridge2 : q11EdgeS000G029082E2LogP3 = N3.frac (586821502318899635048224714164994999367236372441254548434223912641) (9260874602887050574031493379653583552807149988563439770100497946531521) := rfl
  have hBridge3 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt4 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge8 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge10 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge9.trans hBridge8
  have hInt11 : (9260874602887050574031493379653583552807149988563439770100497946531521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (586821502318899635048224714164994999367236372441254548434223912641 : Int) * (8372117976817477116481 : Int) * (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 : Int) = (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321 : Int) * 9260874602887050574031493379653583552807149988563439770100497946531521 * 209999052171739025138241 := rfl
  have hBridge15 : (q11EdgeS000G029082E2LogP3 * (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321) (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321 : Int) * 1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 = (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321 : Int) * 1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 := rfl
  have hBridge19 : (q11EdgeS000G029082E2LogP3 * (q11EdgeS000G029082E2LogY ^ 2)) = q11EdgeS000G029082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 3 q11EdgeS000G029082E2LogP3 q11EdgeS000G029082E2LogP4 q11EdgeS000G029082E2LogP3_exact hBridge19
theorem q11EdgeS000G029082E2LogP5_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082E2LogP5 := by
  have hBridge1 : q11EdgeS000G029082E2LogP5 = N3.frac (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401) (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201) := rfl
  have hBridge2 : q11EdgeS000G029082E2LogP4 = N3.frac (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321) (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561) := rfl
  have hBridge3 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt4 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge8 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge10 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge9.trans hBridge8
  have hInt11 : (1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4912938848747098468731784284916282448866268806906971018267148015450904852216862325336321 : Int) * (8372117976817477116481 : Int) * (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 : Int) = (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401 : Int) * 1944774888887610659849986244559096385212642389831960189568462031831848244728380484933488994561 * 209999052171739025138241 := rfl
  have hBridge15 : (q11EdgeS000G029082E2LogP4 * (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401) (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401 : Int) * 408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 = (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401 : Int) * 408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 := rfl
  have hBridge19 : (q11EdgeS000G029082E2LogP4 * (q11EdgeS000G029082E2LogY ^ 2)) = q11EdgeS000G029082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 4 q11EdgeS000G029082E2LogP4 q11EdgeS000G029082E2LogP5 q11EdgeS000G029082E2LogP4_exact hBridge19
theorem q11EdgeS000G029082E2LogP6_exact : (q11EdgeS000G029082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082E2LogP6 := by
  have hBridge1 : q11EdgeS000G029082E2LogP6 = N3.frac (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881) (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441) := rfl
  have hBridge2 : q11EdgeS000G029082E2LogP5 = N3.frac (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401) (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201) := rfl
  have hBridge3 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hInt4 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge8 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge10 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge9.trans hBridge8
  have hInt11 : (408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41131703654600543251432706990136143503474063017139271773601161114840110795712843857877905344007596199617006401 : Int) * (8372117976817477116481 : Int) * (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 : Int) = (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881 : Int) * 408400883353797316644480788287405868003594436791263744202708969190744803463278240571412959421243792563826895122107201 * 209999052171739025138241 := rfl
  have hBridge15 : (q11EdgeS000G029082E2LogP5 * (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881) (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881 : Int) * 85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 = (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881 : Int) * 85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 := rfl
  have hBridge19 : (q11EdgeS000G029082E2LogP5 * (q11EdgeS000G029082E2LogY ^ 2)) = q11EdgeS000G029082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2LogY ^ 2) 5 q11EdgeS000G029082E2LogP5 q11EdgeS000G029082E2LogP6 q11EdgeS000G029082E2LogP5_exact hBridge19
def q11EdgeS000G029082E2LogPositive : QI := ⟨((-492325123099 : Rat) / 274877906944), ((-1969300488721 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082E2LogPositive_exact : logPos q11EdgeS000G029082E2LogArgument q11EdgeS000G029082E2LogK = q11EdgeS000G029082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082E2LogArgument q11EdgeS000G029082E2LogK q11EdgeS000G029082E2LogDown q11EdgeS000G029082E2LogUp q11EdgeS000G029082E2LogY q11EdgeS000G029082E2LogH0 q11EdgeS000G029082E2LogP6 q11EdgeS000G029082E2LogPositive
    q11EdgeS000G029082E2LogDown_exact q11EdgeS000G029082E2LogUp_exact q11EdgeS000G029082E2LogY_exact q11EdgeS000G029082E2LogH0_exact q11EdgeS000G029082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E2LogDown = N3.frac (183378628385) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G029082E2LogUp = N3.frac (733514513541) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082E2LogY = N3.frac (-91499278559) (458256535329) := rfl
  have hBridge7 : q11EdgeS000G029082E2LogH0 = N3.frac (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524) (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795) := rfl
  have hBridge8 : q11EdgeS000G029082E2LogP6 = N3.frac (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881) (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183378628385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183378628384 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458256535329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458256535328 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91499278559 : Int) * 1 < (0 : Int) * 458256535329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91499278558 rfl
  have hBridge16 : q11EdgeS000G029082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082E2LogY) = N3.frac (91499278559) (458256535329) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91499278559) (458256535329))
  have hInt18 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91499278559 : Int) * (53125099837570685265501761733042382631349798669015063505870205830064970338642099529377292293331554076829195754487531524 : Int) * (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) = (-4860908308512565784960662569716891562938938634584776737890693094943780538083486026643095671356707804620166669803794821206769793916 : Int) * 458256535329 * 52411446697070655636041701163550419727127952721545513839347651046145583111120707539997996459059620045691118207337090795 := rfl
  have hBridge22 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0) = N3.frac (-4860908308512565784960662569716891562938938634584776737890693094943780538083486026643095671356707804620166669803794821206769793916) (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4860908308512565784960662569716891562938938634584776737890693094943780538083486026643095671356707804620166669803794821206769793916 : Int) * (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) = (-9721816617025131569921325139433783125877877269169553475781386189887561076166972053286191342713415609240333339607589642413539587832 : Int) * 1 * 24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) = N3.frac (-9721816617025131569921325139433783125877877269169553475781386189887561076166972053286191342713415609240333339607589642413539587832) (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39301821116203962321209197660070058173977509336807572292586963404453009678386599836838355547206427848384643924945838206073317427182001154979002809597089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91499278559 : Int) * (344359475583810329754199115633536995195059488536386091352539977995092763804132160867258694597626681859742413698942288845258799594881 : Int) * (39301821116203962321209197660070058173977509336807572292586963404453009678386599836838355547206427848384643924945838206073317427182001154979002809597089 : Int) = (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * 458256535329 * 85763798410398386668262414296419632881952136522494587833180041845637347891114989512722440493992616877489969613311980817237392453794246573441 := rfl
  have hBridge32 : ((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) = N3.frac (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479) (39301821116203962321209197660070058173977509336807572292586963404453009678386599836838355547206427848384643924945838206073317427182001154979002809597089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458256535329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91499278559 : Int) * (-91499278559 : Int) * (209999052171739025138241 : Int) = (8372117976817477116481 : Int) * 458256535329 * 458256535329 := rfl
  have hBridge37 : (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) = N3.frac (8372117976817477116481) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082E2LogY ^ 2) = (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogY) := pow_two q11EdgeS000G029082E2LogY
  have hBridge39 : (q11EdgeS000G029082E2LogY ^ 2) = N3.frac (8372117976817477116481) (209999052171739025138241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 209999052171739025138241 - (8372117976817477116481 : Int) * 1) * (209999052171739025138241 : Int) = (201626934194921548021760 : Int) * 1 * 209999052171739025138241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2)) = N3.frac (201626934194921548021760) (209999052171739025138241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39301821116203962321209197660070058173977509336807572292586963404453009678386599836838355547206427848384643924945838206073317427182001154979002809597089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (209999052171739025138241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37734959362849263333411778066237340031339311256087761623580953637604595720411004707197240543591092679185148085043450896823563884770796358667315749847040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201626934194921548021760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * 209999052171739025138241 * (37734959362849263333411778066237340031339311256087761623580953637604595720411004707197240543591092679185148085043450896823563884770796358667315749847040 : Int) = (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * 39301821116203962321209197660070058173977509336807572292586963404453009678386599836838355547206427848384643924945838206073317427182001154979002809597089 * (201626934194921548021760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))) = N3.frac (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479) (37734959362849263333411778066237340031339311256087761623580953637604595720411004707197240543591092679185148085043450896823563884770796358667315749847040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37734959362849263333411778066237340031339311256087761623580953637604595720411004707197240543591092679185148085043450896823563884770796358667315749847040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * (18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 : Int) = (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * 1 * 37734959362849263333411778066237340031339311256087761623580953637604595720411004707197240543591092679185148085043450896823563884770796358667315749847040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2)))) = N3.frac (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479) (18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G029082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G029082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G029082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G029082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733514513541 : Int) * 274877906944 - (183378628385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G029082E2LogUp - q11EdgeS000G029082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733514513540 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183378628385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (733514513540 : Int) = (1 : Int) * 1099511627776 * (183378628385 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082E2LogUp - q11EdgeS000G029082E2LogDown) / q11EdgeS000G029082E2LogDown) = N3.frac (1) (733514513540) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9721816617025131569921325139433783125877877269169553475781386189887561076166972053286191342713415609240333339607589642413539587832 : Int) * 18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 - (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * 24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555) * (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) = (-588054026214971862916530561239792933373321704296640719691994719572280852107366289508903488813778112232409966633006691978860155795257131092428126258316179 : Int) * 24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 * 18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) = N3.frac (-588054026214971862916530561239792933373321704296640719691994719572280852107366289508903488813778112232409966633006691978860155795257131092428126258316179) (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-588054026214971862916530561239792933373321704296640719691994719572280852107366289508903488813778112232409966633006691978860155795257131092428126258316179 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040) * (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 : Int) = (-248151477757883911396862147356714928258765875063034649440989107131731892486184626966075470423260009595177586521548805423413079405330513454530670230085297049374391882019 : Int) * 1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogK : Rat) * L2.hi)) = N3.frac (-248151477757883911396862147356714928258765875063034649440989107131731892486184626966075470423260009595177586521548805423413079405330513454530670230085297049374391882019) (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9721816617025131569921325139433783125877877269169553475781386189887561076166972053286191342713415609240333339607589642413539587832 : Int) * 18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 + (31508643580874220512801110881304453285784592682166858179839276518756723130359481102443902319702952183775443279026538050717373350577972969456479 : Int) * 24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555) * (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) = (-588054021362640751461900602268421857652435898285813446638298559877032268218830927433543399037417154998155330331588427008773295984781635103420288962018413 : Int) * 24017887974980159265286936794971803324757389206044363462202475281941177216238592247586568544930271675585568505002084694910998196555 * 18867479681424631666705889033118670015669655628043880811790476818802297860205502353598620271795546339592574042521725448411781942385398179333657874923520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) = N3.frac (-588054021362640751461900602268421857652435898285813446638298559877032268218830927433543399037417154998155330331588427008773295984781635103420288962018413) (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733514513540 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-588054021362640751461900602268421857652435898285813446638298559877032268218830927433543399037417154998155330331588427008773295984781635103420288962018413 : Int) * 733514513540 + (1 : Int) * 1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040) * (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) = (-588054021360660155429167198422790905045899777597391487205831924102402566520280161311185285619757056819032044121405352351905105914193509505629849828605037 : Int) * 1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 * 733514513540 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogUp - q11EdgeS000G029082E2LogDown) / q11EdgeS000G029082E2LogDown)) = N3.frac (-588054021360660155429167198422790905045899777597391487205831924102402566520280161311185285619757056819032044121405352351905105914193509505629849828605037) (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-588054021360660155429167198422790905045899777597391487205831924102402566520280161311185285619757056819032044121405352351905105914193509505629849828605037 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040) * (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 : Int) = (-248151477294940671470498302038116999104932997559606237225892068630316921779998154871748139160243051093759271584581160373054087183153774018776495916650839907534660349661 : Int) * 1452795935469696638336353455550137591206563483359378822507866715047776935235823681227093760928257068148628201274172859527707209563675659808691656369111040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogUp - q11EdgeS000G029082E2LogDown) / q11EdgeS000G029082E2LogDown)) + ((q11EdgeS000G029082E2LogK : Rat) * L2.lo)) = N3.frac (-248151477294940671470498302038116999104932997559606237225892068630316921779998154871748139160243051093759271584581160373054087183153774018776495916650839907534660349661) (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1969300492396 : Int) * 138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 ≤ (-248151477757883911396862147356714928258765875063034649440989107131731892486184626966075470423260009595177586521548805423413079405330513454530670230085297049374391882019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101148880840796877657962935663396247126338126496652521414589310396314468870503901733602880341275600468979801948832560530524914386015223136427506301872539351169164640256 rfl
  have hInt115 : (-248151477757883911396862147356714928258765875063034649440989107131731892486184626966075470423260009595177586521548805423413079405330513454530670230085297049374391882019 : Int) * 1099511627776 < ((-1969300492396 : Int)+1) * 138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37400536222887265249785616234619499105366917616447418170892973677303174031472081049437525020687392022611480063551173173823383645188586583487088002127460648830835359743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogK : Rat) * L2.hi))) = N3.frac (-1969300492396) 1099511627776 := root129_rdn_cert (-1969300492396 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1969300488721 : Int)-1) * 138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 < (-248151477294940671470498302038116999104932997559606237225892068630316921779998154871748139160243051093759271584581160373054087183153774018776495916650839907534660349661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82065888196881777676069672347058045102590590275941128840395744339538612835386969608903611076334247406919935216599962119348170713502285721375230516984271804948560216063 rfl
  have hInt119 : (-248151477294940671470498302038116999104932997559606237225892068630316921779998154871748139160243051093759271584581160373054087183153774018776495916650839907534660349661 : Int) * 1099511627776 ≤ (-1969300488721 : Int) * 138549417063684142907748551898015746231705044113099939585482284073617642901975982783040405361962992491591282012383733704348298031203809719914594304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56483528866802365231678879550957701129114453837158810745086539734079030066589013174136794285628745084671346795783771585000127317701523998539363787015728195051439783936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogUp - q11EdgeS000G029082E2LogDown) / q11EdgeS000G029082E2LogDown)) + ((q11EdgeS000G029082E2LogK : Rat) * L2.lo))) = N3.frac (-1969300488721) 1099511627776 := root129_rup_cert (-1969300488721 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082E2LogPositive.lo = N3.frac (-492325123099) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G029082E2LogPositive.hi = N3.frac (-1969300488721) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1969300492396 : Int) * 274877906944 = (-492325123099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogK : Rat) * L2.hi))) = q11EdgeS000G029082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1969300488721 : Int) * 1099511627776 = (-1969300488721 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082E2LogY * q11EdgeS000G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E2LogY) * q11EdgeS000G029082E2LogP6) / ((1 : Rat) - (q11EdgeS000G029082E2LogY ^ 2))))) + ((q11EdgeS000G029082E2LogUp - q11EdgeS000G029082E2LogDown) / q11EdgeS000G029082E2LogDown)) + ((q11EdgeS000G029082E2LogK : Rat) * L2.lo))) = q11EdgeS000G029082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082E2LogValue : QI := ⟨((-492325123099 : Rat) / 274877906944), ((-1969300488721 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082E2LogValue_exact : logI q11EdgeS000G029082E2LogArgument = q11EdgeS000G029082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082E2LogArgument q11EdgeS000G029082E2LogK q11EdgeS000G029082E2LogPositive q11EdgeS000G029082E2LogValue q11EdgeS000G029082E2LogK_exact q11EdgeS000G029082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E2LogArgument = N3.frac (4173818987965306788421034674207797011534081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (4173818987965306788421034674207797011534081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4173818987965306788421034674207797011534080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082E2LogPositive.lo = N3.frac (-492325123099) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G029082E2LogPositive.hi = N3.frac (-1969300488721) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082E2LogValue.lo = N3.frac (-492325123099) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G029082E2LogValue.hi = N3.frac (-1969300488721) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-492325123099 : Int) * 274877906944 = (-492325123099 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G029082E2LogPositive.lo = q11EdgeS000G029082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1969300488721 : Int) * 1099511627776 = (-1969300488721 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082E2LogPositive.hi = q11EdgeS000G029082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082E2AtanMagnitude : Rat := ((2026494192767402363009 : Rat) / 259114404550000000000)
def q11EdgeS000G029082E2AtanReduced : Rat := ((259114404550000000000 : Rat) / 2026494192767402363009)
def q11EdgeS000G029082E2AtanRatio : Rat := ((-990036574567402363009 : Rat) / 8365091175619609452036)
def q11EdgeS000G029082E2AtanDown : Rat := ((-130130885941 : Rat) / 1099511627776)
def q11EdgeS000G029082E2AtanUp : Rat := ((-32532721485 : Rat) / 274877906944)
def q11EdgeS000G029082E2AtanIndex : Nat := 1
theorem q11EdgeS000G029082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082E2AtanArgument = q11EdgeS000G029082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082E2AtanArgument = N3.frac (2026494192767402363009) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (2026494192767402363009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026494192767402363009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082E2AtanMagnitude = N3.frac (2026494192767402363009) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2026494192767402363009 : Int) * 259114404550000000000 = (2026494192767402363009 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082E2AtanArgument = q11EdgeS000G029082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082E2AtanMagnitude = q11EdgeS000G029082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G029082E2AtanMagnitude = N3.frac (2026494192767402363009) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (2026494192767402363009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1767379788217402363008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (2026494192767402363009 : Int) = (259114404550000000000 : Int) * 1 * (2026494192767402363009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082E2AtanMagnitude) = N3.frac (259114404550000000000) (2026494192767402363009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082E2AtanReduced = N3.frac (259114404550000000000) (2026494192767402363009) := rfl
  have hInt14 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 2026494192767402363009 = (259114404550000000000 : Int) * 2026494192767402363009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082E2AtanMagnitude) = q11EdgeS000G029082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082E2AtanIndex_exact : atIdx q11EdgeS000G029082E2AtanReduced = q11EdgeS000G029082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G029082E2AtanReduced = N3.frac (259114404550000000000) (2026494192767402363009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2026494192767402363009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026494192767402363008 rfl
  have hInt12 : (1 : Int) * 2026494192767402363009 ≤ (259114404550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46421043632597636991 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G029082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2026494192767402363009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026494192767402363008 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (259114404550000000000 : Int) * 8 < (3 : Int) * 2026494192767402363009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4006567341902207089026 rfl
  have hBridge25 : q11EdgeS000G029082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G029082E2AtanIndex]
theorem q11EdgeS000G029082E2AtanRatio_exact : (q11EdgeS000G029082E2AtanReduced - (q11EdgeS000G029082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082E2AtanReduced * ((q11EdgeS000G029082E2AtanIndex : Rat) / 4)) = q11EdgeS000G029082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G029082E2AtanReduced = N3.frac (259114404550000000000) (2026494192767402363009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G029082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G029082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G029082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8105976771069609452036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 4 - (1 : Int) * 2026494192767402363009) * (8105976771069609452036 : Int) = (-990036574567402363009 : Int) * 2026494192767402363009 * 4 := rfl
  have hBridge16 : (q11EdgeS000G029082E2AtanReduced - ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-990036574567402363009) (8105976771069609452036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (1 : Int) * (2026494192767402363009 : Int) = (64778601137500000000 : Int) * 2026494192767402363009 * 4 := rfl
  have hBridge22 : (q11EdgeS000G029082E2AtanReduced * ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (64778601137500000000) (2026494192767402363009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2026494192767402363009 + (64778601137500000000 : Int) * 1) * (2026494192767402363009 : Int) = (2091272793904902363009 : Int) * 1 * 2026494192767402363009 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082E2AtanReduced * ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2091272793904902363009) (2026494192767402363009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8105976771069609452036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2026494192767402363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8365091175619609452036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2091272793904902363009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-990036574567402363009 : Int) * 2026494192767402363009 * (8365091175619609452036 : Int) = (-990036574567402363009 : Int) * 8105976771069609452036 * (2091272793904902363009 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082E2AtanReduced - ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082E2AtanReduced * ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-990036574567402363009) (8365091175619609452036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082E2AtanRatio = N3.frac (-990036574567402363009) (8365091175619609452036) := rfl
  have hInt35 : (8365091175619609452036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8365091175619609452036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-990036574567402363009 : Int) * 8365091175619609452036 = (-990036574567402363009 : Int) * 8365091175619609452036 := rfl
  have hBridge38 : ((q11EdgeS000G029082E2AtanReduced - ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082E2AtanReduced * ((q11EdgeS000G029082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082E2AtanDown_exact : rdn q11EdgeS000G029082E2AtanRatio = q11EdgeS000G029082E2AtanDown := by
  have hBridge1 : q11EdgeS000G029082E2AtanRatio = N3.frac (-990036574567402363009) (8365091175619609452036) := rfl
  have hInt2 : 0 < (8365091175619609452036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130130885941 : Int) * 8365091175619609452036 ≤ (-990036574567402363009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241222425887786887892 rfl
  have hInt4 : (-990036574567402363009 : Int) * 1099511627776 < ((-130130885941 : Int)+1) * 8365091175619609452036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8123868749731822564143 rfl
  have hBridge5 : (rdn q11EdgeS000G029082E2AtanRatio) = N3.frac (-130130885941) 1099511627776 := root129_rdn_cert (-130130885941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130130885941 : Int) * 1099511627776 = (-130130885941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082E2AtanRatio) = q11EdgeS000G029082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082E2AtanUp_exact : rup q11EdgeS000G029082E2AtanRatio = q11EdgeS000G029082E2AtanUp := by
  have hBridge1 : q11EdgeS000G029082E2AtanRatio = N3.frac (-990036574567402363009) (8365091175619609452036) := rfl
  have hInt2 : 0 < (8365091175619609452036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130130885940 : Int)-1) * 8365091175619609452036 < (-990036574567402363009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241222425887786887891 rfl
  have hInt4 : (-990036574567402363009 : Int) * 1099511627776 ≤ (-130130885940 : Int) * 8365091175619609452036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8123868749731822564144 rfl
  have hBridge5 : (rup q11EdgeS000G029082E2AtanRatio) = N3.frac (-130130885940) 1099511627776 := root129_rup_cert (-130130885940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082E2AtanUp = N3.frac (-32532721485) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130130885940 : Int) * 274877906944 = (-32532721485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082E2AtanRatio) = q11EdgeS000G029082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082E2AtanH0 : Rat := ((1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G029082E2AtanH1 : Rat := ((349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G029082E2AtanH2 : Rat := ((173186590334382136663585079067091904072197274624508865192140350572400775499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G029082E2AtanH3 : Rat := ((143130383543233095168573067252549741556333772259855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G029082E2AtanH4 : Rat := ((13145777588478814958668607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G029082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082E2AtanP1 : Rat := ((16934047475789551455481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G029082E2AtanP2 : Rat := ((286761963912294479287764597421802165524941361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G029082E2AtanP3 : Rat := ((4856040711141444774422951982516996017186453223637368606984727049641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G029082E2AtanP4 : Rat := ((82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G029082E2AtanP5 : Rat := ((1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G029082E2AtanP6 : Rat := ((23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G029082E2AtanH6_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 6 0 = q11EdgeS000G029082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082E2AtanH5_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 5 1 = q11EdgeS000G029082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16934047475789551455481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH6)) = q11EdgeS000G029082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E2AtanDown ^ 2) 5 0 q11EdgeS000G029082E2AtanH6 q11EdgeS000G029082E2AtanH5 q11EdgeS000G029082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aabfbc88fc2bf452 : q11EdgeS000G029082E2AtanH4 = N3.frac (13145777588478814958668607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanH4_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 4 2 = q11EdgeS000G029082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH4 = N3.frac (13145777588478814958668607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aabfbc88fc2bf452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16934047475789551455481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16934047475789551455481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH5) = N3.frac (-16934047475789551455481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16934047475789551455481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145777588478814958668607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH5)) = N3.frac (13145777588478814958668607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145777588478814958668607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145777588478814958668607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH5)) = q11EdgeS000G029082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E2AtanDown ^ 2) 4 1 q11EdgeS000G029082E2AtanH5 q11EdgeS000G029082E2AtanH4 q11EdgeS000G029082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8e94c159c4c5af3 : q11EdgeS000G029082E2AtanH3 = N3.frac (143130383543233095168573067252549741556333772259855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanH3_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 3 3 = q11EdgeS000G029082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH3 = N3.frac (143130383543233095168573067252549741556333772259855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8e94c159c4c5af3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E2AtanH4 = N3.frac (13145777588478814958668607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aabfbc88fc2bf452
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16934047475789551455481 : Int) * (13145777588478814958668607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-222611221789470533370247312337468198514792784967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH4) = N3.frac (-222611221789470533370247312337468198514792784967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-222611221789470533370247312337468198514792784967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143130383543233095168573067252549741556333772259855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH4)) = N3.frac (143130383543233095168573067252549741556333772259855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143130383543233095168573067252549741556333772259855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143130383543233095168573067252549741556333772259855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH4)) = q11EdgeS000G029082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E2AtanDown ^ 2) 3 2 q11EdgeS000G029082E2AtanH4 q11EdgeS000G029082E2AtanH3 q11EdgeS000G029082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b59466c77667567e : q11EdgeS000G029082E2AtanH2 = N3.frac (173186590334382136663585079067091904072197274624508865192140350572400775499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanH2_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 2 4 = q11EdgeS000G029082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH2 = N3.frac (173186590334382136663585079067091904072197274624508865192140350572400775499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b59466c77667567e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E2AtanH3 = N3.frac (143130383543233095168573067252549741556333772259855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8e94c159c4c5af3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16934047475789551455481 : Int) * (143130383543233095168573067252549741556333772259855 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-346253815735582393032274701291405798944726233235482332379732671113716465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH3) = N3.frac (-346253815735582393032274701291405798944726233235482332379732671113716465) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-346253815735582393032274701291405798944726233235482332379732671113716465 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173186590334382136663585079067091904072197274624508865192140350572400775499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH3)) = N3.frac (173186590334382136663585079067091904072197274624508865192140350572400775499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173186590334382136663585079067091904072197274624508865192140350572400775499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173186590334382136663585079067091904072197274624508865192140350572400775499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH3)) = q11EdgeS000G029082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E2AtanDown ^ 2) 2 3 q11EdgeS000G029082E2AtanH3 q11EdgeS000G029082E2AtanH2 q11EdgeS000G029082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12fc0a00c2472aa2 : q11EdgeS000G029082E2AtanH1 = N3.frac (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanH1_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 1 5 = q11EdgeS000G029082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH1 = N3.frac (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12fc0a00c2472aa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E2AtanH2 = N3.frac (173186590334382136663585079067091904072197274624508865192140350572400775499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b59466c77667567e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16934047475789551455481 : Int) * (173186590334382136663585079067091904072197274624508865192140350572400775499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2932749942892542951521390935103343266175631354567240910807622135723420189542951438788688574060019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH2) = N3.frac (-2932749942892542951521390935103343266175631354567240910807622135723420189542951438788688574060019) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2932749942892542951521390935103343266175631354567240910807622135723420189542951438788688574060019 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH2)) = N3.frac (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH2)) = q11EdgeS000G029082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E2AtanDown ^ 2) 1 4 q11EdgeS000G029082E2AtanH2 q11EdgeS000G029082E2AtanH1 q11EdgeS000G029082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a4d1d8780ad4b05 : q11EdgeS000G029082E2AtanH0 = N3.frac (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanH0_exact : hsum (-q11EdgeS000G029082E2AtanDown ^ 2) 0 6 = q11EdgeS000G029082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge8 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (-16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E2AtanH0 = N3.frac (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a4d1d8780ad4b05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E2AtanH1 = N3.frac (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12fc0a00c2472aa2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16934047475789551455481 : Int) * (349505110984057620643657190582872755643270614834280466130454243154942834564262739315000055770475021 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5918536142435127985190742057521859452822737346844510241283805588547663013124953562363325364298726083884796700697304040101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH1) = N3.frac (-5918536142435127985190742057521859452822737346844510241283805588547663013124953562363325364298726083884796700697304040101) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5918536142435127985190742057521859452822737346844510241283805588547663013124953562363325364298726083884796700697304040101 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH1)) = N3.frac (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082E2AtanDown ^ 2)) * q11EdgeS000G029082E2AtanH1)) = q11EdgeS000G029082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E2AtanDown ^ 2) 0 5 q11EdgeS000G029082E2AtanH1 q11EdgeS000G029082E2AtanH0 q11EdgeS000G029082E2AtanH1_exact hBridge33
theorem q11EdgeS000G029082E2AtanP0_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0cdf85559c6be5e2 : q11EdgeS000G029082E2AtanP1 = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanP1_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP1 = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cdf85559c6be5e2
  have hBridge2 : q11EdgeS000G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge10 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16934047475789551455481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E2AtanP0 * (q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16934047475789551455481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16934047475789551455481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E2AtanP0 * (q11EdgeS000G029082E2AtanDown ^ 2)) = q11EdgeS000G029082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2AtanDown ^ 2) 0 q11EdgeS000G029082E2AtanP0 q11EdgeS000G029082E2AtanP1 q11EdgeS000G029082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f4a68d7b20cd40a : q11EdgeS000G029082E2AtanP2 = N3.frac (286761963912294479287764597421802165524941361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanP2_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP2 = N3.frac (286761963912294479287764597421802165524941361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f4a68d7b20cd40a
  have hBridge2 : q11EdgeS000G029082E2AtanP1 = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0cdf85559c6be5e2
  have hBridge3 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge10 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16934047475789551455481 : Int) * (16934047475789551455481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (286761963912294479287764597421802165524941361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E2AtanP1 * (q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (286761963912294479287764597421802165524941361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286761963912294479287764597421802165524941361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (286761963912294479287764597421802165524941361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E2AtanP1 * (q11EdgeS000G029082E2AtanDown ^ 2)) = q11EdgeS000G029082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2AtanDown ^ 2) 1 q11EdgeS000G029082E2AtanP1 q11EdgeS000G029082E2AtanP2 q11EdgeS000G029082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f799103e336f21b1 : q11EdgeS000G029082E2AtanP3 = N3.frac (4856040711141444774422951982516996017186453223637368606984727049641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanP3_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP3 = N3.frac (4856040711141444774422951982516996017186453223637368606984727049641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f799103e336f21b1
  have hBridge2 : q11EdgeS000G029082E2AtanP2 = N3.frac (286761963912294479287764597421802165524941361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f4a68d7b20cd40a
  have hBridge3 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge10 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286761963912294479287764597421802165524941361 : Int) * (16934047475789551455481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4856040711141444774422951982516996017186453223637368606984727049641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E2AtanP2 * (q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (4856040711141444774422951982516996017186453223637368606984727049641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4856040711141444774422951982516996017186453223637368606984727049641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4856040711141444774422951982516996017186453223637368606984727049641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E2AtanP2 * (q11EdgeS000G029082E2AtanDown ^ 2)) = q11EdgeS000G029082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2AtanDown ^ 2) 2 q11EdgeS000G029082E2AtanP2 q11EdgeS000G029082E2AtanP3 q11EdgeS000G029082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7eb272d067c6d9c5 : q11EdgeS000G029082E2AtanP4 = N3.frac (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanP4_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP4 = N3.frac (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7eb272d067c6d9c5
  have hBridge2 : q11EdgeS000G029082E2AtanP3 = N3.frac (4856040711141444774422951982516996017186453223637368606984727049641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f799103e336f21b1
  have hBridge3 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge10 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4856040711141444774422951982516996017186453223637368606984727049641 : Int) * (16934047475789551455481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E2AtanP3 * (q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E2AtanP3 * (q11EdgeS000G029082E2AtanDown ^ 2)) = q11EdgeS000G029082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2AtanDown ^ 2) 3 q11EdgeS000G029082E2AtanP3 q11EdgeS000G029082E2AtanP4 q11EdgeS000G029082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_afbfd8eb9b67dbec : q11EdgeS000G029082E2AtanP5 = N3.frac (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanP5_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP5 = N3.frac (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afbfd8eb9b67dbec
  have hBridge2 : q11EdgeS000G029082E2AtanP4 = N3.frac (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7eb272d067c6d9c5
  have hBridge3 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge10 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82232423946836081261525652616095004009110183487131436408032993235123064411256562488532321 : Int) * (16934047475789551455481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E2AtanP4 * (q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E2AtanP4 * (q11EdgeS000G029082E2AtanDown ^ 2)) = q11EdgeS000G029082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2AtanDown ^ 2) 4 q11EdgeS000G029082E2AtanP4 q11EdgeS000G029082E2AtanP5 q11EdgeS000G029082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c82652a6fb67f011 : q11EdgeS000G029082E2AtanP6 = N3.frac (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanP6_exact : (q11EdgeS000G029082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G029082E2AtanP6 = N3.frac (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c82652a6fb67f011
  have hBridge2 : q11EdgeS000G029082E2AtanP5 = N3.frac (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afbfd8eb9b67dbec
  have hBridge3 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-130130885941 : Int) * (-130130885941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16934047475789551455481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E2AtanDown ^ 2) = (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanDown) := pow_two q11EdgeS000G029082E2AtanDown
  have hBridge10 : (q11EdgeS000G029082E2AtanDown ^ 2) = N3.frac (16934047475789551455481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1392527771164975806140588358856274716630243385419010271254537776459440454616761995942170998158872996417061101401 : Int) * (16934047475789551455481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E2AtanP5 * (q11EdgeS000G029082E2AtanDown ^ 2)) = N3.frac (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E2AtanP5 * (q11EdgeS000G029082E2AtanDown ^ 2)) = q11EdgeS000G029082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E2AtanDown ^ 2) 5 q11EdgeS000G029082E2AtanP5 q11EdgeS000G029082E2AtanP6 q11EdgeS000G029082E2AtanP5_exact hBridge19
def q11EdgeS000G029082E2AtanSeries : QI := ⟨((-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547 : Rat) / (6435 * 2 ^ 520)), ((-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G029082E2AtanShifted : QI := ⟨((267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557 : Rat) / (613689422607421875 * 2 ^ 520)), ((267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS000G029082E2AtanPositive : QI := ⟨((3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661 : Rat) / (613689422607421875 * 2 ^ 520)), ((3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS000G029082E2AtanValue : QI := ⟨((198410034505 : Rat) / 137438953472), ((1587280276043 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66784ac4be9a553c : q11EdgeS000G029082E2AtanSeries.lo = N3.frac (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4a161ed9d1fdc54 : q11EdgeS000G029082E2AtanSeries.hi = N3.frac (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanSeries_exact : atser q11EdgeS000G029082E2AtanRatio = q11EdgeS000G029082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082E2AtanRatio q11EdgeS000G029082E2AtanDown q11EdgeS000G029082E2AtanUp q11EdgeS000G029082E2AtanH0 q11EdgeS000G029082E2AtanP6 q11EdgeS000G029082E2AtanSeries
    q11EdgeS000G029082E2AtanDown_exact q11EdgeS000G029082E2AtanUp_exact q11EdgeS000G029082E2AtanH0_exact q11EdgeS000G029082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E2AtanDown = N3.frac (-130130885941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082E2AtanUp = N3.frac (-32532721485) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G029082E2AtanH0 = N3.frac (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a4d1d8780ad4b05
  have hBridge7 : q11EdgeS000G029082E2AtanP6 = N3.frac (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c82652a6fb67f011
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-130130885941 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130130885940 rfl
  have hBridge11 : q11EdgeS000G029082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-130130885941 : Int) * (1272295153510584623894489248083969018340381630103621128609892575899072909885211437779311124509369500476887273425812705181019 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-165564895504772973428242163560865825116229939021425973098211622678584942363915421012328154273081212052381962884888913463139843247153879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanH0) = N3.frac (-165564895504772973428242163560865825116229939021425973098211622678584942363915421012328154273081212052381962884888913463139843247153879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G029082E2AtanDown) = N3.frac (130130885941) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-130130885941) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (130130885941 : Int) * (23581131388263108686932139344012945589103370348495232201597822928460610987645279199965997797346000641325342336696041303186668478228881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) = N3.frac (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) / (13 : Rat)) = N3.frac (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-165564895504772973428242163560865825116229939021425973098211622678584942363915421012328154273081212052381962884888913463139843247153879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanH0) - (((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) / (13 : Rat))) = N3.frac (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-165564895504772973428242163560865825116229939021425973098211622678584942363915421012328154273081212052381962884888913463139843247153879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3068633519045801582637252502182867183683049739278714482608436613457422371144439187737874990444689641968820974689370969611209355572182555103062021 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2602023800966216331545877425015705172807809706493516782679360628654092402120707058167409059078377290166865030704053546814963353203788695545357292427609071836757 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanH0) + (((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) / (13 : Rat))) = N3.frac (-2602023800966216331545877425015705172807809706493516782679360628654092402120707058167409059078377290166865030704053546814963353203788695545357292427609071836757) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-32532721485 : Int) * 1099511627776 - (-130130885941 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS000G029082E2AtanUp - q11EdgeS000G029082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2602023800966216331545877425015705172807809706493516782679360628654092402120707058167409059078377290166865030704053546814963353203788695545357292427609071836757 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanH0) + (((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G029082E2AtanUp - q11EdgeS000G029082E2AtanDown)) = N3.frac (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G029082E2AtanSeries.lo = N3.frac (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66784ac4be9a553c
  have hBridge53 : q11EdgeS000G029082E2AtanSeries.hi = N3.frac (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4a161ed9d1fdc54
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanH0) - (((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) / (13 : Rat))) = q11EdgeS000G029082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G029082E2AtanDown * q11EdgeS000G029082E2AtanH0) + (((-q11EdgeS000G029082E2AtanDown) * q11EdgeS000G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G029082E2AtanUp - q11EdgeS000G029082E2AtanDown)) = q11EdgeS000G029082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aa20000f810803d3 : q11EdgeS000G029082E2AtanShifted.lo = N3.frac (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6d3520de8ff89c7 : q11EdgeS000G029082E2AtanShifted.hi = N3.frac (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanShifted_exact : atanS q11EdgeS000G029082E2AtanReduced = q11EdgeS000G029082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082E2AtanReduced q11EdgeS000G029082E2AtanRatio q11EdgeS000G029082E2AtanIndex q11EdgeS000G029082E2AtanSeries q11EdgeS000G029082E2AtanShifted
    q11EdgeS000G029082E2AtanIndex_exact q11EdgeS000G029082E2AtanRatio_exact q11EdgeS000G029082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G029082E2AtanSeries.lo = N3.frac (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66784ac4be9a553c
  have hBridge9 : q11EdgeS000G029082E2AtanSeries.hi = N3.frac (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4a161ed9d1fdc54
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2602023800969254278729732768582516052784970745005363001921246555991874754368029906314842053874237786407405273449602679579905830463703792807373753157161103237547 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G029082E2AtanSeries.lo) = N3.frac (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2602023800946127879624594015006764594634090681316024553631311539298313727085517791028103867312903120393651459869640060513197101585456487821861072311663094554197 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G029082E2AtanSeries.hi) = N3.frac (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G029082E2AtanShifted.lo = N3.frac (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa20000f810803d3
  have hBridge21 : q11EdgeS000G029082E2AtanShifted.hi = N3.frac (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6d3520de8ff89c7
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G029082E2AtanSeries.lo) = q11EdgeS000G029082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G029082E2AtanSeries.hi) = q11EdgeS000G029082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G029082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_88ca7d2586e92038 : q11EdgeS000G029082E2AtanPositive.lo = N3.frac (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_267ec4c79aa98aac : q11EdgeS000G029082E2AtanPositive.hi = N3.frac (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E2AtanPositive_exact : atanP q11EdgeS000G029082E2AtanMagnitude = q11EdgeS000G029082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082E2AtanMagnitude q11EdgeS000G029082E2AtanReduced q11EdgeS000G029082E2AtanShifted q11EdgeS000G029082E2AtanPositive
    q11EdgeS000G029082E2AtanReduced_exact q11EdgeS000G029082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E2AtanMagnitude = N3.frac (2026494192767402363009) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (2026494192767402363009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1767379788217402363008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082E2AtanShifted.lo = N3.frac (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa20000f810803d3
  have hBridge24 : q11EdgeS000G029082E2AtanShifted.hi = N3.frac (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6d3520de8ff89c7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (267881308237776627985499955128925079068467397751507602923202736727378649714870185550151924416483880067416990128849487492368371570191625769988277256329448724485644460521612219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082E2AtanShifted.hi) = N3.frac (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (267881308235571122695533970162771750013941202670614352110380029279374575847838564795280827142991202120452489237391063961027998469715219261830398300652780053232066858892991557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082E2AtanShifted.lo) = N3.frac (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082E2AtanPositive.lo = N3.frac (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88ca7d2586e92038
  have hBridge46 : q11EdgeS000G029082E2AtanPositive.hi = N3.frac (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267ec4c79aa98aac
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082E2AtanShifted.hi) = q11EdgeS000G029082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082E2AtanShifted.lo) = q11EdgeS000G029082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082E2AtanValue_exact : atanI q11EdgeS000G029082E2AtanArgument = q11EdgeS000G029082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082E2AtanArgument q11EdgeS000G029082E2AtanMagnitude q11EdgeS000G029082E2AtanPositive q11EdgeS000G029082E2AtanValue
    q11EdgeS000G029082E2AtanMagnitude_exact q11EdgeS000G029082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E2AtanArgument = N3.frac (2026494192767402363009) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (2026494192767402363009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026494192767402363009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082E2AtanPositive.lo = N3.frac (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88ca7d2586e92038
  have hBridge10 : q11EdgeS000G029082E2AtanPositive.hi = N3.frac (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267ec4c79aa98aac
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1587280276040 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1999843777663915593176261241632505988435820695509773186282550209849408324413313179286830571943341080921164126244086274958232232563799133644753355060585328010422456737842855936 rfl
  have hInt13 : (3040886260113722933439209848851846129064308718524481905346480452797280943740087193393934639540642884430679699299415240280521516352627245002455118740615543296012201215499246661 : Int) * 1099511627776 < ((1587280276040 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106583078517251700177226328276054066015588461118939005749947785520453773573094896780553732468378244205431454991998630736199072023478116785063552443178127989577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS000G029082E2AtanPositive.lo) = N3.frac (1587280276040) 1099511627776 := root129_rdn_cert (1587280276040 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1587280276043 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211968788320864123429864685113163812141381884281879344177085772530309289795193004033641527605389329954242381646688666352030128304132423367590793727610461316188161206206332927 rfl
  have hInt17 : (3040886260115928438739707968098905294585602351454917956431560206028428578567281304125655047304067602757981121712932260437494867359284076039085154219228598219414863354646684603 : Int) * 1099511627776 ≤ (1587280276043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1894458067860303169923622884795396242310027272346832847855412222839552808191215072033742776806329995172353199589396239342401176283144827062226113776152994683811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS000G029082E2AtanPositive.hi) = N3.frac (1587280276043) 1099511627776 := root129_rup_cert (1587280276043 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082E2AtanValue.lo = N3.frac (198410034505) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G029082E2AtanValue.hi = N3.frac (1587280276043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587280276040 : Int) * 137438953472 = (198410034505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082E2AtanPositive.lo) = q11EdgeS000G029082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587280276043 : Int) * 1099511627776 = (1587280276043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082E2AtanPositive.hi) = q11EdgeS000G029082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082E2 : EV := ⟨⟨((-190515170821 : Rat) / 274877906944), ((-762060682539 : Rat) / 1099511627776)⟩, ⟨((-492325123099 : Rat) / 549755813888), ((-1969300488721 : Rat) / 2199023255552)⟩, ⟨((198410034505 : Rat) / 137438953472), ((1587280276043 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082E2AtU_exact : edge q11EdgeS000G029082E2U q11EdgeS000G029082Y = q11EdgeS000G029082E2 := by
  refine q11Edge082_exact q11EdgeS000G029082E2U q11EdgeS000G029082Y q11EdgeS000G029082E2LogArgument q11EdgeS000G029082E2AtanArgument q11EdgeS000G029082E2LogValue q11EdgeS000G029082E2AtanValue q11EdgeS000G029082E2
    q11EdgeS000G029082E2LogArgument_exact q11EdgeS000G029082E2AtanArgument_exact q11EdgeS000G029082E2LogValue_exact q11EdgeS000G029082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E2U = N3.frac (2026494192767402363009) (5002560602377731205000) := rfl
  have hBridge5 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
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
  have hInt17 : 0 < (5002560602377731205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002560602377731204999 rfl
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (2026494192767402363009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026494192767402363009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082E2LogValue.lo = N3.frac (-492325123099) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G029082E2LogValue.hi = N3.frac (-1969300488721) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-492325123099 : Int) * (549755813888 : Int) = (-492325123099 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) = N3.frac (-492325123099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1969300488721 : Int) * (2199023255552 : Int) = (-1969300488721 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) = N3.frac (-1969300488721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082E2AtanValue.lo = N3.frac (198410034505) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G029082E2AtanValue.hi = N3.frac (1587280276043) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-492325123099 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1042080936987 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1042080936987) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2026494192767402363009 : Int) * (-1042080936987 : Int) * (2750186775484213166611669975040000 : Int) = (-2111770967197768852994456628713883 : Int) * 5002560602377731205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2111770967197768852994456628713883) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074291709173520768207683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (198410034505 : Int) * (1074291709173520768207683584 : Int) = (80329528042981295308984375 : Int) * 1000512120475546241 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.lo) = N3.frac (80329528042981295308984375) (1074291709173520768207683584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074291709173520768207683584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2111770967197768852994456628713883 : Int) * 1074291709173520768207683584 + (80329528042981295308984375 : Int) * 2750186775484213166611669975040000) * (2750186775484213166611669975040000 : Int) = (-1906127375407736737003456628713883 : Int) * 2750186775484213166611669975040000 * 1074291709173520768207683584 := rfl
  have hBridge57 : ((q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.lo)) = N3.frac (-1906127375407736737003456628713883) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1969300488721 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4168323744273 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4168323744273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2026494192767402363009 : Int) * (-4168323744273 : Int) * (11000747101936852666446679900160000 : Int) = (-8447083861343709253557622830797457 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8447083861343709253557622830797457) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1587280276043 : Int) * (8594333673388166145661468672 : Int) = (642636224345064961243203125 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.hi) = N3.frac (642636224345064961243203125) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8447083861343709253557622830797457 : Int) * 8594333673388166145661468672 + (642636224345064961243203125 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-7624509494182026103166322830797457 : Int) * 11000747101936852666446679900160000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.hi)) = N3.frac (-7624509494182026103166322830797457) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750186775484213166611669975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-762060683284 : Int) * 2750186775484213166611669975040000 ≤ (-1906127375407736737003456628713883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1164934296453145891470866531745792 rfl
  have hInt80 : (-1906127375407736737003456628713883 : Int) * 1099511627776 < ((-762060683284 : Int)+1) * 2750186775484213166611669975040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585252479031067275140803443294207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.lo))) = N3.frac (-762060683284) 1099511627776 := root129_rdn_cert (-762060683284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-762060682539 : Int)-1) * 11000747101936852666446679900160000 < (-7624509494182026103166322830797457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10278976637650117878404484975034367 rfl
  have hInt84 : (-7624509494182026103166322830797457 : Int) * 1099511627776 ≤ (-762060682539 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721770464286734788042194925125632 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.hi))) = N3.frac (-762060682539) 1099511627776 := root129_rup_cert (-762060682539 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082E2.g.lo = N3.frac (-190515170821) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-762060683284 : Int) * 274877906944 = (-190515170821 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.lo))) = q11EdgeS000G029082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082E2.g.hi = N3.frac (-762060682539) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-762060682539 : Int) * 1099511627776 = (-762060682539 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E2AtanValue.hi))) = q11EdgeS000G029082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082E2.l.lo = N3.frac (-492325123099) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-492325123099 : Int) * 549755813888 = (-492325123099 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.lo) = q11EdgeS000G029082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082E2.l.hi = N3.frac (-1969300488721) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1969300488721 : Int) * 2199023255552 = (-1969300488721 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E2LogValue.hi) = q11EdgeS000G029082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082E2.a.lo = N3.frac (198410034505) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198410034505 : Int) * 137438953472 = (198410034505 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G029082E2AtanValue.lo = q11EdgeS000G029082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082E2.a.hi = N3.frac (1587280276043) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1587280276043 : Int) * 1099511627776 = (1587280276043 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082E2AtanValue.hi = q11EdgeS000G029082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082E2_exact : edge (q11EdgeS000G029082X - 2) q11EdgeS000G029082Y = q11EdgeS000G029082E2 := by
  rw [q11EdgeS000G029082E2U_exact]
  exact q11EdgeS000G029082E2AtU_exact

end Li2Lean.P0.Q11Data
end
