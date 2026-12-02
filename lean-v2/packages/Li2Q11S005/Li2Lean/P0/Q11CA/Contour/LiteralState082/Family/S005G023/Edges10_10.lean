/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G023.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G023082F01U : Rat := ((56260496884665793260341 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082F01LogArgument : Rat := ((3878711840250591393624971843220403498603436281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082F01AtanArgument : Rat := ((56260496884665793260341 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082F01U_exact : q11EdgeS005G023082X + frequencyEdge 1 = q11EdgeS005G023082F01U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 2 + (3 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (56260496884665793260341 : Int) * 32210325147922502045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X + frequencyEdge 1) = N3.frac (56260496884665793260341) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082F01U = N3.frac (56260496884665793260341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56260496884665793260341 : Int) * 32210325147922502045000 = (56260496884665793260341 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X + frequencyEdge 1) = q11EdgeS005G023082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082F01LogArgument_exact : q11EdgeS005G023082F01U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082F01LogArgument := by
  have hBridge1 : q11EdgeS005G023082F01U = N3.frac (56260496884665793260341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56260496884665793260341 : Int) * (56260496884665793260341 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (3165243509709489428754049343220403498603436281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01U * q11EdgeS005G023082F01U) = N3.frac (3165243509709489428754049343220403498603436281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01U ^ 2) = (q11EdgeS005G023082F01U * q11EdgeS005G023082F01U) := pow_two q11EdgeS005G023082F01U
  have hBridge8 : (q11EdgeS005G023082F01U ^ 2) = N3.frac (3165243509709489428754049343220403498603436281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3165243509709489428754049343220403498603436281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (3878711840250591393624971843220403498603436281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082F01U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (3878711840250591393624971843220403498603436281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082F01LogArgument = N3.frac (3878711840250591393624971843220403498603436281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3878711840250591393624971843220403498603436281 : Int) * 1037505046134888753246295861253029182025000000 = (3878711840250591393624971843220403498603436281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082F01U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082F01AtanArgument_exact : q11EdgeS005G023082F01U / q11EdgeS005G023082Y = q11EdgeS005G023082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G023082F01U = N3.frac (56260496884665793260341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56260496884665793260341 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (56260496884665793260341 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01U / q11EdgeS005G023082Y) = N3.frac (56260496884665793260341) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082F01AtanArgument = N3.frac (56260496884665793260341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56260496884665793260341 : Int) * 26710827964350000000000 = (56260496884665793260341 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F01U / q11EdgeS005G023082Y) = q11EdgeS005G023082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082F01LogK : Int := 2
def q11EdgeS005G023082F01LogDown : Rat := ((1027630849853 : Rat) / 1099511627776)
def q11EdgeS005G023082F01LogUp : Rat := ((513815424927 : Rat) / 549755813888)
def q11EdgeS005G023082F01LogY : Rat := ((-71880777923 : Rat) / 2127142477629)
theorem q11EdgeS005G023082F01LogK_exact : logRed q11EdgeS005G023082F01LogArgument = q11EdgeS005G023082F01LogK := by
  have hBridge1 : q11EdgeS005G023082F01LogArgument = N3.frac (3878711840250591393624971843220403498603436281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-103230701483950560037972104605489684810589879 : Int) * 3878711840250591393624971843220403498603436281 + (385927900413427000540999850053772828677913920 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082F01LogArgument.num = (3878711840250591393624971843220403498603436281 : Int) ∧ q11EdgeS005G023082F01LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-103230701483950560037972104605489684810589879) (385927900413427000540999850053772828677913920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 3878711840250591393624971843220403498603436281 := by decide +kernel
  have hInt6 : (3878711840250591393624971843220403498603436281 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3878711840250591393624971843220403498603436281 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4150020184539555012985183445012116728100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3878711840250591393624971843220403498603436281 : Int) * 1 * (4150020184539555012985183445012116728100000000 : Int) = (3878711840250591393624971843220403498603436281 : Int) * 1037505046134888753246295861253029182025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F01LogArgument / pow2z (2 : Int)) = N3.frac (3878711840250591393624971843220403498603436281) (4150020184539555012985183445012116728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (4150020184539555012985183445012116728100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3878711840250591393624971843220403498603436281 : Int) * 3 ≤ (4 : Int) * 4150020184539555012985183445012116728100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4150020184539555012985183445012116728100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4150020184539555012985183445012116728100000000 ≤ (3878711840250591393624971843220403498603436281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 149 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3878711840250591393624971843220403498603436281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G023082F01LogDown_exact : rdn (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK) = q11EdgeS005G023082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogArgument = N3.frac (3878711840250591393624971843220403498603436281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4150020184539555012985183445012116728100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3878711840250591393624971843220403498603436281 : Int) * 1 * (4150020184539555012985183445012116728100000000 : Int) = (3878711840250591393624971843220403498603436281 : Int) * 1037505046134888753246295861253029182025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK) = N3.frac (3878711840250591393624971843220403498603436281) (4150020184539555012985183445012116728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4150020184539555012985183445012116728100000000 : Nat) := by decide +kernel
  have hInt17 : (1027630849853 : Int) * 4150020184539555012985183445012116728100000000 ≤ (3878711840250591393624971843220403498603436281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3878711840250591393624971843220403498603436281 : Int) * 1099511627776 < ((1027630849853 : Int)+1) * 4150020184539555012985183445012116728100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK)) = N3.frac (1027630849853) 1099511627776 := root129_rdn_cert (1027630849853 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F01LogDown = N3.frac (1027630849853) (1099511627776) := by simp only [q11EdgeS005G023082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1027630849853 : Int) * 1099511627776 = (1027630849853 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK)) = q11EdgeS005G023082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F01LogUp_exact : rup (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK) = q11EdgeS005G023082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogArgument = N3.frac (3878711840250591393624971843220403498603436281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4150020184539555012985183445012116728100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3878711840250591393624971843220403498603436281 : Int) * 1 * (4150020184539555012985183445012116728100000000 : Int) = (3878711840250591393624971843220403498603436281 : Int) * 1037505046134888753246295861253029182025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK) = N3.frac (3878711840250591393624971843220403498603436281) (4150020184539555012985183445012116728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4150020184539555012985183445012116728100000000 : Nat) := by decide +kernel
  have hInt17 : ((1027630849854 : Int)-1) * 4150020184539555012985183445012116728100000000 < (3878711840250591393624971843220403498603436281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3878711840250591393624971843220403498603436281 : Int) * 1099511627776 ≤ (1027630849854 : Int) * 4150020184539555012985183445012116728100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK)) = N3.frac (1027630849854) 1099511627776 := root129_rup_cert (1027630849854 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F01LogUp = N3.frac (513815424927) (549755813888) := by simp only [q11EdgeS005G023082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1027630849854 : Int) * 549755813888 = (513815424927 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082F01LogArgument / pow2z q11EdgeS005G023082F01LogK)) = q11EdgeS005G023082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F01LogY_exact : logCoordinate q11EdgeS005G023082F01LogDown = q11EdgeS005G023082F01LogY := by
  have hBridge1 : q11EdgeS005G023082F01LogDown = N3.frac (1027630849853) (1099511627776) := by simp only [q11EdgeS005G023082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1027630849853 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-71880777923 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082F01LogDown - (1 : Rat)) = N3.frac (-71880777923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1027630849853 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2127142477629 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F01LogDown + (1 : Rat)) = N3.frac (2127142477629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-71880777923 : Int) * 1099511627776 * (2127142477629 : Int) = (-71880777923 : Int) * 1099511627776 * (2127142477629 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082F01LogDown - (1 : Rat)) / (q11EdgeS005G023082F01LogDown + (1 : Rat))) = N3.frac (-71880777923) (2127142477629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082F01LogDown = ((q11EdgeS005G023082F01LogDown - (1 : Rat)) / (q11EdgeS005G023082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082F01LogDown = N3.frac (-71880777923) (2127142477629) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-71880777923 : Int) * 2127142477629 = (-71880777923 : Int) * 2127142477629 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082F01LogDown = q11EdgeS005G023082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082F01LogH0 : Rat := ((730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212 : Rat) / 730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385)
def q11EdgeS005G023082F01LogH1 : Rat := ((53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763 : Rat) / 161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985)
def q11EdgeS005G023082F01LogH2 : Rat := ((7138790050035761628200974144762803599009358560108424129874906969457291453792 : Rat) / 35664834333967604023468319510054119358129721470579912953513223386076572122585)
def q11EdgeS005G023082F01LogH3 : Rat := ((225405710857141378231884542526296497049460514459495 : Rat) / 1576438548867551024803362595784790027026295865791837)
def q11EdgeS005G023082F01LogH4 : Rat := ((5535398659731487690869268 : Rat) / 49772086321470048420078051)
def q11EdgeS005G023082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F01LogP1 : Rat := ((5166846234815644193929 : Rat) / 4524735120133640765461641)
def q11EdgeS005G023082F01LogP2 : Rat := ((26696300014228599020037314077862088160457041 : Rat) / 20473227907370792529913799945257013338003842412881)
def q11EdgeS005G023082F01LogP3 : Rat := ((137935677212025865367768123661114207343773476850898311618677504089 : Rat) / 92635933334980789671346284441699011319817458365142631048086294509289797721)
def q11EdgeS005G023082F01LogP4 : Rat := ((712692434449701896239697325706666142819421422227072010627143000762532518869678006475681 : Rat) / 419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161)
def q11EdgeS005G023082F01LogP5 : Rat := ((3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649 : Rat) / 1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201)
def q11EdgeS005G023082F01LogP6 : Rat := ((19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921 : Rat) / 8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841)
theorem q11EdgeS005G023082F01LogH6_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 6 0 = q11EdgeS005G023082F01LogH6 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082F01LogH5_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 5 1 = q11EdgeS005G023082F01LogH5 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5166846234815644193929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4524735120133640765461641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH6)) = q11EdgeS005G023082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 5 0 q11EdgeS005G023082F01LogH6 q11EdgeS005G023082F01LogH5 q11EdgeS005G023082F01LogH6_exact hBridge32
theorem q11EdgeS005G023082F01LogH4_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 4 2 = q11EdgeS005G023082F01LogH4 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH4 = N3.frac (5535398659731487690869268) (49772086321470048420078051) := by simp only [q11EdgeS005G023082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49772086321470048420078051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5166846234815644193929 : Int) * (1 : Int) * (49772086321470048420078051 : Int) = (5166846234815644193929 : Int) * 4524735120133640765461641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH5) = N3.frac (5166846234815644193929) (49772086321470048420078051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49772086321470048420078051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49772086321470048420078051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49772086321470048420078051 + (5166846234815644193929 : Int) * 9) * (49772086321470048420078051 : Int) = (5535398659731487690869268 : Int) * 9 * 49772086321470048420078051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH5)) = N3.frac (5535398659731487690869268) (49772086321470048420078051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49772086321470048420078051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49772086321470048420078051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5535398659731487690869268 : Int) * 49772086321470048420078051 = (5535398659731487690869268 : Int) * 49772086321470048420078051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH5)) = q11EdgeS005G023082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 4 1 q11EdgeS005G023082F01LogH5 q11EdgeS005G023082F01LogH4 q11EdgeS005G023082F01LogH5_exact hBridge32
theorem q11EdgeS005G023082F01LogH3_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 3 3 = q11EdgeS005G023082F01LogH3 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH3 = N3.frac (225405710857141378231884542526296497049460514459495) (1576438548867551024803362595784790027026295865791837) := by simp only [q11EdgeS005G023082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F01LogH4 = N3.frac (5535398659731487690869268) (49772086321470048420078051) := by simp only [q11EdgeS005G023082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49772086321470048420078051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (225205506981078717829051799397827146718042266541691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5166846234815644193929 : Int) * (5535398659731487690869268 : Int) * (225205506981078717829051799397827146718042266541691 : Int) = (28600553723237200404677589781335761631178273972 : Int) * 4524735120133640765461641 * 49772086321470048420078051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH4) = N3.frac (28600553723237200404677589781335761631178273972) (225205506981078717829051799397827146718042266541691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (225205506981078717829051799397827146718042266541691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1576438548867551024803362595784790027026295865791837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 225205506981078717829051799397827146718042266541691 + (28600553723237200404677589781335761631178273972 : Int) * 7) * (1576438548867551024803362595784790027026295865791837 : Int) = (225405710857141378231884542526296497049460514459495 : Int) * 7 * 225205506981078717829051799397827146718042266541691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH4)) = N3.frac (225405710857141378231884542526296497049460514459495) (1576438548867551024803362595784790027026295865791837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1576438548867551024803362595784790027026295865791837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1576438548867551024803362595784790027026295865791837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (225405710857141378231884542526296497049460514459495 : Int) * 1576438548867551024803362595784790027026295865791837 = (225405710857141378231884542526296497049460514459495 : Int) * 1576438548867551024803362595784790027026295865791837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH4)) = q11EdgeS005G023082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 3 2 q11EdgeS005G023082F01LogH4 q11EdgeS005G023082F01LogH3 q11EdgeS005G023082F01LogH4_exact hBridge32
theorem q11EdgeS005G023082F01LogH2_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 2 4 = q11EdgeS005G023082F01LogH2 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH2 = N3.frac (7138790050035761628200974144762803599009358560108424129874906969457291453792) (35664834333967604023468319510054119358129721470579912953513223386076572122585) := by simp only [q11EdgeS005G023082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F01LogH3 = N3.frac (225405710857141378231884542526296497049460514459495) (1576438548867551024803362595784790027026295865791837) := by simp only [q11EdgeS005G023082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1576438548867551024803362595784790027026295865791837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7132966866793520804693663902010823871625944294115982590702644677215314424517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5166846234815644193929 : Int) * (225405710857141378231884542526296497049460514459495 : Int) * (7132966866793520804693663902010823871625944294115982590702644677215314424517 : Int) = (1164636648448164701462048550395945476682853198488307834452458448395405855 : Int) * 4524735120133640765461641 * 1576438548867551024803362595784790027026295865791837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH3) = N3.frac (1164636648448164701462048550395945476682853198488307834452458448395405855) (7132966866793520804693663902010823871625944294115982590702644677215314424517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7132966866793520804693663902010823871625944294115982590702644677215314424517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35664834333967604023468319510054119358129721470579912953513223386076572122585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7132966866793520804693663902010823871625944294115982590702644677215314424517 + (1164636648448164701462048550395945476682853198488307834452458448395405855 : Int) * 5) * (35664834333967604023468319510054119358129721470579912953513223386076572122585 : Int) = (7138790050035761628200974144762803599009358560108424129874906969457291453792 : Int) * 5 * 7132966866793520804693663902010823871625944294115982590702644677215314424517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH3)) = N3.frac (7138790050035761628200974144762803599009358560108424129874906969457291453792) (35664834333967604023468319510054119358129721470579912953513223386076572122585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35664834333967604023468319510054119358129721470579912953513223386076572122585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35664834333967604023468319510054119358129721470579912953513223386076572122585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7138790050035761628200974144762803599009358560108424129874906969457291453792 : Int) * 35664834333967604023468319510054119358129721470579912953513223386076572122585 = (7138790050035761628200974144762803599009358560108424129874906969457291453792 : Int) * 35664834333967604023468319510054119358129721470579912953513223386076572122585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH3)) = q11EdgeS005G023082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 2 3 q11EdgeS005G023082F01LogH3 q11EdgeS005G023082F01LogH2 q11EdgeS005G023082F01LogH3_exact hBridge32
theorem q11EdgeS005G023082F01LogH1_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 1 5 = q11EdgeS005G023082F01LogH1 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH1 = N3.frac (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763) (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985) := by simp only [q11EdgeS005G023082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F01LogH2 = N3.frac (7138790050035761628200974144762803599009358560108424129874906969457291453792) (35664834333967604023468319510054119358129721470579912953513223386076572122585) := by simp only [q11EdgeS005G023082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35664834333967604023468319510054119358129721470579912953513223386076572122585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5166846234815644193929 : Int) * (7138790050035761628200974144762803599009358560108424129874906969457291453792 : Int) * (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) = (36885030491166659189981695825856634749540777505468002252805861660495031074572436929747796390428768 : Int) * 4524735120133640765461641 * 35664834333967604023468319510054119358129721470579912953513223386076572122585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH2) = N3.frac (36885030491166659189981695825856634749540777505468002252805861660495031074572436929747796390428768) (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 + (36885030491166659189981695825856634749540777505468002252805861660495031074572436929747796390428768 : Int) * 3) * (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) = (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763 : Int) * 3 * 161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH2)) = N3.frac (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763) (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763 : Int) * 161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 = (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763 : Int) * 161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH2)) = q11EdgeS005G023082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 1 4 q11EdgeS005G023082F01LogH2 q11EdgeS005G023082F01LogH1 q11EdgeS005G023082F01LogH2_exact hBridge32
theorem q11EdgeS005G023082F01LogH0_exact : hsum (q11EdgeS005G023082F01LogY ^ 2) 0 6 = q11EdgeS005G023082F01LogH0 := by
  have hBridge1 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge8 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F01LogH0 = N3.frac (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212) (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385) := by simp only [q11EdgeS005G023082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F01LogH1 = N3.frac (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763) (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985) := by simp only [q11EdgeS005G023082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5166846234815644193929 : Int) * (53828194518708267535088133485227053242078675591876680525078071378169456064066991133400317132646182763 : Int) * (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) = (278122004175911908987199806340199735039282868584774975220956917723527599877493947980265122155677299640012428852485949045827 : Int) * 4524735120133640765461641 * 161373928464651302627694455368203589821987404443113637568475796549526883098977256089411708008767261985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH1) = N3.frac (278122004175911908987199806340199735039282868584774975220956917723527599877493947980265122155677299640012428852485949045827) (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 + (278122004175911908987199806340199735039282868584774975220956917723527599877493947980265122155677299640012428852485949045827 : Int) * 1) * (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) = (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212 : Int) * 1 * 730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH1)) = N3.frac (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212) (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212 : Int) * 730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 = (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212 : Int) * 730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F01LogY ^ 2) * q11EdgeS005G023082F01LogH1)) = q11EdgeS005G023082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 0 5 q11EdgeS005G023082F01LogH1 q11EdgeS005G023082F01LogH0 q11EdgeS005G023082F01LogH1_exact hBridge32
theorem q11EdgeS005G023082F01LogP0_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F01LogP0 := by
  have hBridge1 : q11EdgeS005G023082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082F01LogP1_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F01LogP1 := by
  have hBridge1 : q11EdgeS005G023082F01LogP1 = N3.frac (5166846234815644193929) (4524735120133640765461641) := by simp only [q11EdgeS005G023082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge10 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5166846234815644193929 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 1 * 4524735120133640765461641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogP0 * (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5166846234815644193929 : Int) * 4524735120133640765461641 = (5166846234815644193929 : Int) * 4524735120133640765461641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F01LogP0 * (q11EdgeS005G023082F01LogY ^ 2)) = q11EdgeS005G023082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 0 q11EdgeS005G023082F01LogP0 q11EdgeS005G023082F01LogP1 q11EdgeS005G023082F01LogP0_exact hBridge19
theorem q11EdgeS005G023082F01LogP2_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F01LogP2 := by
  have hBridge1 : q11EdgeS005G023082F01LogP2 = N3.frac (26696300014228599020037314077862088160457041) (20473227907370792529913799945257013338003842412881) := by simp only [q11EdgeS005G023082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F01LogP1 = N3.frac (5166846234815644193929) (4524735120133640765461641) := by simp only [q11EdgeS005G023082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge10 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge9.trans hBridge8
  have hInt11 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20473227907370792529913799945257013338003842412881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5166846234815644193929 : Int) * (5166846234815644193929 : Int) * (20473227907370792529913799945257013338003842412881 : Int) = (26696300014228599020037314077862088160457041 : Int) * 4524735120133640765461641 * 4524735120133640765461641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogP1 * (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (26696300014228599020037314077862088160457041) (20473227907370792529913799945257013338003842412881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20473227907370792529913799945257013338003842412881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20473227907370792529913799945257013338003842412881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26696300014228599020037314077862088160457041 : Int) * 20473227907370792529913799945257013338003842412881 = (26696300014228599020037314077862088160457041 : Int) * 20473227907370792529913799945257013338003842412881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F01LogP1 * (q11EdgeS005G023082F01LogY ^ 2)) = q11EdgeS005G023082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 1 q11EdgeS005G023082F01LogP1 q11EdgeS005G023082F01LogP2 q11EdgeS005G023082F01LogP1_exact hBridge19
theorem q11EdgeS005G023082F01LogP3_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F01LogP3 := by
  have hBridge1 : q11EdgeS005G023082F01LogP3 = N3.frac (137935677212025865367768123661114207343773476850898311618677504089) (92635933334980789671346284441699011319817458365142631048086294509289797721) := by simp only [q11EdgeS005G023082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F01LogP2 = N3.frac (26696300014228599020037314077862088160457041) (20473227907370792529913799945257013338003842412881) := by simp only [q11EdgeS005G023082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge10 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge9.trans hBridge8
  have hInt11 : (20473227907370792529913799945257013338003842412881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (92635933334980789671346284441699011319817458365142631048086294509289797721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26696300014228599020037314077862088160457041 : Int) * (5166846234815644193929 : Int) * (92635933334980789671346284441699011319817458365142631048086294509289797721 : Int) = (137935677212025865367768123661114207343773476850898311618677504089 : Int) * 20473227907370792529913799945257013338003842412881 * 4524735120133640765461641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogP2 * (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (137935677212025865367768123661114207343773476850898311618677504089) (92635933334980789671346284441699011319817458365142631048086294509289797721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92635933334980789671346284441699011319817458365142631048086294509289797721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (92635933334980789671346284441699011319817458365142631048086294509289797721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137935677212025865367768123661114207343773476850898311618677504089 : Int) * 92635933334980789671346284441699011319817458365142631048086294509289797721 = (137935677212025865367768123661114207343773476850898311618677504089 : Int) * 92635933334980789671346284441699011319817458365142631048086294509289797721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F01LogP2 * (q11EdgeS005G023082F01LogY ^ 2)) = q11EdgeS005G023082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 2 q11EdgeS005G023082F01LogP2 q11EdgeS005G023082F01LogP3 q11EdgeS005G023082F01LogP2_exact hBridge19
theorem q11EdgeS005G023082F01LogP4_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F01LogP4 := by
  have hBridge1 : q11EdgeS005G023082F01LogP4 = N3.frac (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681) (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161) := by simp only [q11EdgeS005G023082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F01LogP3 = N3.frac (137935677212025865367768123661114207343773476850898311618677504089) (92635933334980789671346284441699011319817458365142631048086294509289797721) := by simp only [q11EdgeS005G023082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge10 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge9.trans hBridge8
  have hInt11 : (92635933334980789671346284441699011319817458365142631048086294509289797721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137935677212025865367768123661114207343773476850898311618677504089 : Int) * (5166846234815644193929 : Int) * (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 : Int) = (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681 : Int) * 92635933334980789671346284441699011319817458365142631048086294509289797721 * 4524735120133640765461641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogP3 * (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681) (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681 : Int) * 419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 = (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681 : Int) * 419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F01LogP3 * (q11EdgeS005G023082F01LogY ^ 2)) = q11EdgeS005G023082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 3 q11EdgeS005G023082F01LogP3 q11EdgeS005G023082F01LogP4 q11EdgeS005G023082F01LogP3_exact hBridge19
theorem q11EdgeS005G023082F01LogP5_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F01LogP5 := by
  have hBridge1 : q11EdgeS005G023082F01LogP5 = N3.frac (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649) (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201) := by simp only [q11EdgeS005G023082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F01LogP4 = N3.frac (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681) (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161) := by simp only [q11EdgeS005G023082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge10 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge9.trans hBridge8
  have hInt11 : (419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (712692434449701896239697325706666142819421422227072010627143000762532518869678006475681 : Int) * (5166846234815644193929 : Int) * (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 : Int) = (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649 : Int) * 419153060947146240591414169787541791745421829722373084593443627401368527529811054777692748074720161 * 4524735120133640765461641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogP4 * (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649) (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649 : Int) * 1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 = (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649 : Int) * 1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F01LogP4 * (q11EdgeS005G023082F01LogY ^ 2)) = q11EdgeS005G023082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 4 q11EdgeS005G023082F01LogP4 q11EdgeS005G023082F01LogP5 q11EdgeS005G023082F01LogP4_exact hBridge19
theorem q11EdgeS005G023082F01LogP6_exact : (q11EdgeS005G023082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F01LogP6 := by
  have hBridge1 : q11EdgeS005G023082F01LogP6 = N3.frac (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921) (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841) := by simp only [q11EdgeS005G023082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F01LogP5 = N3.frac (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649) (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201) := by simp only [q11EdgeS005G023082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge10 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge9.trans hBridge8
  have hInt11 : (1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3682372221518037551224762662480130070118784393854733488294216705779163648049499813249608487226990471386340649 : Int) * (5166846234815644193929 : Int) * (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 : Int) = (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921 : Int) * 1896556575579068994490507750871545463313344253432700784457631258178510066071918688180072847866335965575041057390925054844201 * 4524735120133640765461641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F01LogP5 * (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921) (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921 : Int) * 8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 = (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921 : Int) * 8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F01LogP5 * (q11EdgeS005G023082F01LogY ^ 2)) = q11EdgeS005G023082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01LogY ^ 2) 5 q11EdgeS005G023082F01LogP5 q11EdgeS005G023082F01LogP6 q11EdgeS005G023082F01LogP5_exact hBridge19
def q11EdgeS005G023082F01LogPositive : QI := ⟨((1449908679125 : Rat) / 1099511627776), ((181238584891 : Rat) / 137438953472)⟩
theorem q11EdgeS005G023082F01LogPositive_exact : logPos q11EdgeS005G023082F01LogArgument q11EdgeS005G023082F01LogK = q11EdgeS005G023082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082F01LogArgument q11EdgeS005G023082F01LogK q11EdgeS005G023082F01LogDown q11EdgeS005G023082F01LogUp q11EdgeS005G023082F01LogY q11EdgeS005G023082F01LogH0 q11EdgeS005G023082F01LogP6 q11EdgeS005G023082F01LogPositive
    q11EdgeS005G023082F01LogDown_exact q11EdgeS005G023082F01LogUp_exact q11EdgeS005G023082F01LogY_exact q11EdgeS005G023082F01LogH0_exact q11EdgeS005G023082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F01LogDown = N3.frac (1027630849853) (1099511627776) := by simp only [q11EdgeS005G023082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F01LogUp = N3.frac (513815424927) (549755813888) := by simp only [q11EdgeS005G023082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F01LogY = N3.frac (-71880777923) (2127142477629) := by simp only [q11EdgeS005G023082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082F01LogH0 = N3.frac (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212) (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385) := by simp only [q11EdgeS005G023082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F01LogP6 = N3.frac (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921) (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841) := by simp only [q11EdgeS005G023082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1027630849853 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2127142477629 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-71880777923 : Int) * 1 < (0 : Int) * 2127142477629 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082F01LogY) = N3.frac (71880777923) (2127142477629) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-71880777923) (2127142477629))
  have hInt18 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-71880777923 : Int) * (730452403602117474787832683891885203110676820440174576991408991316449903037566188897308311550695024046030819524358632064063212 : Int) * (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) = (-52505487006645371457781752693313659626608309320283935876069935183683170896998178350540886995037604779753886267844115320404994850806068676 : Int) * 2127142477629 * 730174281597941562878845484085545003375637537571589802016188034398726375437688694949328046428539346746390807095506146115017385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0) = N3.frac (-52505487006645371457781752693313659626608309320283935876069935183683170896998178350540886995037604779753886267844115320404994850806068676) (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-52505487006645371457781752693313659626608309320283935876069935183683170896998178350540886995037604779753886267844115320404994850806068676 : Int) * (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) = (-105010974013290742915563505386627319253216618640567871752139870367366341793996356701081773990075209559507772535688230640809989701612137352 : Int) * 1 * 1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) = N3.frac (-105010974013290742915563505386627319253216618640567871752139870367366341793996356701081773990075209559507772535688230640809989701612137352) (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18253894799906851375768798087547268004003043290846435797784037163360604656864726743918528754167140385085978411182880616954423272186267974428874907488176967482989 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71880777923 : Int) * (19026251047940191606982867817381947741166338661067412613273645627415816472771951245269556242472825768875494676813241423794611719921 : Int) * (18253894799906851375768798087547268004003043290846435797784037163360604656864726743918528754167140385085978411182880616954423272186267974428874907488176967482989 : Int) = (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * 2127142477629 * 8581416144843005088775982299519081597281055549226687675853529869240035099497824877639541822816915417431222033566979518241642050201170010697096793841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) = N3.frac (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083) (18253894799906851375768798087547268004003043290846435797784037163360604656864726743918528754167140385085978411182880616954423272186267974428874907488176967482989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2127142477629 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-71880777923 : Int) * (-71880777923 : Int) * (4524735120133640765461641 : Int) = (5166846234815644193929 : Int) * 2127142477629 * 2127142477629 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) = N3.frac (5166846234815644193929) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082F01LogY ^ 2) = (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogY) := pow_two q11EdgeS005G023082F01LogY
  have hBridge39 : (q11EdgeS005G023082F01LogY ^ 2) = N3.frac (5166846234815644193929) (4524735120133640765461641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4524735120133640765461641 - (5166846234815644193929 : Int) * 1) * (4524735120133640765461641 : Int) = (4519568273898825121267712 : Int) * 1 * 4524735120133640765461641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2)) = N3.frac (4519568273898825121267712) (4524735120133640765461641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18253894799906851375768798087547268004003043290846435797784037163360604656864726743918528754167140385085978411182880616954423272186267974428874907488176967482989 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4524735120133640765461641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (18233050470876860791523344781262030661964584974866107077927364143333602371109446174049725617237332834299388348466933507449347372260946390039013446427035406696448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4519568273898825121267712 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * 4524735120133640765461641 * (18233050470876860791523344781262030661964584974866107077927364143333602371109446174049725617237332834299388348466933507449347372260946390039013446427035406696448 : Int) = (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * 18253894799906851375768798087547268004003043290846435797784037163360604656864726743918528754167140385085978411182880616954423272186267974428874907488176967482989 * (4519568273898825121267712 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))) = N3.frac (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083) (18233050470876860791523344781262030661964584974866107077927364143333602371109446174049725617237332834299388348466933507449347372260946390039013446427035406696448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18233050470876860791523344781262030661964584974866107077927364143333602371109446174049725617237332834299388348466933507449347372260946390039013446427035406696448 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * (9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 : Int) = (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * 1 * 18233050470876860791523344781262030661964584974866107077927364143333602371109446174049725617237332834299388348466933507449347372260946390039013446427035406696448 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2)))) = N3.frac (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083) (9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G023082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G023082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((513815424927 : Int) * 1099511627776 - (1027630849853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082F01LogUp - q11EdgeS005G023082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1027630849853 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1027630849853 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1027630849853 : Int) = (1 : Int) * 1099511627776 * (1027630849853 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F01LogUp - q11EdgeS005G023082F01LogDown) / q11EdgeS005G023082F01LogDown) = N3.frac (1) (1027630849853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3509862215643795702368243870392940902428182607661725612501017597591718456438568388504572181318186570602632257079884700183999369160232180082510088437204315789066240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-105010974013290742915563505386627319253216618640567871752139870367366341793996356701081773990075209559507772535688230640809989701612137352 : Int) * 9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 - (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * 1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165) * (3509862215643795702368243870392940902428182607661725612501017597591718456438568388504572181318186570602632257079884700183999369160232180082510088437204315789066240 : Int) = (-237302133280841412255392835792616842928532882778051656195428432713447943099269356905509697630894570914403467046636414977670637946770320220227573161145977353461267 : Int) * 1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 * 9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) = N3.frac (-237302133280841412255392835792616842928532882778051656195428432713447943099269356905509697630894570914403467046636414977670637946770320220227573161145977353461267) (3509862215643795702368243870392940902428182607661725612501017597591718456438568388504572181318186570602632257079884700183999369160232180082510088437204315789066240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3509862215643795702368243870392940902428182607661725612501017597591718456438568388504572181318186570602632257079884700183999369160232180082510088437204315789066240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (334726544918422289120506655730527963869875202909634171724416503676578374523026312685448854572123200474036431987751455324554383197806566246272095531197005824000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-237302133280841412255392835792616842928532882778051656195428432713447943099269356905509697630894570914403467046636414977670637946770320220227573161145977353461267 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3509862215643795702368243870392940902428182607661725612501017597591718456438568388504572181318186570602632257079884700183999369160232180082510088437204315789066240) * (334726544918422289120506655730527963869875202909634171724416503676578374523026312685448854572123200474036431987751455324554383197806566246272095531197005824000000000000000000000 : Int) = (441398626763717470896658612220337907913698658870599668695309017468335458716500974350657956681329756671391739321530140402624216501812467051751950086419556800133611711151060917341 : Int) * 3509862215643795702368243870392940902428182607661725612501017597591718456438568388504572181318186570602632257079884700183999369160232180082510088437204315789066240 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogK : Rat) * L2.lo)) = N3.frac (441398626763717470896658612220337907913698658870599668695309017468335458716500974350657956681329756671391739321530140402624216501812467051751950086419556800133611711151060917341) (334726544918422289120506655730527963869875202909634171724416503676578374523026312685448854572123200474036431987751455324554383197806566246272095531197005824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-105010974013290742915563505386627319253216618640567871752139870367366341793996356701081773990075209559507772535688230640809989701612137352 : Int) * 9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 + (1367621726284234939487604017646895504851969074299195852186932003372876304257045803684604276537947529454811158300781264129564813003654476104083 : Int) * 1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165) * (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 : Int) = (-79100711093613803734108035517918646507692596396647372486470748501022378971777238102798314450989767359086058037472272432488682018389582280154222382777343584439119 : Int) * 1553184730459220557288463876968784087865234800247488107421183795056850301530555979879717239288701530733630881318643936878895373133308580165 * 9116525235438430395761672390631015330982292487433053538963682071666801185554723087024862808618666417149694174233466753724673686130473195019506723213517703348224 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) = N3.frac (-79100711093613803734108035517918646507692596396647372486470748501022378971777238102798314450989767359086058037472272432488682018389582280154222382777343584439119) (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1027630849853 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-79100711093613803734108035517918646507692596396647372486470748501022378971777238102798314450989767359086058037472272432488682018389582280154222382777343584439119 : Int) * 1027630849853 + (1 : Int) * 1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080) * (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 : Int) = (-79100711092475307286625338582630352655590914003855244670377043263258467411692017664468035764563208288114771957164034177965079575473137447691156373162859226663759 : Int) * 1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 * 1027630849853 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogUp - q11EdgeS005G023082F01LogDown) / q11EdgeS005G023082F01LogDown)) = N3.frac (-79100711092475307286625338582630352655590914003855244670377043263258467411692017664468035764563208288114771957164034177965079575473137447691156373162859226663759) (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (111575514972807429706835551910175987956625067636544723908138834558859458174342104228482951524041066824678810662583818441518127732602188748757365177065668608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-79100711092475307286625338582630352655590914003855244670377043263258467411692017664468035764563208288114771957164034177965079575473137447691156373162859226663759 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080) * (111575514972807429706835551910175987956625067636544723908138834558859458174342104228482951524041066824678810662583818441518127732602188748757365177065668608000000000000000000000 : Int) = (147132875588014399148047242296585839514784542012095482699320384697843208684296054710211569566755370843940764746535891552391102096575284696900069901725533674437333123308619090913 : Int) * 1169954071881265234122747956797646967476060869220575204167005865863906152146189462834857393772728856867544085693294900061333123053410726694170029479068105263022080 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogUp - q11EdgeS005G023082F01LogDown) / q11EdgeS005G023082F01LogDown)) + ((q11EdgeS005G023082F01LogK : Rat) * L2.hi)) = N3.frac (147132875588014399148047242296585839514784542012095482699320384697843208684296054710211569566755370843940764746535891552391102096575284696900069901725533674437333123308619090913) (111575514972807429706835551910175987956625067636544723908138834558859458174342104228482951524041066824678810662583818441518127732602188748757365177065668608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (334726544918422289120506655730527963869875202909634171724416503676578374523026312685448854572123200474036431987751455324554383197806566246272095531197005824000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1449908679125 : Int) * 334726544918422289120506655730527963869875202909634171724416503676578374523026312685448854572123200474036431987751455324554383197806566246272095531197005824000000000000000000000 ≤ (441398626763717470896658612220337907913698658870599668695309017468335458716500974350657956681329756671391739321530140402624216501812467051751950086419556800133611711151060917341 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (441398626763717470896658612220337907913698658870599668695309017468335458716500974350657956681329756671391739321530140402624216501812467051751950086419556800133611711151060917341 : Int) * 1099511627776 < ((1449908679125 : Int)+1) * 334726544918422289120506655730527963869875202909634171724416503676578374523026312685448854572123200474036431987751455324554383197806566246272095531197005824000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogK : Rat) * L2.lo))) = N3.frac (1449908679125) 1099511627776 := root129_rdn_cert (1449908679125 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (111575514972807429706835551910175987956625067636544723908138834558859458174342104228482951524041066824678810662583818441518127732602188748757365177065668608000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1449908679128 : Int)-1) * 111575514972807429706835551910175987956625067636544723908138834558859458174342104228482951524041066824678810662583818441518127732602188748757365177065668608000000000000000000000 < (147132875588014399148047242296585839514784542012095482699320384697843208684296054710211569566755370843940764746535891552391102096575284696900069901725533674437333123308619090913 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (147132875588014399148047242296585839514784542012095482699320384697843208684296054710211569566755370843940764746535891552391102096575284696900069901725533674437333123308619090913 : Int) * 1099511627776 ≤ (1449908679128 : Int) * 111575514972807429706835551910175987956625067636544723908138834558859458174342104228482951524041066824678810662583818441518127732602188748757365177065668608000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogUp - q11EdgeS005G023082F01LogDown) / q11EdgeS005G023082F01LogDown)) + ((q11EdgeS005G023082F01LogK : Rat) * L2.hi))) = N3.frac (1449908679128) 1099511627776 := root129_rup_cert (1449908679128 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082F01LogPositive.lo = N3.frac (1449908679125) (1099511627776) := by simp only [q11EdgeS005G023082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082F01LogPositive.hi = N3.frac (181238584891) (137438953472) := by simp only [q11EdgeS005G023082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1449908679125 : Int) * 1099511627776 = (1449908679125 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogK : Rat) * L2.lo))) = q11EdgeS005G023082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1449908679128 : Int) * 137438953472 = (181238584891 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082F01LogY * q11EdgeS005G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F01LogY) * q11EdgeS005G023082F01LogP6) / ((1 : Rat) - (q11EdgeS005G023082F01LogY ^ 2))))) + ((q11EdgeS005G023082F01LogUp - q11EdgeS005G023082F01LogDown) / q11EdgeS005G023082F01LogDown)) + ((q11EdgeS005G023082F01LogK : Rat) * L2.hi))) = q11EdgeS005G023082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082F01LogValue : QI := ⟨((1449908679125 : Rat) / 1099511627776), ((181238584891 : Rat) / 137438953472)⟩
theorem q11EdgeS005G023082F01LogValue_exact : logI q11EdgeS005G023082F01LogArgument = q11EdgeS005G023082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082F01LogArgument q11EdgeS005G023082F01LogK q11EdgeS005G023082F01LogPositive q11EdgeS005G023082F01LogValue q11EdgeS005G023082F01LogK_exact q11EdgeS005G023082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F01LogArgument = N3.frac (3878711840250591393624971843220403498603436281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (3878711840250591393624971843220403498603436281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F01LogPositive.lo = N3.frac (1449908679125) (1099511627776) := by simp only [q11EdgeS005G023082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082F01LogPositive.hi = N3.frac (181238584891) (137438953472) := by simp only [q11EdgeS005G023082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082F01LogValue.lo = N3.frac (1449908679125) (1099511627776) := by simp only [q11EdgeS005G023082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082F01LogValue.hi = N3.frac (181238584891) (137438953472) := by simp only [q11EdgeS005G023082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1449908679125 : Int) * 1099511627776 = (1449908679125 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F01LogPositive.lo = q11EdgeS005G023082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (181238584891 : Int) * 137438953472 = (181238584891 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082F01LogPositive.hi = q11EdgeS005G023082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082F01AtanMagnitude : Rat := ((56260496884665793260341 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082F01AtanReduced : Rat := ((26710827964350000000000 : Rat) / 56260496884665793260341)
def q11EdgeS005G023082F01AtanRatio : Rat := ((-2838840955965793260341 : Rat) / 139231821733681586520682)
def q11EdgeS005G023082F01AtanDown : Rat := ((-22418284855 : Rat) / 1099511627776)
def q11EdgeS005G023082F01AtanUp : Rat := ((-11209142427 : Rat) / 549755813888)
def q11EdgeS005G023082F01AtanIndex : Nat := 2
theorem q11EdgeS005G023082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082F01AtanArgument = q11EdgeS005G023082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082F01AtanArgument = N3.frac (56260496884665793260341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 26710827964350000000000 ≤ (56260496884665793260341 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G023082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082F01AtanMagnitude = N3.frac (56260496884665793260341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (56260496884665793260341 : Int) * 26710827964350000000000 = (56260496884665793260341 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F01AtanArgument = q11EdgeS005G023082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082F01AtanMagnitude = q11EdgeS005G023082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G023082F01AtanMagnitude = N3.frac (56260496884665793260341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 26710827964350000000000 < (56260496884665793260341 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 26710827964350000000000 * (56260496884665793260341 : Int) = (26710827964350000000000 : Int) * 1 * (56260496884665793260341 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082F01AtanMagnitude) = N3.frac (26710827964350000000000) (56260496884665793260341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082F01AtanReduced = N3.frac (26710827964350000000000) (56260496884665793260341) := by simp only [q11EdgeS005G023082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (26710827964350000000000 : Int) * 56260496884665793260341 = (26710827964350000000000 : Int) * 56260496884665793260341 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082F01AtanMagnitude) = q11EdgeS005G023082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082F01AtanIndex_exact : atIdx q11EdgeS005G023082F01AtanReduced = q11EdgeS005G023082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G023082F01AtanReduced = N3.frac (26710827964350000000000) (56260496884665793260341) := by simp only [q11EdgeS005G023082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (56260496884665793260341 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 56260496884665793260341 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (56260496884665793260341 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 56260496884665793260341 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (56260496884665793260341 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (26710827964350000000000 : Int) * 8 < (5 : Int) * 56260496884665793260341 := by decide +kernel
  have hBridge37 : q11EdgeS005G023082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G023082F01AtanIndex]
theorem q11EdgeS005G023082F01AtanRatio_exact : (q11EdgeS005G023082F01AtanReduced - (q11EdgeS005G023082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082F01AtanReduced * ((q11EdgeS005G023082F01AtanIndex : Rat) / 4)) = q11EdgeS005G023082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G023082F01AtanReduced = N3.frac (26710827964350000000000) (56260496884665793260341) := by simp only [q11EdgeS005G023082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G023082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (112520993769331586520682 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26710827964350000000000 : Int) * 2 - (1 : Int) * 56260496884665793260341) * (112520993769331586520682 : Int) = (-2838840955965793260341 : Int) * 56260496884665793260341 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082F01AtanReduced - ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2838840955965793260341) (112520993769331586520682) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26710827964350000000000 : Int) * (1 : Int) * (56260496884665793260341 : Int) = (13355413982175000000000 : Int) * 56260496884665793260341 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F01AtanReduced * ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13355413982175000000000) (56260496884665793260341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 56260496884665793260341 + (13355413982175000000000 : Int) * 1) * (56260496884665793260341 : Int) = (69615910866840793260341 : Int) * 1 * 56260496884665793260341 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082F01AtanReduced * ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69615910866840793260341) (56260496884665793260341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (112520993769331586520682 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (56260496884665793260341 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (139231821733681586520682 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69615910866840793260341 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2838840955965793260341 : Int) * 56260496884665793260341 * (139231821733681586520682 : Int) = (-2838840955965793260341 : Int) * 112520993769331586520682 * (69615910866840793260341 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082F01AtanReduced - ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F01AtanReduced * ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2838840955965793260341) (139231821733681586520682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082F01AtanRatio = N3.frac (-2838840955965793260341) (139231821733681586520682) := by simp only [q11EdgeS005G023082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (139231821733681586520682 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (139231821733681586520682 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2838840955965793260341 : Int) * 139231821733681586520682 = (-2838840955965793260341 : Int) * 139231821733681586520682 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082F01AtanReduced - ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F01AtanReduced * ((q11EdgeS005G023082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082F01AtanDown_exact : rdn q11EdgeS005G023082F01AtanRatio = q11EdgeS005G023082F01AtanDown := by
  have hBridge1 : q11EdgeS005G023082F01AtanRatio = N3.frac (-2838840955965793260341) (139231821733681586520682) := by simp only [q11EdgeS005G023082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (139231821733681586520682 : Nat) := by decide +kernel
  have hInt3 : (-22418284855 : Int) * 139231821733681586520682 ≤ (-2838840955965793260341 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2838840955965793260341 : Int) * 1099511627776 < ((-22418284855 : Int)+1) * 139231821733681586520682 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082F01AtanRatio) = N3.frac (-22418284855) 1099511627776 := root129_rdn_cert (-22418284855 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22418284855 : Int) * 1099511627776 = (-22418284855 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082F01AtanRatio) = q11EdgeS005G023082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082F01AtanUp_exact : rup q11EdgeS005G023082F01AtanRatio = q11EdgeS005G023082F01AtanUp := by
  have hBridge1 : q11EdgeS005G023082F01AtanRatio = N3.frac (-2838840955965793260341) (139231821733681586520682) := by simp only [q11EdgeS005G023082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (139231821733681586520682 : Nat) := by decide +kernel
  have hInt3 : ((-22418284854 : Int)-1) * 139231821733681586520682 < (-2838840955965793260341 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2838840955965793260341 : Int) * 1099511627776 ≤ (-22418284854 : Int) * 139231821733681586520682 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082F01AtanRatio) = N3.frac (-22418284854) 1099511627776 := root129_rup_cert (-22418284854 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F01AtanUp = N3.frac (-11209142427) (549755813888) := by simp only [q11EdgeS005G023082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22418284854 : Int) * 549755813888 = (-11209142427 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082F01AtanRatio) = q11EdgeS005G023082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082F01AtanH0 : Rat := ((1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G023082F01AtanH1 : Rat := ((493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G023082F01AtanH2 : Rat := ((1224061545639982007468796334769869116289305276872173998775662314831378459893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G023082F01AtanH3 : Rat := ((144641894246359222675444220443669278922796590263199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G023082F01AtanH4 : Rat := ((13293660800298361620428711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F01AtanP1 : Rat := ((502579495839922371025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082F01AtanP2 : Rat := ((252586149638710547843363854098257759550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082F01AtanP3 : Rat := ((126944619741570337278912355362230933820775360157740288520640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082F01AtanP4 : Rat := ((63799762989309076618822226151323577042036079684865737453445403529408438401937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082F01AtanP5 : Rat := ((32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082F01AtanP6 : Rat := ((16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082F01AtanH6_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 6 0 = q11EdgeS005G023082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082F01AtanH5_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 5 1 = q11EdgeS005G023082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-502579495839922371025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH6)) = q11EdgeS005G023082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F01AtanDown ^ 2) 5 0 q11EdgeS005G023082F01AtanH6 q11EdgeS005G023082F01AtanH5 q11EdgeS005G023082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc90835555b97fdf : q11EdgeS005G023082F01AtanH4 = N3.frac (13293660800298361620428711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanH4_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 4 2 = q11EdgeS005G023082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH4 = N3.frac (13293660800298361620428711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc90835555b97fdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-502579495839922371025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-502579495839922371025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH5) = N3.frac (-502579495839922371025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-502579495839922371025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293660800298361620428711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH5)) = N3.frac (13293660800298361620428711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293660800298361620428711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293660800298361620428711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH5)) = q11EdgeS005G023082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F01AtanDown ^ 2) 4 1 q11EdgeS005G023082F01AtanH5 q11EdgeS005G023082F01AtanH4 q11EdgeS005G023082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_34e96ba12c670926 : q11EdgeS005G023082F01AtanH3 = N3.frac (144641894246359222675444220443669278922796590263199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanH3_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 3 3 = q11EdgeS005G023082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH3 = N3.frac (144641894246359222675444220443669278922796590263199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34e96ba12c670926
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F01AtanH4 = N3.frac (13293660800298361620428711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc90835555b97fdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-502579495839922371025 : Int) * (13293660800298361620428711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6681121342880889531511142177534289020104498775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH4) = N3.frac (-6681121342880889531511142177534289020104498775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6681121342880889531511142177534289020104498775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144641894246359222675444220443669278922796590263199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH4)) = N3.frac (144641894246359222675444220443669278922796590263199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144641894246359222675444220443669278922796590263199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144641894246359222675444220443669278922796590263199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH4)) = q11EdgeS005G023082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F01AtanDown ^ 2) 3 2 q11EdgeS005G023082F01AtanH4 q11EdgeS005G023082F01AtanH3 q11EdgeS005G023082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61d2fcd2c2cda41f : q11EdgeS005G023082F01AtanH2 = N3.frac (1224061545639982007468796334769869116289305276872173998775662314831378459893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanH2_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 2 4 = q11EdgeS005G023082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH2 = N3.frac (1224061545639982007468796334769869116289305276872173998775662314831378459893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61d2fcd2c2cda41f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F01AtanH3 = N3.frac (144641894246359222675444220443669278922796590263199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34e96ba12c670926
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-502579495839922371025 : Int) * (144641894246359222675444220443669278922796590263199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-72694050287666586485766648994683035828212732525987840522156532881408975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH3) = N3.frac (-72694050287666586485766648994683035828212732525987840522156532881408975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-72694050287666586485766648994683035828212732525987840522156532881408975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224061545639982007468796334769869116289305276872173998775662314831378459893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH3)) = N3.frac (1224061545639982007468796334769869116289305276872173998775662314831378459893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224061545639982007468796334769869116289305276872173998775662314831378459893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224061545639982007468796334769869116289305276872173998775662314831378459893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH3)) = q11EdgeS005G023082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F01AtanDown ^ 2) 2 3 q11EdgeS005G023082F01AtanH3 q11EdgeS005G023082F01AtanH2 q11EdgeS005G023082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b200f94ecf2001cf : q11EdgeS005G023082F01AtanH1 = N3.frac (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanH1_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 1 5 = q11EdgeS005G023082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH1 = N3.frac (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b200f94ecf2001cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F01AtanH2 = N3.frac (1224061545639982007468796334769869116289305276872173998775662314831378459893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61d2fcd2c2cda41f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-502579495839922371025 : Int) * (1224061545639982007468796334769869116289305276872173998775662314831378459893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-123037646896955656963442765787604487576702687166777425171464693075298987012962622627488285560065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH2) = N3.frac (-123037646896955656963442765787604487576702687166777425171464693075298987012962622627488285560065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-123037646896955656963442765787604487576702687166777425171464693075298987012962622627488285560065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH2)) = N3.frac (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH2)) = q11EdgeS005G023082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F01AtanDown ^ 2) 1 4 q11EdgeS005G023082F01AtanH2 q11EdgeS005G023082F01AtanH1 q11EdgeS005G023082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9eadc9712fcb5c93 : q11EdgeS005G023082F01AtanH0 = N3.frac (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanH0_exact : hsum (-q11EdgeS005G023082F01AtanDown ^ 2) 0 6 = q11EdgeS005G023082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge8 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (-502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F01AtanH0 = N3.frac (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9eadc9712fcb5c93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F01AtanH1 = N3.frac (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b200f94ecf2001cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-502579495839922371025 : Int) * (493289967650833273376286571359378933985648041977220012432595146713857457668315004432676753796788991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-247917423244847402094784482300250752182182741789312492090922752255366684198736525497347150961106787754738725352337385775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH1) = N3.frac (-247917423244847402094784482300250752182182741789312492090922752255366684198736525497347150961106787754738725352337385775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-247917423244847402094784482300250752182182741789312492090922752255366684198736525497347150961106787754738725352337385775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH1)) = N3.frac (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F01AtanDown ^ 2)) * q11EdgeS005G023082F01AtanH1)) = q11EdgeS005G023082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F01AtanDown ^ 2) 0 5 q11EdgeS005G023082F01AtanH1 q11EdgeS005G023082F01AtanH0 q11EdgeS005G023082F01AtanH1_exact hBridge33
theorem q11EdgeS005G023082F01AtanP0_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6293fb83524e59eb : q11EdgeS005G023082F01AtanP1 = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanP1_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP1 = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6293fb83524e59eb
  have hBridge2 : q11EdgeS005G023082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge10 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (502579495839922371025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F01AtanP0 * (q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (502579495839922371025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (502579495839922371025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F01AtanP0 * (q11EdgeS005G023082F01AtanDown ^ 2)) = q11EdgeS005G023082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01AtanDown ^ 2) 0 q11EdgeS005G023082F01AtanP0 q11EdgeS005G023082F01AtanP1 q11EdgeS005G023082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3a9530e49f38b0b : q11EdgeS005G023082F01AtanP2 = N3.frac (252586149638710547843363854098257759550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanP2_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP2 = N3.frac (252586149638710547843363854098257759550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3a9530e49f38b0b
  have hBridge2 : q11EdgeS005G023082F01AtanP1 = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6293fb83524e59eb
  have hBridge3 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge10 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (502579495839922371025 : Int) * (502579495839922371025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (252586149638710547843363854098257759550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F01AtanP1 * (q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (252586149638710547843363854098257759550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252586149638710547843363854098257759550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (252586149638710547843363854098257759550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F01AtanP1 * (q11EdgeS005G023082F01AtanDown ^ 2)) = q11EdgeS005G023082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01AtanDown ^ 2) 1 q11EdgeS005G023082F01AtanP1 q11EdgeS005G023082F01AtanP2 q11EdgeS005G023082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb557ddf792dead2 : q11EdgeS005G023082F01AtanP3 = N3.frac (126944619741570337278912355362230933820775360157740288520640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanP3_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP3 = N3.frac (126944619741570337278912355362230933820775360157740288520640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb557ddf792dead2
  have hBridge2 : q11EdgeS005G023082F01AtanP2 = N3.frac (252586149638710547843363854098257759550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3a9530e49f38b0b
  have hBridge3 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge10 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252586149638710547843363854098257759550625 : Int) * (502579495839922371025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (126944619741570337278912355362230933820775360157740288520640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F01AtanP2 * (q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (126944619741570337278912355362230933820775360157740288520640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126944619741570337278912355362230933820775360157740288520640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (126944619741570337278912355362230933820775360157740288520640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F01AtanP2 * (q11EdgeS005G023082F01AtanDown ^ 2)) = q11EdgeS005G023082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01AtanDown ^ 2) 2 q11EdgeS005G023082F01AtanP2 q11EdgeS005G023082F01AtanP3 q11EdgeS005G023082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc110c65420829ce : q11EdgeS005G023082F01AtanP4 = N3.frac (63799762989309076618822226151323577042036079684865737453445403529408438401937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanP4_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP4 = N3.frac (63799762989309076618822226151323577042036079684865737453445403529408438401937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc110c65420829ce
  have hBridge2 : q11EdgeS005G023082F01AtanP3 = N3.frac (126944619741570337278912355362230933820775360157740288520640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb557ddf792dead2
  have hBridge3 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge10 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126944619741570337278912355362230933820775360157740288520640625 : Int) * (502579495839922371025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (63799762989309076618822226151323577042036079684865737453445403529408438401937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F01AtanP3 * (q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (63799762989309076618822226151323577042036079684865737453445403529408438401937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63799762989309076618822226151323577042036079684865737453445403529408438401937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (63799762989309076618822226151323577042036079684865737453445403529408438401937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F01AtanP3 * (q11EdgeS005G023082F01AtanDown ^ 2)) = q11EdgeS005G023082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01AtanDown ^ 2) 3 q11EdgeS005G023082F01AtanP3 q11EdgeS005G023082F01AtanP4 q11EdgeS005G023082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_117a67d54fa60d85 : q11EdgeS005G023082F01AtanP5 = N3.frac (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanP5_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP5 = N3.frac (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_117a67d54fa60d85
  have hBridge2 : q11EdgeS005G023082F01AtanP4 = N3.frac (63799762989309076618822226151323577042036079684865737453445403529408438401937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc110c65420829ce
  have hBridge3 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge10 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63799762989309076618822226151323577042036079684865737453445403529408438401937890625 : Int) * (502579495839922371025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F01AtanP4 * (q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F01AtanP4 * (q11EdgeS005G023082F01AtanDown ^ 2)) = q11EdgeS005G023082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01AtanDown ^ 2) 4 q11EdgeS005G023082F01AtanP4 q11EdgeS005G023082F01AtanP5 q11EdgeS005G023082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da563a07005c845b : q11EdgeS005G023082F01AtanP6 = N3.frac (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanP6_exact : (q11EdgeS005G023082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G023082F01AtanP6 = N3.frac (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da563a07005c845b
  have hBridge2 : q11EdgeS005G023082F01AtanP5 = N3.frac (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_117a67d54fa60d85
  have hBridge3 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22418284855 : Int) * (-22418284855 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (502579495839922371025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F01AtanDown ^ 2) = (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanDown) := pow_two q11EdgeS005G023082F01AtanDown
  have hBridge10 : (q11EdgeS005G023082F01AtanDown ^ 2) = N3.frac (502579495839922371025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32064452717873494326817503274142551263368545970930781614663441926564319508593190989876069423537119140625 : Int) * (502579495839922371025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F01AtanP5 * (q11EdgeS005G023082F01AtanDown ^ 2)) = N3.frac (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F01AtanP5 * (q11EdgeS005G023082F01AtanDown ^ 2)) = q11EdgeS005G023082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F01AtanDown ^ 2) 5 q11EdgeS005G023082F01AtanP5 q11EdgeS005G023082F01AtanP6 q11EdgeS005G023082F01AtanP5_exact hBridge19
def q11EdgeS005G023082F01AtanSeries : QI := ⟨((-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195 : Rat) / (9009 * 2 ^ 520)), ((-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G023082F01AtanShifted : QI := ⟨((6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G023082F01AtanPositive : QI := ⟨((3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901 : Rat) / (859165191650390625 * 2 ^ 520)), ((16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082F01AtanValue : QI := ⟨((619869033957 : Rat) / 549755813888), ((309934516979 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ee5e6dac6ed85cf0 : q11EdgeS005G023082F01AtanSeries.lo = N3.frac (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7122eb2bdf6d8d37 : q11EdgeS005G023082F01AtanSeries.hi = N3.frac (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanSeries_exact : atser q11EdgeS005G023082F01AtanRatio = q11EdgeS005G023082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082F01AtanRatio q11EdgeS005G023082F01AtanDown q11EdgeS005G023082F01AtanUp q11EdgeS005G023082F01AtanH0 q11EdgeS005G023082F01AtanP6 q11EdgeS005G023082F01AtanSeries
    q11EdgeS005G023082F01AtanDown_exact q11EdgeS005G023082F01AtanUp_exact q11EdgeS005G023082F01AtanH0_exact q11EdgeS005G023082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F01AtanDown = N3.frac (-22418284855) (1099511627776) := by simp only [q11EdgeS005G023082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F01AtanUp = N3.frac (-11209142427) (549755813888) := by simp only [q11EdgeS005G023082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F01AtanH0 = N3.frac (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9eadc9712fcb5c93
  have hBridge7 : q11EdgeS005G023082F01AtanP6 = N3.frac (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da563a07005c845b
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-22418284855 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-22418284855 : Int) * (1789251248090982805229457201715786978158303931688862581899556011330413435373472211352846882672174410397326159451761675523793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-40111944156867927484540955185095707226852520824267382591975013660032815919121633344534886330943569514528931572932743873464472804055015 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanH0) = N3.frac (-40111944156867927484540955185095707226852520824267382591975013660032815919121633344534886330943569514528931572932743873464472804055015) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G023082F01AtanDown) = N3.frac (22418284855) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22418284855) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22418284855 : Int) * (16114936481331889405072616503661853564443888063925795264163730058359118833994711261953720921853601452574948535066660400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) = N3.frac (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) / (13 : Rat)) = N3.frac (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-40111944156867927484540955185095707226852520824267382591975013660032815919121633344534886330943569514528931572932743873464472804055015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanH0) - (((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) / (13 : Rat))) = N3.frac (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-40111944156867927484540955185095707226852520824267382591975013660032815919121633344534886330943569514528931572932743873464472804055015 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (361269236458729686478274398739265583805000182280822927814432473807620499907288894633955039453287231971466969496089349269505384521484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-630400744560311332946753722199391436191984896491162137753961567110257586854807295066689908799358077362043902763263411641592312157058848051438726238018146872445 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanH0) + (((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) / (13 : Rat))) = N3.frac (-630400744560311332946753722199391436191984896491162137753961567110257586854807295066689908799358077362043902763263411641592312157058848051438726238018146872445) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11209142427 : Int) * 1099511627776 - (-22418284855 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G023082F01AtanUp - q11EdgeS005G023082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-630400744560311332946753722199391436191984896491162137753961567110257586854807295066689908799358077362043902763263411641592312157058848051438726238018146872445 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanH0) + (((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F01AtanUp - q11EdgeS005G023082F01AtanDown)) = N3.frac (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G023082F01AtanSeries.lo = N3.frac (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee5e6dac6ed85cf0
  have hBridge53 : q11EdgeS005G023082F01AtanSeries.hi = N3.frac (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7122eb2bdf6d8d37
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanH0) - (((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) / (13 : Rat))) = q11EdgeS005G023082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G023082F01AtanDown * q11EdgeS005G023082F01AtanH0) + (((-q11EdgeS005G023082F01AtanDown) * q11EdgeS005G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F01AtanUp - q11EdgeS005G023082F01AtanDown)) = q11EdgeS005G023082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c757b97102e136e8 : q11EdgeS005G023082F01AtanShifted.lo = N3.frac (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5edaf575ce6d2bf : q11EdgeS005G023082F01AtanShifted.hi = N3.frac (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanShifted_exact : atanS q11EdgeS005G023082F01AtanReduced = q11EdgeS005G023082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082F01AtanReduced q11EdgeS005G023082F01AtanRatio q11EdgeS005G023082F01AtanIndex q11EdgeS005G023082F01AtanSeries q11EdgeS005G023082F01AtanShifted
    q11EdgeS005G023082F01AtanIndex_exact q11EdgeS005G023082F01AtanRatio_exact q11EdgeS005G023082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F01AtanSeries.lo = N3.frac (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee5e6dac6ed85cf0
  have hBridge9 : q11EdgeS005G023082F01AtanSeries.hi = N3.frac (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7122eb2bdf6d8d37
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-630400744560311332947254441361123235537443784807814759853115297362898807432758098475387270812229579770006564447945667745104765376780427889526260700964924216195 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G023082F01AtanSeries.lo) = N3.frac (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-630400744532187500256956948186874626748778261242673017086692842012167441805542321071662640327694239679544903595084530819119559891393757238544018075693778676861 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G023082F01AtanSeries.hi) = N3.frac (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082F01AtanShifted.lo = N3.frac (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c757b97102e136e8
  have hBridge21 : q11EdgeS005G023082F01AtanShifted.hi = N3.frac (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5edaf575ce6d2bf
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G023082F01AtanSeries.lo) = q11EdgeS005G023082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G023082F01AtanSeries.hi) = q11EdgeS005G023082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c4fb5269d452fd6a : q11EdgeS005G023082F01AtanPositive.lo = N3.frac (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b41662a0b75f91f8 : q11EdgeS005G023082F01AtanPositive.hi = N3.frac (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F01AtanPositive_exact : atanP q11EdgeS005G023082F01AtanMagnitude = q11EdgeS005G023082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082F01AtanMagnitude q11EdgeS005G023082F01AtanReduced q11EdgeS005G023082F01AtanShifted q11EdgeS005G023082F01AtanPositive
    q11EdgeS005G023082F01AtanReduced_exact q11EdgeS005G023082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F01AtanMagnitude = N3.frac (56260496884665793260341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 26710827964350000000000 < (56260496884665793260341 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G023082F01AtanShifted.lo = N3.frac (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c757b97102e136e8
  have hBridge24 : q11EdgeS005G023082F01AtanShifted.hi = N3.frac (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5edaf575ce6d2bf
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1307175985654503860055804860366678390306362434946028194588919793476381430384120903487949882890822287280581842148010881543132657816443068555692612449393905611599160374613376531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F01AtanShifted.hi) = N3.frac (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6535879928259108811806457709505173996777077422211199151601361745349251967726119264079179503568229019783967078384259186878604059841774213010086493156977067253348480310091319713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F01AtanShifted.lo) = N3.frac (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082F01AtanPositive.lo = N3.frac (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4fb5269d452fd6a
  have hBridge46 : q11EdgeS005G023082F01AtanPositive.hi = N3.frac (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b41662a0b75f91f8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F01AtanShifted.hi) = q11EdgeS005G023082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F01AtanShifted.lo) = q11EdgeS005G023082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082F01AtanValue_exact : atanI q11EdgeS005G023082F01AtanArgument = q11EdgeS005G023082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082F01AtanArgument q11EdgeS005G023082F01AtanMagnitude q11EdgeS005G023082F01AtanPositive q11EdgeS005G023082F01AtanValue
    q11EdgeS005G023082F01AtanMagnitude_exact q11EdgeS005G023082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F01AtanArgument = N3.frac (56260496884665793260341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 26710827964350000000000 ≤ (56260496884665793260341 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G023082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F01AtanPositive.lo = N3.frac (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4fb5269d452fd6a
  have hBridge10 : q11EdgeS005G023082F01AtanPositive.hi = N3.frac (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b41662a0b75f91f8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1239738067914 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 269625220686428468199598187431767578222770833639637099317544221629080027334603545575827898155617336099959540629016103776402867094700167379657240633899692474081172486331826176 rfl
  have hInt13 : (3325098610037595525938788865206401301079524127840357116988636671858142000452819427033771306649155183016753523051559737338913185275503350525728141946329083217097823571815825901 : Int) * 1099511627776 < ((1239738067914 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2679372377967205742495284410440216498009201985640559969527952971888726909846367760918510128020789719077274273101502764195800959327487983222086429871369145925918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G023082F01AtanPositive.lo) = N3.frac (1239738067914) 1099511627776 := root129_rdn_cert (1239738067914 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1239738067916 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1348126200968377888959207462967126926658249463056339636361202036769367642996247697130155882134184748502374948096147553897137371620697950753201753325364974205000089241839992831 rfl
  have hInt17 : (16625493050201388118240235858326565315419727456667527008192219901805370113179719818367371617561182614365068198268004083911056000961220854096322374482192580655180031184686413407 : Int) * 1099511627776 ≤ (1239738067916 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13396861792299793164515205526392793454501614633344645707866283930819667042908608835341534248747850527383794120556446785963881760490242802255516599200979217794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G023082F01AtanPositive.hi) = N3.frac (1239738067916) 1099511627776 := root129_rup_cert (1239738067916 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G023082F01AtanValue.lo = N3.frac (619869033957) (549755813888) := by simp only [q11EdgeS005G023082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G023082F01AtanValue.hi = N3.frac (309934516979) (274877906944) := by simp only [q11EdgeS005G023082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1239738067914 : Int) * 549755813888 = (619869033957 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G023082F01AtanPositive.lo) = q11EdgeS005G023082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1239738067916 : Int) * 274877906944 = (309934516979 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G023082F01AtanPositive.hi) = q11EdgeS005G023082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G023082F01 : EV := ⟨⟨((186922222159 : Rat) / 549755813888), ((373844444323 : Rat) / 1099511627776)⟩, ⟨((1449908679125 : Rat) / 2199023255552), ((181238584891 : Rat) / 274877906944)⟩, ⟨((619869033957 : Rat) / 549755813888), ((309934516979 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G023082F01AtU_exact : edge q11EdgeS005G023082F01U q11EdgeS005G023082Y = q11EdgeS005G023082F01 := by
  refine q11Edge082_exact q11EdgeS005G023082F01U q11EdgeS005G023082Y q11EdgeS005G023082F01LogArgument q11EdgeS005G023082F01AtanArgument q11EdgeS005G023082F01LogValue q11EdgeS005G023082F01AtanValue q11EdgeS005G023082F01
    q11EdgeS005G023082F01LogArgument_exact q11EdgeS005G023082F01AtanArgument_exact q11EdgeS005G023082F01LogValue_exact q11EdgeS005G023082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F01U = N3.frac (56260496884665793260341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 32210325147922502045000 ≤ (56260496884665793260341 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G023082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082F01LogValue.lo = N3.frac (1449908679125) (1099511627776) := by simp only [q11EdgeS005G023082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082F01LogValue.hi = N3.frac (181238584891) (137438953472) := by simp only [q11EdgeS005G023082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1449908679125 : Int) * (2199023255552 : Int) = (1449908679125 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) = N3.frac (1449908679125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (181238584891 : Int) * (274877906944 : Int) = (181238584891 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) = N3.frac (181238584891) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082F01AtanValue.lo = N3.frac (619869033957) (549755813888) := by simp only [q11EdgeS005G023082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082F01AtanValue.hi = N3.frac (309934516979) (274877906944) := by simp only [q11EdgeS005G023082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1449908679125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-749114576427 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) - (1 : Rat)) = N3.frac (-749114576427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (56260496884665793260341 : Int) * (-749114576427 : Int) * (70831254069172996416393277603840000 : Int) = (-42145558293328968789676299552581607 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) - (1 : Rat))) = N3.frac (-42145558293328968789676299552581607) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (619869033957 : Int) * (27668458620770701725153624064 : Int) = (25870648635083211461613984375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.lo) = N3.frac (25870648635083211461613984375) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-42145558293328968789676299552581607 : Int) * 27668458620770701725153624064 + (25870648635083211461613984375 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (24083302212484052552055500447418393 : Int) * 70831254069172996416393277603840000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.lo)) = N3.frac (24083302212484052552055500447418393) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((181238584891 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-93639322053 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) - (1 : Rat)) = N3.frac (-93639322053) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (56260496884665793260341 : Int) * (-93639322053 : Int) * (8853906758646624552049159700480000 : Int) = (-5268194786645023412377787771600073 : Int) * 32210325147922502045000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) - (1 : Rat))) = N3.frac (-5268194786645023412377787771600073) (8853906758646624552049159700480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (373898089469874347637211136 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (309934516979 : Int) * (373898089469874347637211136 : Int) = (349603359934120907166328125 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.hi) = N3.frac (349603359934120907166328125) (373898089469874347637211136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (373898089469874347637211136 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5268194786645023412377787771600073 : Int) * 373898089469874347637211136 + (349603359934120907166328125 : Int) * 8853906758646624552049159700480000) * (8853906758646624552049159700480000 : Int) = (3010412776594959669320862228399927 : Int) * 8853906758646624552049159700480000 * 373898089469874347637211136 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.hi)) = N3.frac (3010412776594959669320862228399927) (8853906758646624552049159700480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt79 : (373844444318 : Int) * 70831254069172996416393277603840000 ≤ (24083302212484052552055500447418393 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (24083302212484052552055500447418393 : Int) * 1099511627776 < ((373844444318 : Int)+1) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.lo))) = N3.frac (373844444318) 1099511627776 := root129_rdn_cert (373844444318 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8853906758646624552049159700480000 : Nat) := by decide +kernel
  have hInt83 : ((373844444323 : Int)-1) * 8853906758646624552049159700480000 < (3010412776594959669320862228399927 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3010412776594959669320862228399927 : Int) * 1099511627776 ≤ (373844444323 : Int) * 8853906758646624552049159700480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.hi))) = N3.frac (373844444323) 1099511627776 := root129_rup_cert (373844444323 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082F01.g.lo = N3.frac (186922222159) (549755813888) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (373844444318 : Int) * 549755813888 = (186922222159 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.lo))) = q11EdgeS005G023082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082F01.g.hi = N3.frac (373844444323) (1099511627776) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (373844444323 : Int) * 1099511627776 = (373844444323 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F01AtanValue.hi))) = q11EdgeS005G023082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082F01.l.lo = N3.frac (1449908679125) (2199023255552) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1449908679125 : Int) * 2199023255552 = (1449908679125 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.lo) = q11EdgeS005G023082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082F01.l.hi = N3.frac (181238584891) (274877906944) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (181238584891 : Int) * 274877906944 = (181238584891 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F01LogValue.hi) = q11EdgeS005G023082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082F01.a.lo = N3.frac (619869033957) (549755813888) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (619869033957 : Int) * 549755813888 = (619869033957 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082F01AtanValue.lo = q11EdgeS005G023082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082F01.a.hi = N3.frac (309934516979) (274877906944) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (309934516979 : Int) * 274877906944 = (309934516979 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082F01AtanValue.hi = q11EdgeS005G023082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082F01_exact : edge (q11EdgeS005G023082X + frequencyEdge 1) q11EdgeS005G023082Y = q11EdgeS005G023082F01 := by
  rw [q11EdgeS005G023082F01U_exact]
  exact q11EdgeS005G023082F01AtU_exact

end Li2Lean.P0.Q11Data
end
