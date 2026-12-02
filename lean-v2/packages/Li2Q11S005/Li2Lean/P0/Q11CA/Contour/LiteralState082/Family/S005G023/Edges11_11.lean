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

def q11EdgeS005G023082F02U : Rat := ((88470822032588295305341 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082F02LogArgument : Rat := ((8540554681663012512417438011512110260423126281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082F02AtanArgument : Rat := ((88470822032588295305341 : Rat) / 26710827964350000000000)
theorem q11EdgeS005G023082F02U_exact : q11EdgeS005G023082X + frequencyEdge 2 = q11EdgeS005G023082F02U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 2 + (5 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (88470822032588295305341 : Int) * 32210325147922502045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X + frequencyEdge 2) = N3.frac (88470822032588295305341) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082F02U = N3.frac (88470822032588295305341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (88470822032588295305341 : Int) * 32210325147922502045000 = (88470822032588295305341 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X + frequencyEdge 2) = q11EdgeS005G023082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082F02LogArgument_exact : q11EdgeS005G023082F02U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082F02LogArgument := by
  have hBridge1 : q11EdgeS005G023082F02U = N3.frac (88470822032588295305341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (88470822032588295305341 : Int) * (88470822032588295305341 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (7827086351121910547546515511512110260423126281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02U * q11EdgeS005G023082F02U) = N3.frac (7827086351121910547546515511512110260423126281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02U ^ 2) = (q11EdgeS005G023082F02U * q11EdgeS005G023082F02U) := pow_two q11EdgeS005G023082F02U
  have hBridge8 : (q11EdgeS005G023082F02U ^ 2) = N3.frac (7827086351121910547546515511512110260423126281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7827086351121910547546515511512110260423126281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (8540554681663012512417438011512110260423126281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082F02U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (8540554681663012512417438011512110260423126281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082F02LogArgument = N3.frac (8540554681663012512417438011512110260423126281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8540554681663012512417438011512110260423126281 : Int) * 1037505046134888753246295861253029182025000000 = (8540554681663012512417438011512110260423126281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082F02U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082F02AtanArgument_exact : q11EdgeS005G023082F02U / q11EdgeS005G023082Y = q11EdgeS005G023082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G023082F02U = N3.frac (88470822032588295305341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (88470822032588295305341 : Int) * 6442065029584500409 * (26710827964350000000000 : Int) = (88470822032588295305341 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02U / q11EdgeS005G023082Y) = N3.frac (88470822032588295305341) (26710827964350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082F02AtanArgument = N3.frac (88470822032588295305341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (88470822032588295305341 : Int) * 26710827964350000000000 = (88470822032588295305341 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F02U / q11EdgeS005G023082Y) = q11EdgeS005G023082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082F02LogK : Int := 3
def q11EdgeS005G023082F02LogDown : Rat := ((1131372711767 : Rat) / 1099511627776)
def q11EdgeS005G023082F02LogUp : Rat := ((141421588971 : Rat) / 137438953472)
def q11EdgeS005G023082F02LogY : Rat := ((31861083991 : Rat) / 2230884339543)
theorem q11EdgeS005G023082F02LogK_exact : logRed q11EdgeS005G023082F02LogArgument = q11EdgeS005G023082F02LogK := by
  have hBridge1 : q11EdgeS005G023082F02LogArgument = N3.frac (8540554681663012512417438011512110260423126281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-231114739254189725197067737461539732491879879 : Int) * 8540554681663012512417438011512110260423126281 + (1902494909005070327137881599099519482120277756 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082F02LogArgument.num = (8540554681663012512417438011512110260423126281 : Int) ∧ q11EdgeS005G023082F02LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-231114739254189725197067737461539732491879879) (1902494909005070327137881599099519482120277756) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 8540554681663012512417438011512110260423126281 := by decide +kernel
  have hInt6 : (8540554681663012512417438011512110260423126281 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8540554681663012512417438011512110260423126281 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8300040369079110025970366890024233456200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8540554681663012512417438011512110260423126281 : Int) * 1 * (8300040369079110025970366890024233456200000000 : Int) = (8540554681663012512417438011512110260423126281 : Int) * 1037505046134888753246295861253029182025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F02LogArgument / pow2z (3 : Int)) = N3.frac (8540554681663012512417438011512110260423126281) (8300040369079110025970366890024233456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8300040369079110025970366890024233456200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8540554681663012512417438011512110260423126281 : Int) * 3 ≤ (4 : Int) * 8300040369079110025970366890024233456200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8300040369079110025970366890024233456200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8300040369079110025970366890024233456200000000 ≤ (8540554681663012512417438011512110260423126281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 149 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8540554681663012512417438011512110260423126281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G023082F02LogDown_exact : rdn (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK) = q11EdgeS005G023082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogArgument = N3.frac (8540554681663012512417438011512110260423126281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8300040369079110025970366890024233456200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8540554681663012512417438011512110260423126281 : Int) * 1 * (8300040369079110025970366890024233456200000000 : Int) = (8540554681663012512417438011512110260423126281 : Int) * 1037505046134888753246295861253029182025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK) = N3.frac (8540554681663012512417438011512110260423126281) (8300040369079110025970366890024233456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8300040369079110025970366890024233456200000000 : Nat) := by decide +kernel
  have hInt17 : (1131372711767 : Int) * 8300040369079110025970366890024233456200000000 ≤ (8540554681663012512417438011512110260423126281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8540554681663012512417438011512110260423126281 : Int) * 1099511627776 < ((1131372711767 : Int)+1) * 8300040369079110025970366890024233456200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK)) = N3.frac (1131372711767) 1099511627776 := root129_rdn_cert (1131372711767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F02LogDown = N3.frac (1131372711767) (1099511627776) := by simp only [q11EdgeS005G023082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1131372711767 : Int) * 1099511627776 = (1131372711767 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK)) = q11EdgeS005G023082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F02LogUp_exact : rup (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK) = q11EdgeS005G023082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogArgument = N3.frac (8540554681663012512417438011512110260423126281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8300040369079110025970366890024233456200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8540554681663012512417438011512110260423126281 : Int) * 1 * (8300040369079110025970366890024233456200000000 : Int) = (8540554681663012512417438011512110260423126281 : Int) * 1037505046134888753246295861253029182025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK) = N3.frac (8540554681663012512417438011512110260423126281) (8300040369079110025970366890024233456200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8300040369079110025970366890024233456200000000 : Nat) := by decide +kernel
  have hInt17 : ((1131372711768 : Int)-1) * 8300040369079110025970366890024233456200000000 < (8540554681663012512417438011512110260423126281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8540554681663012512417438011512110260423126281 : Int) * 1099511627776 ≤ (1131372711768 : Int) * 8300040369079110025970366890024233456200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK)) = N3.frac (1131372711768) 1099511627776 := root129_rup_cert (1131372711768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F02LogUp = N3.frac (141421588971) (137438953472) := by simp only [q11EdgeS005G023082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1131372711768 : Int) * 137438953472 = (141421588971 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082F02LogArgument / pow2z q11EdgeS005G023082F02LogK)) = q11EdgeS005G023082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F02LogY_exact : logCoordinate q11EdgeS005G023082F02LogDown = q11EdgeS005G023082F02LogY := by
  have hBridge1 : q11EdgeS005G023082F02LogDown = N3.frac (1131372711767) (1099511627776) := by simp only [q11EdgeS005G023082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1131372711767 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (31861083991 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082F02LogDown - (1 : Rat)) = N3.frac (31861083991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1131372711767 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2230884339543 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F02LogDown + (1 : Rat)) = N3.frac (2230884339543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31861083991 : Int) * 1099511627776 * (2230884339543 : Int) = (31861083991 : Int) * 1099511627776 * (2230884339543 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082F02LogDown - (1 : Rat)) / (q11EdgeS005G023082F02LogDown + (1 : Rat))) = N3.frac (31861083991) (2230884339543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082F02LogDown = ((q11EdgeS005G023082F02LogDown - (1 : Rat)) / (q11EdgeS005G023082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082F02LogDown = N3.frac (31861083991) (2230884339543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31861083991 : Int) * 2230884339543 = (31861083991 : Int) * 2230884339543 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082F02LogDown = q11EdgeS005G023082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082F02LogH0 : Rat := ((106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308 : Rat) / 106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715)
def q11EdgeS005G023082F02LogH1 : Rat := ((7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353 : Rat) / 21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035)
def q11EdgeS005G023082F02LogH2 : Rat := ((863025539682909057414323172215513480651733201932143429070406671899065249568 : Rat) / 4314499005990564418300786558323455349284792778846248276454726595225842641715)
def q11EdgeS005G023082F02LogH3 : Rat := ((24772915617579406936794678154628792625648766772645 : Rat) / 173382898648060849975129245268656022863668575973607)
def q11EdgeS005G023082F02LogH4 : Rat := ((553075055137959741983132 : Rat) / 4976844936418207313448849)
def q11EdgeS005G023082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F02LogP1 : Rat := ((1015128673081556488081 : Rat) / 4976844936418207313448849)
def q11EdgeS005G023082F02LogP2 : Rat := ((1030486222912321588047063153774106295062561 : Rat) / 24768985521151549996447035038379431837666939424801)
def q11EdgeS005G023082F02LogP3 : Rat := ((1046076112093810046380051345541502763235636170131249825345835441 : Rat) / 123271400171158983380022473094955867122422650824178522184420759863595504049)
def q11EdgeS005G023082F02LogP4 : Rat := ((1061901855612102937863647615072882881228048114296793597338561461885150752846903878721 : Rat) / 613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601)
def q11EdgeS005G023082F02LogP5 : Rat := ((1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401 : Rat) / 3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249)
def q11EdgeS005G023082F02LogP6 : Rat := ((1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481 : Rat) / 15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401)
theorem q11EdgeS005G023082F02LogH6_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 6 0 = q11EdgeS005G023082F02LogH6 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082F02LogH5_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 5 1 = q11EdgeS005G023082F02LogH5 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1015128673081556488081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4976844936418207313448849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH6)) = q11EdgeS005G023082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 5 0 q11EdgeS005G023082F02LogH6 q11EdgeS005G023082F02LogH5 q11EdgeS005G023082F02LogH6_exact hBridge32
theorem q11EdgeS005G023082F02LogH4_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 4 2 = q11EdgeS005G023082F02LogH4 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH4 = N3.frac (553075055137959741983132) (4976844936418207313448849) := by simp only [q11EdgeS005G023082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1015128673081556488081 : Int) * (1 : Int) * (4976844936418207313448849 : Int) = (92284424825596044371 : Int) * 4976844936418207313448849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH5) = N3.frac (92284424825596044371) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4976844936418207313448849 + (92284424825596044371 : Int) * 9) * (4976844936418207313448849 : Int) = (553075055137959741983132 : Int) * 9 * 4976844936418207313448849 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH5)) = N3.frac (553075055137959741983132) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (553075055137959741983132 : Int) * 4976844936418207313448849 = (553075055137959741983132 : Int) * 4976844936418207313448849 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH5)) = q11EdgeS005G023082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 4 1 q11EdgeS005G023082F02LogH5 q11EdgeS005G023082F02LogH4 q11EdgeS005G023082F02LogH5_exact hBridge32
theorem q11EdgeS005G023082F02LogH3_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 3 3 = q11EdgeS005G023082F02LogH3 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH3 = N3.frac (24772915617579406936794678154628792625648766772645) (173382898648060849975129245268656022863668575973607) := by simp only [q11EdgeS005G023082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F02LogH4 = N3.frac (553075055137959741983132) (4976844936418207313448849) := by simp only [q11EdgeS005G023082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24768985521151549996447035038379431837666939424801 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1015128673081556488081 : Int) * (553075055137959741983132 : Int) * (24768985521151549996447035038379431837666939424801 : Int) = (561442346836705763949016607051541140261049692 : Int) * 4976844936418207313448849 * 4976844936418207313448849 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH4) = N3.frac (561442346836705763949016607051541140261049692) (24768985521151549996447035038379431837666939424801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24768985521151549996447035038379431837666939424801 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (173382898648060849975129245268656022863668575973607 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 24768985521151549996447035038379431837666939424801 + (561442346836705763949016607051541140261049692 : Int) * 7) * (173382898648060849975129245268656022863668575973607 : Int) = (24772915617579406936794678154628792625648766772645 : Int) * 7 * 24768985521151549996447035038379431837666939424801 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH4)) = N3.frac (24772915617579406936794678154628792625648766772645) (173382898648060849975129245268656022863668575973607) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173382898648060849975129245268656022863668575973607 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173382898648060849975129245268656022863668575973607 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24772915617579406936794678154628792625648766772645 : Int) * 173382898648060849975129245268656022863668575973607 = (24772915617579406936794678154628792625648766772645 : Int) * 173382898648060849975129245268656022863668575973607 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH4)) = q11EdgeS005G023082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 3 2 q11EdgeS005G023082F02LogH4 q11EdgeS005G023082F02LogH3 q11EdgeS005G023082F02LogH4_exact hBridge32
theorem q11EdgeS005G023082F02LogH2_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 2 4 = q11EdgeS005G023082F02LogH2 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH2 = N3.frac (863025539682909057414323172215513480651733201932143429070406671899065249568) (4314499005990564418300786558323455349284792778846248276454726595225842641715) := by simp only [q11EdgeS005G023082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F02LogH3 = N3.frac (24772915617579406936794678154628792625648766772645) (173382898648060849975129245268656022863668575973607) := by simp only [q11EdgeS005G023082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173382898648060849975129245268656022863668575973607 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (862899801198112883660157311664691069856958555769249655290945319045168528343 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1015128673081556488081 : Int) * (24772915617579406936794678154628792625648766772645 : Int) * (862899801198112883660157311664691069856958555769249655290945319045168528343 : Int) = (25147696959234750833172110164482158954929232578754755892270570779344245 : Int) * 4976844936418207313448849 * 173382898648060849975129245268656022863668575973607 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH3) = N3.frac (25147696959234750833172110164482158954929232578754755892270570779344245) (862899801198112883660157311664691069856958555769249655290945319045168528343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (862899801198112883660157311664691069856958555769249655290945319045168528343 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4314499005990564418300786558323455349284792778846248276454726595225842641715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 862899801198112883660157311664691069856958555769249655290945319045168528343 + (25147696959234750833172110164482158954929232578754755892270570779344245 : Int) * 5) * (4314499005990564418300786558323455349284792778846248276454726595225842641715 : Int) = (863025539682909057414323172215513480651733201932143429070406671899065249568 : Int) * 5 * 862899801198112883660157311664691069856958555769249655290945319045168528343 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH3)) = N3.frac (863025539682909057414323172215513480651733201932143429070406671899065249568) (4314499005990564418300786558323455349284792778846248276454726595225842641715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4314499005990564418300786558323455349284792778846248276454726595225842641715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4314499005990564418300786558323455349284792778846248276454726595225842641715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (863025539682909057414323172215513480651733201932143429070406671899065249568 : Int) * 4314499005990564418300786558323455349284792778846248276454726595225842641715 = (863025539682909057414323172215513480651733201932143429070406671899065249568 : Int) * 4314499005990564418300786558323455349284792778846248276454726595225842641715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH3)) = q11EdgeS005G023082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 2 3 q11EdgeS005G023082F02LogH3 q11EdgeS005G023082F02LogH2 q11EdgeS005G023082F02LogH3_exact hBridge32
theorem q11EdgeS005G023082F02LogH1_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 1 5 = q11EdgeS005G023082F02LogH1 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH1 = N3.frac (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353) (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035) := by simp only [q11EdgeS005G023082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F02LogH2 = N3.frac (863025539682909057414323172215513480651733201932143429070406671899065249568) (4314499005990564418300786558323455349284792778846248276454726595225842641715) := by simp only [q11EdgeS005G023082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4314499005990564418300786558323455349284792778846248276454726595225842641715 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1015128673081556488081 : Int) * (863025539682909057414323172215513480651733201932143429070406671899065249568 : Int) * (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) = (876081970933805644373430458064702862101081735975485698193282370159007587380936655925433882399008 : Int) * 4976844936418207313448849 * 4314499005990564418300786558323455349284792778846248276454726595225842641715 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH2) = N3.frac (876081970933805644373430458064702862101081735975485698193282370159007587380936655925433882399008) (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 + (876081970933805644373430458064702862101081735975485698193282370159007587380936655925433882399008 : Int) * 3) * (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) = (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353 : Int) * 3 * 21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH2)) = N3.frac (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353) (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353 : Int) * 21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 = (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353 : Int) * 21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH2)) = q11EdgeS005G023082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 1 4 q11EdgeS005G023082F02LogH2 q11EdgeS005G023082F02LogH1 q11EdgeS005G023082F02LogH2_exact hBridge32
theorem q11EdgeS005G023082F02LogH0_exact : hsum (q11EdgeS005G023082F02LogY ^ 2) 0 6 = q11EdgeS005G023082F02LogH0 := by
  have hBridge1 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge8 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F02LogH0 = N3.frac (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308) (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715) := by simp only [q11EdgeS005G023082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F02LogH1 = N3.frac (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353) (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035) := by simp only [q11EdgeS005G023082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1015128673081556488081 : Int) * (7158406925686110214702739670684663444876431733611679794747078873881368606230589590700250802444444353 : Int) * (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) = (7266704123849565205896604311839235743159260414067875112542625678132206737253990684157171400144161625296504580540112256593 : Int) * 4976844936418207313448849 * 21472592531145529227175098720679796226042991955627112927146656774533628795929625962132976105686136035 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH1) = N3.frac (7266704123849565205896604311839235743159260414067875112542625678132206737253990684157171400144161625296504580540112256593) (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 + (7266704123849565205896604311839235743159260414067875112542625678132206737253990684157171400144161625296504580540112256593 : Int) * 1) * (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) = (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308 : Int) * 1 * 106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH1)) = N3.frac (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308) (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308 : Int) * 106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 = (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308 : Int) * 106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F02LogY ^ 2) * q11EdgeS005G023082F02LogH1)) = q11EdgeS005G023082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 0 5 q11EdgeS005G023082F02LogH1 q11EdgeS005G023082F02LogH0 q11EdgeS005G023082F02LogH1_exact hBridge32
theorem q11EdgeS005G023082F02LogP0_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F02LogP0 := by
  have hBridge1 : q11EdgeS005G023082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082F02LogP1_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F02LogP1 := by
  have hBridge1 : q11EdgeS005G023082F02LogP1 = N3.frac (1015128673081556488081) (4976844936418207313448849) := by simp only [q11EdgeS005G023082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge10 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1015128673081556488081 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 1 * 4976844936418207313448849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogP0 * (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1015128673081556488081 : Int) * 4976844936418207313448849 = (1015128673081556488081 : Int) * 4976844936418207313448849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F02LogP0 * (q11EdgeS005G023082F02LogY ^ 2)) = q11EdgeS005G023082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 0 q11EdgeS005G023082F02LogP0 q11EdgeS005G023082F02LogP1 q11EdgeS005G023082F02LogP0_exact hBridge19
theorem q11EdgeS005G023082F02LogP2_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F02LogP2 := by
  have hBridge1 : q11EdgeS005G023082F02LogP2 = N3.frac (1030486222912321588047063153774106295062561) (24768985521151549996447035038379431837666939424801) := by simp only [q11EdgeS005G023082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F02LogP1 = N3.frac (1015128673081556488081) (4976844936418207313448849) := by simp only [q11EdgeS005G023082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge10 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge9.trans hBridge8
  have hInt11 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24768985521151549996447035038379431837666939424801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1015128673081556488081 : Int) * (1015128673081556488081 : Int) * (24768985521151549996447035038379431837666939424801 : Int) = (1030486222912321588047063153774106295062561 : Int) * 4976844936418207313448849 * 4976844936418207313448849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogP1 * (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (1030486222912321588047063153774106295062561) (24768985521151549996447035038379431837666939424801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24768985521151549996447035038379431837666939424801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24768985521151549996447035038379431837666939424801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1030486222912321588047063153774106295062561 : Int) * 24768985521151549996447035038379431837666939424801 = (1030486222912321588047063153774106295062561 : Int) * 24768985521151549996447035038379431837666939424801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F02LogP1 * (q11EdgeS005G023082F02LogY ^ 2)) = q11EdgeS005G023082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 1 q11EdgeS005G023082F02LogP1 q11EdgeS005G023082F02LogP2 q11EdgeS005G023082F02LogP1_exact hBridge19
theorem q11EdgeS005G023082F02LogP3_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F02LogP3 := by
  have hBridge1 : q11EdgeS005G023082F02LogP3 = N3.frac (1046076112093810046380051345541502763235636170131249825345835441) (123271400171158983380022473094955867122422650824178522184420759863595504049) := by simp only [q11EdgeS005G023082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F02LogP2 = N3.frac (1030486222912321588047063153774106295062561) (24768985521151549996447035038379431837666939424801) := by simp only [q11EdgeS005G023082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge10 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge9.trans hBridge8
  have hInt11 : (24768985521151549996447035038379431837666939424801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (123271400171158983380022473094955867122422650824178522184420759863595504049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1030486222912321588047063153774106295062561 : Int) * (1015128673081556488081 : Int) * (123271400171158983380022473094955867122422650824178522184420759863595504049 : Int) = (1046076112093810046380051345541502763235636170131249825345835441 : Int) * 24768985521151549996447035038379431837666939424801 * 4976844936418207313448849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogP2 * (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (1046076112093810046380051345541502763235636170131249825345835441) (123271400171158983380022473094955867122422650824178522184420759863595504049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123271400171158983380022473094955867122422650824178522184420759863595504049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (123271400171158983380022473094955867122422650824178522184420759863595504049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1046076112093810046380051345541502763235636170131249825345835441 : Int) * 123271400171158983380022473094955867122422650824178522184420759863595504049 = (1046076112093810046380051345541502763235636170131249825345835441 : Int) * 123271400171158983380022473094955867122422650824178522184420759863595504049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F02LogP2 * (q11EdgeS005G023082F02LogY ^ 2)) = q11EdgeS005G023082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 2 q11EdgeS005G023082F02LogP2 q11EdgeS005G023082F02LogP3 q11EdgeS005G023082F02LogP2_exact hBridge19
theorem q11EdgeS005G023082F02LogP4_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F02LogP4 := by
  have hBridge1 : q11EdgeS005G023082F02LogP4 = N3.frac (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721) (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601) := by simp only [q11EdgeS005G023082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F02LogP3 = N3.frac (1046076112093810046380051345541502763235636170131249825345835441) (123271400171158983380022473094955867122422650824178522184420759863595504049) := by simp only [q11EdgeS005G023082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge10 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge9.trans hBridge8
  have hInt11 : (123271400171158983380022473094955867122422650824178522184420759863595504049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1046076112093810046380051345541502763235636170131249825345835441 : Int) * (1015128673081556488081 : Int) * (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 : Int) = (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721 : Int) * 123271400171158983380022473094955867122422650824178522184420759863595504049 * 4976844936418207313448849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogP3 * (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721) (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721 : Int) * 613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 = (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721 : Int) * 613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F02LogP3 * (q11EdgeS005G023082F02LogY ^ 2)) = q11EdgeS005G023082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 3 q11EdgeS005G023082F02LogP3 q11EdgeS005G023082F02LogP4 q11EdgeS005G023082F02LogP3_exact hBridge19
theorem q11EdgeS005G023082F02LogP5_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F02LogP5 := by
  have hBridge1 : q11EdgeS005G023082F02LogP5 = N3.frac (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401) (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249) := by simp only [q11EdgeS005G023082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F02LogP4 = N3.frac (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721) (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601) := by simp only [q11EdgeS005G023082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge10 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge9.trans hBridge8
  have hInt11 : (613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1061901855612102937863647615072882881228048114296793597338561461885150752846903878721 : Int) * (1015128673081556488081 : Int) * (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 : Int) = (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401 : Int) * 613502643747015120776431392019422749315514055875060369347047336415246537026560741775227888733889601 * 4976844936418207313448849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogP4 * (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401) (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401 : Int) * 3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 = (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401 : Int) * 3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F02LogP4 * (q11EdgeS005G023082F02LogY ^ 2)) = q11EdgeS005G023082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 4 q11EdgeS005G023082F02LogP4 q11EdgeS005G023082F02LogP5 q11EdgeS005G023082F02LogP4_exact hBridge19
theorem q11EdgeS005G023082F02LogP6_exact : (q11EdgeS005G023082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F02LogP6 := by
  have hBridge1 : q11EdgeS005G023082F02LogP6 = N3.frac (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481) (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401) := by simp only [q11EdgeS005G023082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F02LogP5 = N3.frac (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401) (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249) := by simp only [q11EdgeS005G023082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge10 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge9.trans hBridge8
  have hInt11 : (3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1077967021630356644083346314639772057827320741295440657297731201250272663330350739730048360235661906024401 : Int) * (1015128673081556488081 : Int) * (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 : Int) = (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481 : Int) * 3053307526011515561386816455096780759704786480897454852007902192033389323759255481585526538638169580015042740703169726519249 * 4976844936418207313448849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F02LogP5 * (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481) (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481 : Int) * 15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 = (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481 : Int) * 15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F02LogP5 * (q11EdgeS005G023082F02LogY ^ 2)) = q11EdgeS005G023082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02LogY ^ 2) 5 q11EdgeS005G023082F02LogP5 q11EdgeS005G023082F02LogP6 q11EdgeS005G023082F02LogP5_exact hBridge19
def q11EdgeS005G023082F02LogPositive : QI := ⟨((2317778339709 : Rat) / 1099511627776), ((2317778339711 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F02LogPositive_exact : logPos q11EdgeS005G023082F02LogArgument q11EdgeS005G023082F02LogK = q11EdgeS005G023082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082F02LogArgument q11EdgeS005G023082F02LogK q11EdgeS005G023082F02LogDown q11EdgeS005G023082F02LogUp q11EdgeS005G023082F02LogY q11EdgeS005G023082F02LogH0 q11EdgeS005G023082F02LogP6 q11EdgeS005G023082F02LogPositive
    q11EdgeS005G023082F02LogDown_exact q11EdgeS005G023082F02LogUp_exact q11EdgeS005G023082F02LogY_exact q11EdgeS005G023082F02LogH0_exact q11EdgeS005G023082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F02LogDown = N3.frac (1131372711767) (1099511627776) := by simp only [q11EdgeS005G023082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F02LogUp = N3.frac (141421588971) (137438953472) := by simp only [q11EdgeS005G023082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F02LogY = N3.frac (31861083991) (2230884339543) := by simp only [q11EdgeS005G023082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082F02LogH0 = N3.frac (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308) (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715) := by simp only [q11EdgeS005G023082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F02LogP6 = N3.frac (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481) (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401) := by simp only [q11EdgeS005G023082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1131372711767 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2230884339543 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2230884339543 ≤ (31861083991 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G023082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31861083991 : Int) * (106873030114526894213744472532699165825410686091824987695389119346846758538311195846177586023736079462151792429191480540430308 : Int) * (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) = (3405090588851613725772484545976320616299046711640571471435334254937407634795229402150714384603882947360668364177667681720292114469999228 : Int) * 2230884339543 * 106865763410403044648538575928387326589667526831410919820276576721168626331573941855493428852335935300526495924610940428173715 := by decide +kernel
  have hBridge21 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0) = N3.frac (3405090588851613725772484545976320616299046711640571471435334254937407634795229402150714384603882947360668364177667681720292114469999228) (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3405090588851613725772484545976320616299046711640571471435334254937407634795229402150714384603882947360668364177667681720292114469999228 : Int) * (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) = (6810181177703227451544969091952641232598093423281142942870668509874815269590458804301428769207765894721336728355335363440584228939998456 : Int) * 1 * 238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) = N3.frac (6810181177703227451544969091952641232598093423281142942870668509874815269590458804301428769207765894721336728355335363440584228939998456) (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33900157243873369259665484825000255986854969583020806007756269641022047169214404447036035108077762414025086753236147238360183234490856267226993090120121025098743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31861083991 : Int) * (1094275232293301441176367896610674874965241212899367702186519330702430449997824381811634246022196660188314247339697802251664481 : Int) * (33900157243873369259665484825000255986854969583020806007756269641022047169214404447036035108077762414025086753236147238360183234490856267226993090120121025098743 : Int) = (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * 2230884339543 * 15195838100158015036959602171437894525362120467935731290131741585766052342233703773023409063129404707675353848529764634565629553205500995646375394401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) = N3.frac (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671) (33900157243873369259665484825000255986854969583020806007756269641022047169214404447036035108077762414025086753236147238360183234490856267226993090120121025098743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2230884339543 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (31861083991 : Int) * (31861083991 : Int) * (4976844936418207313448849 : Int) = (1015128673081556488081 : Int) * 2230884339543 * 2230884339543 := by decide +kernel
  have hBridge36 : (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) = N3.frac (1015128673081556488081) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G023082F02LogY ^ 2) = (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogY) := pow_two q11EdgeS005G023082F02LogY
  have hBridge38 : (q11EdgeS005G023082F02LogY ^ 2) = N3.frac (1015128673081556488081) (4976844936418207313448849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4976844936418207313448849 - (1015128673081556488081 : Int) * 1) * (4976844936418207313448849 : Int) = (4975829807745125756960768 : Int) * 1 * 4976844936418207313448849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2)) = N3.frac (4975829807745125756960768) (4976844936418207313448849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33900157243873369259665484825000255986854969583020806007756269641022047169214404447036035108077762414025086753236147238360183234490856267226993090120121025098743 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4976844936418207313448849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (33893242617824160652917110087191802260330141521526404378227179108189865636198449660584676769597900856117485739952581279790388596121148620283613074156676737662976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4975829807745125756960768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * 4976844936418207313448849 * (33893242617824160652917110087191802260330141521526404378227179108189865636198449660584676769597900856117485739952581279790388596121148620283613074156676737662976 : Int) = (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * 33900157243873369259665484825000255986854969583020806007756269641022047169214404447036035108077762414025086753236147238360183234490856267226993090120121025098743 * (4975829807745125756960768 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))) = N3.frac (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671) (33893242617824160652917110087191802260330141521526404378227179108189865636198449660584676769597900856117485739952581279790388596121148620283613074156676737662976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (33893242617824160652917110087191802260330141521526404378227179108189865636198449660584676769597900856117485739952581279790388596121148620283613074156676737662976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * (16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 : Int) = (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * 1 * 33893242617824160652917110087191802260330141521526404378227179108189865636198449660584676769597900856117485739952581279790388596121148620283613074156676737662976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2)))) = N3.frac (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671) (16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G023082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G023082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G023082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G023082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((141421588971 : Int) * 1099511627776 - (1131372711767 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G023082F02LogUp - q11EdgeS005G023082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1131372711767 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1131372711767 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1131372711767 : Int) = (1 : Int) * 1099511627776 * (1131372711767 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G023082F02LogUp - q11EdgeS005G023082F02LogDown) / q11EdgeS005G023082F02LogDown) = N3.frac (1) (1131372711767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (197710581937307603808683142175285513185259158875570692206325211464440882877824289686743947822654421660685333483056724132110600144040033618321076265913947636367360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((6810181177703227451544969091952641232598093423281142942870668509874815269590458804301428769207765894721336728355335363440584228939998456 : Int) * 16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 - (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * 238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245) * (197710581937307603808683142175285513185259158875570692206325211464440882877824289686743947822654421660685333483056724132110600144040033618321076265913947636367360 : Int) = (5647717083360087393095292786864612203074855895644780700659345484542774196823244370264321359912584040045313446957009181582326942561945303138737960211608117152873 : Int) * 238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 * 16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) = N3.frac (5647717083360087393095292786864612203074855895644780700659345484542774196823244370264321359912584040045313446957009181582326942561945303138737960211608117152873) (197710581937307603808683142175285513185259158875570692206325211464440882877824289686743947822654421660685333483056724132110600144040033618321076265913947636367360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G023082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (197710581937307603808683142175285513185259158875570692206325211464440882877824289686743947822654421660685333483056724132110600144040033618321076265913947636367360 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (18855150407534370785587610452202369040037074935490674229271432062572563445837429970430750639214937368458302830033943570338306440738681184608562113372225536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5647717083360087393095292786864612203074855895644780700659345484542774196823244370264321359912584040045313446957009181582326942561945303138737960211608117152873 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 197710581937307603808683142175285513185259158875570692206325211464440882877824289686743947822654421660685333483056724132110600144040033618321076265913947636367360) * (18855150407534370785587610452202369040037074935490674229271432062572563445837429970430750639214937368458302830033943570338306440738681184608562113372225536000000000000000000000 : Int) = (39746791304921391815608572373920350916927014724681748214797021875645475553626893494954796952737711630475538396601195873503269187904359529574611013755682781878366205478608283161 : Int) * 197710581937307603808683142175285513185259158875570692206325211464440882877824289686743947822654421660685333483056724132110600144040033618321076265913947636367360 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogK : Rat) * L2.lo)) = N3.frac (39746791304921391815608572373920350916927014724681748214797021875645475553626893494954796952737711630475538396601195873503269187904359529574611013755682781878366205478608283161) (18855150407534370785587610452202369040037074935490674229271432062572563445837429970430750639214937368458302830033943570338306440738681184608562113372225536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((6810181177703227451544969091952641232598093423281142942870668509874815269590458804301428769207765894721336728355335363440584228939998456 : Int) * 16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 + (34864795085367912764001603398228716418460973489761466990157366743455241595216608396168131453485165440579566111192059986098390948692423671 : Int) * 238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245) * (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 : Int) = (16943151250080262179288318896249812363118047799172218112127328721772605893159044126465005946649417282723672110072771506327821397313619353615240768001232821115589 : Int) * 238405158025575491516191321520158119144081883163246381370095839118197239420845892203961541971619913495680231080947758956338435817447712245 * 16946621308912080326458555043595901130165070760763202189113589554094932818099224830292338384798950428058742869976290639895194298060574310141806537078338368831488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) = N3.frac (16943151250080262179288318896249812363118047799172218112127328721772605893159044126465005946649417282723672110072771506327821397313619353615240768001232821115589) (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1131372711767 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((16943151250080262179288318896249812363118047799172218112127328721772605893159044126465005946649417282723672110072771506327821397313619353615240768001232821115589 : Int) * 1131372711767 + (1 : Int) * 593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080) * (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 : Int) = (16943151250604520666030108934082089959486995063926242150595033675206157407474991452821493671537458849141509621039194868768214794255425266572032038545767215749829 : Int) * 593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 * 1131372711767 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogUp - q11EdgeS005G023082F02LogDown) / q11EdgeS005G023082F02LogDown)) = N3.frac (16943151250604520666030108934082089959486995063926242150595033675206157407474991452821493671537458849141509621039194868768214794255425266572032038545767215749829) (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G023082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (56565451222603112356762831356607107120111224806472022687814296187717690337512289911292251917644812105374908490101830711014919322216043553825686340116676608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((16943151250604520666030108934082089959486995063926242150595033675206157407474991452821493671537458849141509621039194868768214794255425266572032038545767215749829 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080) * (56565451222603112356762831356607107120111224806472022687814296187717690337512289911292251917644812105374908490101830711014919322216043553825686340116676608000000000000000000000 : Int) = (119240373914814172632392011392364616229683915845394719519582213397957122447057570404642117750465115228205853395767872242603714153976168710407412825584761431463507781474241285557 : Int) * 593131745811922811426049426525856539555777476626712076618975634393322648633472869060231843467963264982056000449170172396331800432120100854963228797741842909102080 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogUp - q11EdgeS005G023082F02LogDown) / q11EdgeS005G023082F02LogDown)) + ((q11EdgeS005G023082F02LogK : Rat) * L2.hi)) = N3.frac (119240373914814172632392011392364616229683915845394719519582213397957122447057570404642117750465115228205853395767872242603714153976168710407412825584761431463507781474241285557) (56565451222603112356762831356607107120111224806472022687814296187717690337512289911292251917644812105374908490101830711014919322216043553825686340116676608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18855150407534370785587610452202369040037074935490674229271432062572563445837429970430750639214937368458302830033943570338306440738681184608562113372225536000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2317778339709 : Int) * 18855150407534370785587610452202369040037074935490674229271432062572563445837429970430750639214937368458302830033943570338306440738681184608562113372225536000000000000000000000 ≤ (39746791304921391815608572373920350916927014724681748214797021875645475553626893494954796952737711630475538396601195873503269187904359529574611013755682781878366205478608283161 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (39746791304921391815608572373920350916927014724681748214797021875645475553626893494954796952737711630475538396601195873503269187904359529574611013755682781878366205478608283161 : Int) * 1099511627776 < ((2317778339709 : Int)+1) * 18855150407534370785587610452202369040037074935490674229271432062572563445837429970430750639214937368458302830033943570338306440738681184608562113372225536000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogK : Rat) * L2.lo))) = N3.frac (2317778339709) 1099511627776 := root129_rdn_cert (2317778339709 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (56565451222603112356762831356607107120111224806472022687814296187717690337512289911292251917644812105374908490101830711014919322216043553825686340116676608000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2317778339711 : Int)-1) * 56565451222603112356762831356607107120111224806472022687814296187717690337512289911292251917644812105374908490101830711014919322216043553825686340116676608000000000000000000000 < (119240373914814172632392011392364616229683915845394719519582213397957122447057570404642117750465115228205853395767872242603714153976168710407412825584761431463507781474241285557 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (119240373914814172632392011392364616229683915845394719519582213397957122447057570404642117750465115228205853395767872242603714153976168710407412825584761431463507781474241285557 : Int) * 1099511627776 ≤ (2317778339711 : Int) * 56565451222603112356762831356607107120111224806472022687814296187717690337512289911292251917644812105374908490101830711014919322216043553825686340116676608000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogUp - q11EdgeS005G023082F02LogDown) / q11EdgeS005G023082F02LogDown)) + ((q11EdgeS005G023082F02LogK : Rat) * L2.hi))) = N3.frac (2317778339711) 1099511627776 := root129_rup_cert (2317778339711 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G023082F02LogPositive.lo = N3.frac (2317778339709) (1099511627776) := by simp only [q11EdgeS005G023082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G023082F02LogPositive.hi = N3.frac (2317778339711) (1099511627776) := by simp only [q11EdgeS005G023082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2317778339709 : Int) * 1099511627776 = (2317778339709 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogK : Rat) * L2.lo))) = q11EdgeS005G023082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2317778339711 : Int) * 1099511627776 = (2317778339711 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F02LogY * q11EdgeS005G023082F02LogP6) / ((1 : Rat) - (q11EdgeS005G023082F02LogY ^ 2))))) + ((q11EdgeS005G023082F02LogUp - q11EdgeS005G023082F02LogDown) / q11EdgeS005G023082F02LogDown)) + ((q11EdgeS005G023082F02LogK : Rat) * L2.hi))) = q11EdgeS005G023082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G023082F02LogValue : QI := ⟨((2317778339709 : Rat) / 1099511627776), ((2317778339711 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F02LogValue_exact : logI q11EdgeS005G023082F02LogArgument = q11EdgeS005G023082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082F02LogArgument q11EdgeS005G023082F02LogK q11EdgeS005G023082F02LogPositive q11EdgeS005G023082F02LogValue q11EdgeS005G023082F02LogK_exact q11EdgeS005G023082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F02LogArgument = N3.frac (8540554681663012512417438011512110260423126281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (8540554681663012512417438011512110260423126281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F02LogPositive.lo = N3.frac (2317778339709) (1099511627776) := by simp only [q11EdgeS005G023082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082F02LogPositive.hi = N3.frac (2317778339711) (1099511627776) := by simp only [q11EdgeS005G023082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082F02LogValue.lo = N3.frac (2317778339709) (1099511627776) := by simp only [q11EdgeS005G023082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082F02LogValue.hi = N3.frac (2317778339711) (1099511627776) := by simp only [q11EdgeS005G023082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2317778339709 : Int) * 1099511627776 = (2317778339709 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F02LogPositive.lo = q11EdgeS005G023082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2317778339711 : Int) * 1099511627776 = (2317778339711 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082F02LogPositive.hi = q11EdgeS005G023082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082F02AtanMagnitude : Rat := ((88470822032588295305341 : Rat) / 26710827964350000000000)
def q11EdgeS005G023082F02AtanReduced : Rat := ((26710827964350000000000 : Rat) / 88470822032588295305341)
def q11EdgeS005G023082F02AtanRatio : Rat := ((18372489824811704694659 : Rat) / 380594116094703181221364)
def q11EdgeS005G023082F02AtanDown : Rat := ((26538463601 : Rat) / 549755813888)
def q11EdgeS005G023082F02AtanUp : Rat := ((53076927203 : Rat) / 1099511627776)
def q11EdgeS005G023082F02AtanIndex : Nat := 1
theorem q11EdgeS005G023082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082F02AtanArgument = q11EdgeS005G023082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082F02AtanArgument = N3.frac (88470822032588295305341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 26710827964350000000000 ≤ (88470822032588295305341 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G023082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082F02AtanMagnitude = N3.frac (88470822032588295305341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (88470822032588295305341 : Int) * 26710827964350000000000 = (88470822032588295305341 : Int) * 26710827964350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F02AtanArgument = q11EdgeS005G023082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082F02AtanMagnitude = q11EdgeS005G023082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G023082F02AtanMagnitude = N3.frac (88470822032588295305341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 26710827964350000000000 < (88470822032588295305341 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (26710827964350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 26710827964350000000000 * (88470822032588295305341 : Int) = (26710827964350000000000 : Int) * 1 * (88470822032588295305341 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082F02AtanMagnitude) = N3.frac (26710827964350000000000) (88470822032588295305341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082F02AtanReduced = N3.frac (26710827964350000000000) (88470822032588295305341) := by simp only [q11EdgeS005G023082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (26710827964350000000000 : Int) * 88470822032588295305341 = (26710827964350000000000 : Int) * 88470822032588295305341 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082F02AtanMagnitude) = q11EdgeS005G023082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082F02AtanIndex_exact : atIdx q11EdgeS005G023082F02AtanReduced = q11EdgeS005G023082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G023082F02AtanReduced = N3.frac (26710827964350000000000) (88470822032588295305341) := by simp only [q11EdgeS005G023082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (88470822032588295305341 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 88470822032588295305341 ≤ (26710827964350000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (88470822032588295305341 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (26710827964350000000000 : Int) * 8 < (3 : Int) * 88470822032588295305341 := by decide +kernel
  have hBridge25 : q11EdgeS005G023082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G023082F02AtanIndex]
theorem q11EdgeS005G023082F02AtanRatio_exact : (q11EdgeS005G023082F02AtanReduced - (q11EdgeS005G023082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082F02AtanReduced * ((q11EdgeS005G023082F02AtanIndex : Rat) / 4)) = q11EdgeS005G023082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G023082F02AtanReduced = N3.frac (26710827964350000000000) (88470822032588295305341) := by simp only [q11EdgeS005G023082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G023082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G023082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (353883288130353181221364 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((26710827964350000000000 : Int) * 4 - (1 : Int) * 88470822032588295305341) * (353883288130353181221364 : Int) = (18372489824811704694659 : Int) * 88470822032588295305341 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082F02AtanReduced - ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (18372489824811704694659) (353883288130353181221364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26710827964350000000000 : Int) * (1 : Int) * (88470822032588295305341 : Int) = (6677706991087500000000 : Int) * 88470822032588295305341 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F02AtanReduced * ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (6677706991087500000000) (88470822032588295305341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 88470822032588295305341 + (6677706991087500000000 : Int) * 1) * (88470822032588295305341 : Int) = (95148529023675795305341 : Int) * 1 * 88470822032588295305341 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082F02AtanReduced * ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (95148529023675795305341) (88470822032588295305341) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (353883288130353181221364 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (88470822032588295305341 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (380594116094703181221364 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (95148529023675795305341 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18372489824811704694659 : Int) * 88470822032588295305341 * (380594116094703181221364 : Int) = (18372489824811704694659 : Int) * 353883288130353181221364 * (95148529023675795305341 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082F02AtanReduced - ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F02AtanReduced * ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18372489824811704694659) (380594116094703181221364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082F02AtanRatio = N3.frac (18372489824811704694659) (380594116094703181221364) := by simp only [q11EdgeS005G023082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (380594116094703181221364 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (380594116094703181221364 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (18372489824811704694659 : Int) * 380594116094703181221364 = (18372489824811704694659 : Int) * 380594116094703181221364 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082F02AtanReduced - ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F02AtanReduced * ((q11EdgeS005G023082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082F02AtanDown_exact : rdn q11EdgeS005G023082F02AtanRatio = q11EdgeS005G023082F02AtanDown := by
  have hBridge1 : q11EdgeS005G023082F02AtanRatio = N3.frac (18372489824811704694659) (380594116094703181221364) := by simp only [q11EdgeS005G023082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (380594116094703181221364 : Nat) := by decide +kernel
  have hInt3 : (53076927202 : Int) * 380594116094703181221364 ≤ (18372489824811704694659 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18372489824811704694659 : Int) * 1099511627776 < ((53076927202 : Int)+1) * 380594116094703181221364 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082F02AtanRatio) = N3.frac (53076927202) 1099511627776 := root129_rdn_cert (53076927202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (53076927202 : Int) * 549755813888 = (26538463601 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082F02AtanRatio) = q11EdgeS005G023082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082F02AtanUp_exact : rup q11EdgeS005G023082F02AtanRatio = q11EdgeS005G023082F02AtanUp := by
  have hBridge1 : q11EdgeS005G023082F02AtanRatio = N3.frac (18372489824811704694659) (380594116094703181221364) := by simp only [q11EdgeS005G023082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (380594116094703181221364 : Nat) := by decide +kernel
  have hInt3 : ((53076927203 : Int)-1) * 380594116094703181221364 < (18372489824811704694659 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18372489824811704694659 : Int) * 1099511627776 ≤ (53076927203 : Int) * 380594116094703181221364 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082F02AtanRatio) = N3.frac (53076927203) 1099511627776 := root129_rup_cert (53076927203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F02AtanUp = N3.frac (53076927203) (1099511627776) := by simp only [q11EdgeS005G023082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (53076927203 : Int) * 1099511627776 = (53076927203 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082F02AtanRatio) = q11EdgeS005G023082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082F02AtanH0 : Rat := ((8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G023082F02AtanH1 : Rat := ((9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G023082F02AtanH2 : Rat := ((19099853859880780978039342807914624284937819838616933418287325680606297317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G023082F02AtanH3 : Rat := ((9026682517820468517794850069492135831555723789439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G023082F02AtanH4 : Rat := ((3318207393487515813457175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G023082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F02AtanP1 : Rat := ((704290050301601887201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G023082F02AtanP2 : Rat := ((496024474953832916524736998463204727614401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G023082F02AtanP3 : Rat := ((349345102416060650214814011856794957908473643616978500225181601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G023082F02AtanP4 : Rat := ((246040279753225618315934387948185765768334147347180979516767584300727424324542588801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G023082F02AtanP5 : Rat := ((173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G023082F02AtanP6 : Rat := ((122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G023082F02AtanH6_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 6 0 = q11EdgeS005G023082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082F02AtanH5_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 5 1 = q11EdgeS005G023082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-704290050301601887201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH6)) = q11EdgeS005G023082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F02AtanDown ^ 2) 5 0 q11EdgeS005G023082F02AtanH6 q11EdgeS005G023082F02AtanH5 q11EdgeS005G023082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_479132cfc9a18571 : q11EdgeS005G023082F02AtanH4 = N3.frac (3318207393487515813457175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanH4_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 4 2 = q11EdgeS005G023082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH4 = N3.frac (3318207393487515813457175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_479132cfc9a18571
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-704290050301601887201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-704290050301601887201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH5) = N3.frac (-704290050301601887201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-704290050301601887201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318207393487515813457175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH5)) = N3.frac (3318207393487515813457175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318207393487515813457175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318207393487515813457175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH5)) = q11EdgeS005G023082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F02AtanDown ^ 2) 4 1 q11EdgeS005G023082F02AtanH5 q11EdgeS005G023082F02AtanH4 q11EdgeS005G023082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_83bd842b236a0e8a : q11EdgeS005G023082F02AtanH3 = N3.frac (9026682517820468517794850069492135831555723789439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanH3_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 3 3 = q11EdgeS005G023082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH3 = N3.frac (9026682517820468517794850069492135831555723789439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_83bd842b236a0e8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F02AtanH4 = N3.frac (3318207393487515813457175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_479132cfc9a18571
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-704290050301601887201 : Int) * (3318207393487515813457175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2336980452070469798635690419980764652194117175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH4) = N3.frac (-2336980452070469798635690419980764652194117175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2336980452070469798635690419980764652194117175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9026682517820468517794850069492135831555723789439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH4)) = N3.frac (9026682517820468517794850069492135831555723789439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9026682517820468517794850069492135831555723789439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9026682517820468517794850069492135831555723789439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH4)) = q11EdgeS005G023082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F02AtanDown ^ 2) 3 2 q11EdgeS005G023082F02AtanH4 q11EdgeS005G023082F02AtanH3 q11EdgeS005G023082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fcfc4adc9df11d67 : q11EdgeS005G023082F02AtanH2 = N3.frac (19099853859880780978039342807914624284937819838616933418287325680606297317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanH2_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 2 4 = q11EdgeS005G023082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH2 = N3.frac (19099853859880780978039342807914624284937819838616933418287325680606297317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcfc4adc9df11d67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F02AtanH3 = N3.frac (9026682517820468517794850069492135831555723789439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_83bd842b236a0e8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-704290050301601887201 : Int) * (9026682517820468517794850069492135831555723789439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6357402684532368145960088463458053851330846447875622524638293553070239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH3) = N3.frac (-6357402684532368145960088463458053851330846447875622524638293553070239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6357402684532368145960088463458053851330846447875622524638293553070239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19099853859880780978039342807914624284937819838616933418287325680606297317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH3)) = N3.frac (19099853859880780978039342807914624284937819838616933418287325680606297317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19099853859880780978039342807914624284937819838616933418287325680606297317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19099853859880780978039342807914624284937819838616933418287325680606297317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH3)) = q11EdgeS005G023082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F02AtanDown ^ 2) 2 3 q11EdgeS005G023082F02AtanH3 q11EdgeS005G023082F02AtanH2 q11EdgeS005G023082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_801bb328d91ccc03 : q11EdgeS005G023082F02AtanH1 = N3.frac (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanH1_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 1 5 = q11EdgeS005G023082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH1 = N3.frac (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_801bb328d91ccc03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F02AtanH2 = N3.frac (19099853859880780978039342807914624284937819838616933418287325680606297317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fcfc4adc9df11d67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-704290050301601887201 : Int) * (19099853859880780978039342807914624284937819838616933418287325680606297317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-13451837035728680198465725411999739461062908504654623590277655894631314518234966886692102939717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH2) = N3.frac (-13451837035728680198465725411999739461062908504654623590277655894631314518234966886692102939717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-13451837035728680198465725411999739461062908504654623590277655894631314518234966886692102939717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH2)) = N3.frac (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH2)) = q11EdgeS005G023082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F02AtanDown ^ 2) 1 4 q11EdgeS005G023082F02AtanH2 q11EdgeS005G023082F02AtanH1 q11EdgeS005G023082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_610f049a4b132914 : q11EdgeS005G023082F02AtanH0 = N3.frac (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanH0_exact : hsum (-q11EdgeS005G023082F02AtanDown ^ 2) 0 6 = q11EdgeS005G023082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge8 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (-704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F02AtanH0 = N3.frac (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_610f049a4b132914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F02AtanH1 = N3.frac (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_801bb328d91ccc03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-704290050301601887201 : Int) * (9623520922685564855607198612970159215094107885721649865819226473147024088906139389662218875231163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6777750034716734678234111865060496250539219612710118893229461945048468381138071170803272862424787073526992315926044763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH1) = N3.frac (-6777750034716734678234111865060496250539219612710118893229461945048468381138071170803272862424787073526992315926044763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6777750034716734678234111865060496250539219612710118893229461945048468381138071170803272862424787073526992315926044763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH1)) = N3.frac (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F02AtanDown ^ 2)) * q11EdgeS005G023082F02AtanH1)) = q11EdgeS005G023082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F02AtanDown ^ 2) 0 5 q11EdgeS005G023082F02AtanH1 q11EdgeS005G023082F02AtanH0 q11EdgeS005G023082F02AtanH1_exact hBridge33
theorem q11EdgeS005G023082F02AtanP0_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca9ed3d7c9c12b1a : q11EdgeS005G023082F02AtanP1 = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanP1_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP1 = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca9ed3d7c9c12b1a
  have hBridge2 : q11EdgeS005G023082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge10 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (704290050301601887201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F02AtanP0 * (q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (704290050301601887201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (704290050301601887201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F02AtanP0 * (q11EdgeS005G023082F02AtanDown ^ 2)) = q11EdgeS005G023082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02AtanDown ^ 2) 0 q11EdgeS005G023082F02AtanP0 q11EdgeS005G023082F02AtanP1 q11EdgeS005G023082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c382716327702fbb : q11EdgeS005G023082F02AtanP2 = N3.frac (496024474953832916524736998463204727614401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanP2_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP2 = N3.frac (496024474953832916524736998463204727614401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c382716327702fbb
  have hBridge2 : q11EdgeS005G023082F02AtanP1 = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca9ed3d7c9c12b1a
  have hBridge3 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge10 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (704290050301601887201 : Int) * (704290050301601887201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (496024474953832916524736998463204727614401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F02AtanP1 * (q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (496024474953832916524736998463204727614401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (496024474953832916524736998463204727614401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (496024474953832916524736998463204727614401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F02AtanP1 * (q11EdgeS005G023082F02AtanDown ^ 2)) = q11EdgeS005G023082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02AtanDown ^ 2) 1 q11EdgeS005G023082F02AtanP1 q11EdgeS005G023082F02AtanP2 q11EdgeS005G023082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_516ce5998747c300 : q11EdgeS005G023082F02AtanP3 = N3.frac (349345102416060650214814011856794957908473643616978500225181601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanP3_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP3 = N3.frac (349345102416060650214814011856794957908473643616978500225181601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_516ce5998747c300
  have hBridge2 : q11EdgeS005G023082F02AtanP2 = N3.frac (496024474953832916524736998463204727614401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c382716327702fbb
  have hBridge3 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge10 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (496024474953832916524736998463204727614401 : Int) * (704290050301601887201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (349345102416060650214814011856794957908473643616978500225181601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F02AtanP2 * (q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (349345102416060650214814011856794957908473643616978500225181601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (349345102416060650214814011856794957908473643616978500225181601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (349345102416060650214814011856794957908473643616978500225181601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F02AtanP2 * (q11EdgeS005G023082F02AtanDown ^ 2)) = q11EdgeS005G023082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02AtanDown ^ 2) 2 q11EdgeS005G023082F02AtanP2 q11EdgeS005G023082F02AtanP3 q11EdgeS005G023082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_11946baa6850abf3 : q11EdgeS005G023082F02AtanP4 = N3.frac (246040279753225618315934387948185765768334147347180979516767584300727424324542588801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanP4_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP4 = N3.frac (246040279753225618315934387948185765768334147347180979516767584300727424324542588801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_11946baa6850abf3
  have hBridge2 : q11EdgeS005G023082F02AtanP3 = N3.frac (349345102416060650214814011856794957908473643616978500225181601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_516ce5998747c300
  have hBridge3 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge10 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (349345102416060650214814011856794957908473643616978500225181601 : Int) * (704290050301601887201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (246040279753225618315934387948185765768334147347180979516767584300727424324542588801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F02AtanP3 * (q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (246040279753225618315934387948185765768334147347180979516767584300727424324542588801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246040279753225618315934387948185765768334147347180979516767584300727424324542588801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (246040279753225618315934387948185765768334147347180979516767584300727424324542588801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F02AtanP3 * (q11EdgeS005G023082F02AtanDown ^ 2)) = q11EdgeS005G023082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02AtanDown ^ 2) 3 q11EdgeS005G023082F02AtanP3 q11EdgeS005G023082F02AtanP4 q11EdgeS005G023082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70c8ebaa6dbc89a7 : q11EdgeS005G023082F02AtanP5 = N3.frac (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanP5_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP5 = N3.frac (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_70c8ebaa6dbc89a7
  have hBridge2 : q11EdgeS005G023082F02AtanP4 = N3.frac (246040279753225618315934387948185765768334147347180979516767584300727424324542588801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_11946baa6850abf3
  have hBridge3 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge10 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246040279753225618315934387948185765768334147347180979516767584300727424324542588801 : Int) * (704290050301601887201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F02AtanP4 * (q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F02AtanP4 * (q11EdgeS005G023082F02AtanDown ^ 2)) = q11EdgeS005G023082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02AtanDown ^ 2) 4 q11EdgeS005G023082F02AtanP4 q11EdgeS005G023082F02AtanP5 q11EdgeS005G023082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df9f19658e4a65bb : q11EdgeS005G023082F02AtanP6 = N3.frac (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanP6_exact : (q11EdgeS005G023082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G023082F02AtanP6 = N3.frac (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df9f19658e4a65bb
  have hBridge2 : q11EdgeS005G023082F02AtanP5 = N3.frac (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_70c8ebaa6dbc89a7
  have hBridge3 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26538463601 : Int) * (26538463601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (704290050301601887201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F02AtanDown ^ 2) = (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanDown) := pow_two q11EdgeS005G023082F02AtanDown
  have hBridge10 : (q11EdgeS005G023082F02AtanDown ^ 2) = N3.frac (704290050301601887201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173283721003619471086045182935973073237134042211708382028794208955087361162304567187163687533479727836001 : Int) * (704290050301601887201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F02AtanP5 * (q11EdgeS005G023082F02AtanDown ^ 2)) = N3.frac (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F02AtanP5 * (q11EdgeS005G023082F02AtanDown ^ 2)) = q11EdgeS005G023082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F02AtanDown ^ 2) 5 q11EdgeS005G023082F02AtanP5 q11EdgeS005G023082F02AtanP6 q11EdgeS005G023082F02AtanP5_exact hBridge19
def q11EdgeS005G023082F02AtanSeries : QI := ⟨((70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963 : Rat) / (3465 * 2 ^ 507)), ((70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS005G023082F02AtanShifted : QI := ⟨((40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619 : Rat) / (330448150634765625 * 2 ^ 507)), ((40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS005G023082F02AtanPositive : QI := ⟨((176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187 : Rat) / (330448150634765625 * 2 ^ 507)), ((176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS005G023082F02AtanValue : QI := ⟨((1404716181155 : Rat) / 1099511627776), ((1404716181157 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_456b498f2f007b39 : q11EdgeS005G023082F02AtanSeries.lo = N3.frac (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bbf00b84620cc25 : q11EdgeS005G023082F02AtanSeries.hi = N3.frac (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanSeries_exact : atser q11EdgeS005G023082F02AtanRatio = q11EdgeS005G023082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082F02AtanRatio q11EdgeS005G023082F02AtanDown q11EdgeS005G023082F02AtanUp q11EdgeS005G023082F02AtanH0 q11EdgeS005G023082F02AtanP6 q11EdgeS005G023082F02AtanSeries
    q11EdgeS005G023082F02AtanDown_exact q11EdgeS005G023082F02AtanUp_exact q11EdgeS005G023082F02AtanH0_exact q11EdgeS005G023082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F02AtanDown = N3.frac (26538463601) (549755813888) := by simp only [q11EdgeS005G023082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F02AtanUp = N3.frac (53076927203) (1099511627776) := by simp only [q11EdgeS005G023082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F02AtanH0 = N3.frac (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_610f049a4b132914
  have hBridge7 : q11EdgeS005G023082F02AtanP6 = N3.frac (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df9f19658e4a65bb
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (26538463601 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26538463601 : Int) * (8731011144077722975436765820742787301163943761005707334190984083380482791666083354016424411820854105431750830814513471397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (231707621447032017898590026810943351575224346435061007241686173879163291600437219236796876409275570809731935813272474943193439120597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanH0) = N3.frac (231707621447032017898590026810943351575224346435061007241686173879163291600437219236796876409275570809731935813272474943193439120597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26538463601 : Int) * (122042000582087904748067510423456302777879557285625620288131418862843531890681824115850003177128882534199298875863753428923201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3238807190240960672738944700463583187884791818986569884529622791796057882439142300370769316491969204819652730896830437808717310362906801 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) = N3.frac (3238807190240960672738944700463583187884791818986569884529622791796057882439142300370769316491969204819652730896830437808717310362906801) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3238807190240960672738944700463583187884791818986569884529622791796057882439142300370769316491969204819652730896830437808717310362906801 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (249139014633920051749149592343352552914214755306659221886894060907389067879934023105443793576305323447665594684371572139132100797146677 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) / (13 : Rat)) = N3.frac (249139014633920051749149592343352552914214755306659221886894060907389067879934023105443793576305323447665594684371572139132100797146677) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((231707621447032017898590026810943351575224346435061007241686173879163291600437219236796876409275570809731935813272474943193439120597 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (249139014633920051749149592343352552914214755306659221886894060907389067879934023105443793576305323447665594684371572139132100797146677 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanH0) - ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) / (13 : Rat))) = N3.frac (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((231707621447032017898590026810943351575224346435061007241686173879163291600437219236796876409275570809731935813272474943193439120597 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (249139014633920051749149592343352552914214755306659221886894060907389067879934023105443793576305323447665594684371572139132100797146677 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (70029331542202353738365671282331613230974765028582178260423479209207984488405388863282395568302634291069013415367069296992047051457135379177576902439412573 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanH0) + ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) / (13 : Rat))) = N3.frac (70029331542202353738365671282331613230974765028582178260423479209207984488405388863282395568302634291069013415367069296992047051457135379177576902439412573) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((53076927203 : Int) * 549755813888 - (26538463601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082F02AtanUp - q11EdgeS005G023082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((70029331542202353738365671282331613230974765028582178260423479209207984488405388863282395568302634291069013415367069296992047051457135379177576902439412573 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanH0) + ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F02AtanUp - q11EdgeS005G023082F02AtanDown)) = N3.frac (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082F02AtanSeries.lo = N3.frac (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_456b498f2f007b39
  have hBridge52 : q11EdgeS005G023082F02AtanSeries.hi = N3.frac (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bbf00b84620cc25
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanH0) - ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) / (13 : Rat))) = q11EdgeS005G023082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanH0) + ((q11EdgeS005G023082F02AtanDown * q11EdgeS005G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F02AtanUp - q11EdgeS005G023082F02AtanDown)) = q11EdgeS005G023082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ddf64663e1f7e3a7 : q11EdgeS005G023082F02AtanShifted.lo = N3.frac (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e855036576ef56f : q11EdgeS005G023082F02AtanShifted.hi = N3.frac (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanShifted_exact : atanS q11EdgeS005G023082F02AtanReduced = q11EdgeS005G023082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082F02AtanReduced q11EdgeS005G023082F02AtanRatio q11EdgeS005G023082F02AtanIndex q11EdgeS005G023082F02AtanSeries q11EdgeS005G023082F02AtanShifted
    q11EdgeS005G023082F02AtanIndex_exact q11EdgeS005G023082F02AtanRatio_exact q11EdgeS005G023082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F02AtanSeries.lo = N3.frac (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_456b498f2f007b39
  have hBridge9 : q11EdgeS005G023082F02AtanSeries.hi = N3.frac (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bbf00b84620cc25
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (70029331542202352011832299869265654609368090089148986564915224934059576812229546775076155160359854170343523931571177804669475888762140454992118378212940963 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G023082F02AtanSeries.lo) = N3.frac (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (70029331543522771063419981961254615477219066938911632919155672206977391088149274736696761763824712006781293649750467773107241625228220246820244615889888093 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G023082F02AtanSeries.hi) = N3.frac (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082F02AtanShifted.lo = N3.frac (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddf64663e1f7e3a7
  have hBridge21 : q11EdgeS005G023082F02AtanShifted.hi = N3.frac (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e855036576ef56f
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G023082F02AtanSeries.lo) = q11EdgeS005G023082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G023082F02AtanSeries.hi) = q11EdgeS005G023082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6213d77eb93b3fd7 : q11EdgeS005G023082F02AtanPositive.lo = N3.frac (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e9667fa210db588 : q11EdgeS005G023082F02AtanPositive.hi = N3.frac (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F02AtanPositive_exact : atanP q11EdgeS005G023082F02AtanMagnitude = q11EdgeS005G023082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082F02AtanMagnitude q11EdgeS005G023082F02AtanReduced q11EdgeS005G023082F02AtanShifted q11EdgeS005G023082F02AtanPositive
    q11EdgeS005G023082F02AtanReduced_exact q11EdgeS005G023082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F02AtanMagnitude = N3.frac (88470822032588295305341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 26710827964350000000000 < (88470822032588295305341 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G023082F02AtanShifted.lo = N3.frac (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddf64663e1f7e3a7
  have hBridge24 : q11EdgeS005G023082F02AtanShifted.hi = N3.frac (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e855036576ef56f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (40597232242538716184833932892241968121336061495344122004707415107411803445887635531294833647352579232824473352122854739904909239176972188015918161127890698425780855341773 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F02AtanShifted.hi) = N3.frac (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (40597232242412791210917754141553686627936682085703180393777668724370435489079260483918525098785030447271358878696411640692559513381742211627354784422395883643254406413619 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F02AtanShifted.lo) = N3.frac (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082F02AtanPositive.lo = N3.frac (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6213d77eb93b3fd7
  have hBridge46 : q11EdgeS005G023082F02AtanPositive.hi = N3.frac (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e9667fa210db588
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F02AtanShifted.hi) = q11EdgeS005G023082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F02AtanShifted.lo) = q11EdgeS005G023082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082F02AtanValue_exact : atanI q11EdgeS005G023082F02AtanArgument = q11EdgeS005G023082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082F02AtanArgument q11EdgeS005G023082F02AtanMagnitude q11EdgeS005G023082F02AtanPositive q11EdgeS005G023082F02AtanValue
    q11EdgeS005G023082F02AtanMagnitude_exact q11EdgeS005G023082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F02AtanArgument = N3.frac (88470822032588295305341) (26710827964350000000000) := by simp only [q11EdgeS005G023082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (26710827964350000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 26710827964350000000000 ≤ (88470822032588295305341 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G023082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F02AtanPositive.lo = N3.frac (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6213d77eb93b3fd7
  have hBridge10 : q11EdgeS005G023082F02AtanPositive.hi = N3.frac (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e9667fa210db588
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1404716181155 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1204087856026872471317811896855296098313779288946391537465126918680108729015333433447293180427376384588678471639224635989918816234854310649713794011857843233146758234112 rfl
  have hInt13 : (176888616788978870672634597642852293230540373431150080199016502473273078185203688580489702369961567321850602012189918457306527955269129969878310466976591574556161374715187 : Int) * 1099511627776 < ((1404716181155 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 137251703847588014974918788438931215894248045534530408945440202554624378631118911350128523102644619520291965577457401902668989801092939719254868091940142156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS005G023082F02AtanPositive.lo) = N3.frac (1404716181155) 1099511627776 := root129_rdn_cert (1404716181155 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1404716181157 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1204269961808789131417681933909799070426452723041695531112384975177439773600247078533098250501640619823663695238123595318975133322510501751397339061349402919519310053375 rfl
  have hInt17 : (176888616789104795647243055352058649161170935842469954369909057980431830144426590275232533355329787331321595567031721536043280901309843078960168386768725359488210733073101 : Int) * 1099511627776 ≤ (1404716181157 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137251521741806098314818918401876712922135372100435104951792944498127047586533997705042718032570355285056980353858502943339933484005283528153184546890650597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS005G023082F02AtanPositive.hi) = N3.frac (1404716181157) 1099511627776 := root129_rup_cert (1404716181157 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G023082F02AtanValue.lo = N3.frac (1404716181155) (1099511627776) := by simp only [q11EdgeS005G023082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G023082F02AtanValue.hi = N3.frac (1404716181157) (1099511627776) := by simp only [q11EdgeS005G023082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1404716181155 : Int) * 1099511627776 = (1404716181155 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G023082F02AtanPositive.lo) = q11EdgeS005G023082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1404716181157 : Int) * 1099511627776 = (1404716181157 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G023082F02AtanPositive.hi) = q11EdgeS005G023082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G023082F02 : EV := ⟨⟨((1327968966941 : Rat) / 1099511627776), ((663984483473 : Rat) / 549755813888)⟩, ⟨((2317778339709 : Rat) / 2199023255552), ((2317778339711 : Rat) / 2199023255552)⟩, ⟨((1404716181155 : Rat) / 1099511627776), ((1404716181157 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G023082F02AtU_exact : edge q11EdgeS005G023082F02U q11EdgeS005G023082Y = q11EdgeS005G023082F02 := by
  refine q11Edge082_exact q11EdgeS005G023082F02U q11EdgeS005G023082Y q11EdgeS005G023082F02LogArgument q11EdgeS005G023082F02AtanArgument q11EdgeS005G023082F02LogValue q11EdgeS005G023082F02AtanValue q11EdgeS005G023082F02
    q11EdgeS005G023082F02LogArgument_exact q11EdgeS005G023082F02AtanArgument_exact q11EdgeS005G023082F02LogValue_exact q11EdgeS005G023082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F02U = N3.frac (88470822032588295305341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 32210325147922502045000 ≤ (88470822032588295305341 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G023082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082F02LogValue.lo = N3.frac (2317778339709) (1099511627776) := by simp only [q11EdgeS005G023082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082F02LogValue.hi = N3.frac (2317778339711) (1099511627776) := by simp only [q11EdgeS005G023082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2317778339709 : Int) * (2199023255552 : Int) = (2317778339709 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) = N3.frac (2317778339709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2317778339711 : Int) * (2199023255552 : Int) = (2317778339711 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) = N3.frac (2317778339711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082F02AtanValue.lo = N3.frac (1404716181155) (1099511627776) := by simp only [q11EdgeS005G023082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082F02AtanValue.hi = N3.frac (1404716181157) (1099511627776) := by simp only [q11EdgeS005G023082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2317778339709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (118755084157 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) - (1 : Rat)) = N3.frac (118755084157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (88470822032588295305341 : Int) * (118755084157 : Int) * (70831254069172996416393277603840000 : Int) = (10506359915918992805518938466582537 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) - (1 : Rat))) = N3.frac (10506359915918992805518938466582537) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (1404716181155 : Int) * (55336917241541403450307248128 : Int) = (58626769146202991377850390625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.lo) = N3.frac (58626769146202991377850390625) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10506359915918992805518938466582537 : Int) * 55336917241541403450307248128 + (58626769146202991377850390625 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (85548624423058821769167438466582537 : Int) * 70831254069172996416393277603840000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.lo)) = N3.frac (85548624423058821769167438466582537) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2317778339711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (118755084159 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) - (1 : Rat)) = N3.frac (118755084159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (88470822032588295305341 : Int) * (118755084159 : Int) * (70831254069172996416393277603840000 : Int) = (10506359916095934449584115057193219 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) - (1 : Rat))) = N3.frac (10506359916095934449584115057193219) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (1404716181157 : Int) * (55336917241541403450307248128 : Int) = (58626769146286462715238984375 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.hi) = N3.frac (58626769146286462715238984375) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10506359916095934449584115057193219 : Int) * 55336917241541403450307248128 + (58626769146286462715238984375 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (85548624423342606725090015057193219 : Int) * 70831254069172996416393277603840000 * 55336917241541403450307248128 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.hi)) = N3.frac (85548624423342606725090015057193219) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt79 : (1327968966941 : Int) * 70831254069172996416393277603840000 ≤ (85548624423058821769167438466582537 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (85548624423058821769167438466582537 : Int) * 1099511627776 < ((1327968966941 : Int)+1) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.lo))) = N3.frac (1327968966941) 1099511627776 := root129_rdn_cert (1327968966941 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((1327968966946 : Int)-1) * 70831254069172996416393277603840000 < (85548624423342606725090015057193219 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (85548624423342606725090015057193219 : Int) * 1099511627776 ≤ (1327968966946 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.hi))) = N3.frac (1327968966946) 1099511627776 := root129_rup_cert (1327968966946 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082F02.g.lo = N3.frac (1327968966941) (1099511627776) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1327968966941 : Int) * 1099511627776 = (1327968966941 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.lo))) = q11EdgeS005G023082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082F02.g.hi = N3.frac (663984483473) (549755813888) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1327968966946 : Int) * 549755813888 = (663984483473 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F02AtanValue.hi))) = q11EdgeS005G023082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082F02.l.lo = N3.frac (2317778339709) (2199023255552) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2317778339709 : Int) * 2199023255552 = (2317778339709 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.lo) = q11EdgeS005G023082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082F02.l.hi = N3.frac (2317778339711) (2199023255552) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2317778339711 : Int) * 2199023255552 = (2317778339711 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F02LogValue.hi) = q11EdgeS005G023082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082F02.a.lo = N3.frac (1404716181155) (1099511627776) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1404716181155 : Int) * 1099511627776 = (1404716181155 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082F02AtanValue.lo = q11EdgeS005G023082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082F02.a.hi = N3.frac (1404716181157) (1099511627776) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1404716181157 : Int) * 1099511627776 = (1404716181157 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082F02AtanValue.hi = q11EdgeS005G023082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082F02_exact : edge (q11EdgeS005G023082X + frequencyEdge 2) q11EdgeS005G023082Y = q11EdgeS005G023082F02 := by
  rw [q11EdgeS005G023082F02U_exact]
  exact q11EdgeS005G023082F02AtU_exact

end Li2Lean.P0.Q11Data
end
