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

def q11EdgeS005G023082F00U : Rat := ((24050171736743291215341 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082F00LogArgument : Rat := ((1291879091107947781325097397434755100833746281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082F00AtanArgument : Rat := ((8016723912247763738447 : Rat) / 8903609321450000000000)
theorem q11EdgeS005G023082F00U_exact : q11EdgeS005G023082X + frequencyEdge 0 = q11EdgeS005G023082F00U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 2 + (1 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (24050171736743291215341 : Int) * 32210325147922502045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X + frequencyEdge 0) = N3.frac (24050171736743291215341) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082F00U = N3.frac (24050171736743291215341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (24050171736743291215341 : Int) * 32210325147922502045000 = (24050171736743291215341 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X + frequencyEdge 0) = q11EdgeS005G023082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082F00LogArgument_exact : q11EdgeS005G023082F00U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082F00LogArgument := by
  have hBridge1 : q11EdgeS005G023082F00U = N3.frac (24050171736743291215341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (24050171736743291215341 : Int) * (24050171736743291215341 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (578410760566845816454174897434755100833746281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00U * q11EdgeS005G023082F00U) = N3.frac (578410760566845816454174897434755100833746281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00U ^ 2) = (q11EdgeS005G023082F00U * q11EdgeS005G023082F00U) := pow_two q11EdgeS005G023082F00U
  have hBridge8 : (q11EdgeS005G023082F00U ^ 2) = N3.frac (578410760566845816454174897434755100833746281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((578410760566845816454174897434755100833746281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (1291879091107947781325097397434755100833746281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082F00U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082F00LogArgument = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1291879091107947781325097397434755100833746281 : Int) * 1037505046134888753246295861253029182025000000 = (1291879091107947781325097397434755100833746281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082F00U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082F00AtanArgument_exact : q11EdgeS005G023082F00U / q11EdgeS005G023082Y = q11EdgeS005G023082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G023082F00U = N3.frac (24050171736743291215341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (24050171736743291215341 : Int) * 6442065029584500409 * (8903609321450000000000 : Int) = (8016723912247763738447 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00U / q11EdgeS005G023082Y) = N3.frac (8016723912247763738447) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082F00AtanArgument = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8016723912247763738447 : Int) * 8903609321450000000000 = (8016723912247763738447 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F00U / q11EdgeS005G023082Y) = q11EdgeS005G023082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082F00LogK : Int := 0
def q11EdgeS005G023082F00LogDown : Rat := ((85568022515 : Rat) / 68719476736)
def q11EdgeS005G023082F00LogUp : Rat := ((1369088360241 : Rat) / 1099511627776)
def q11EdgeS005G023082F00LogY : Rat := ((16848545779 : Rat) / 154287499251)
theorem q11EdgeS005G023082F00LogK_exact : logRed q11EdgeS005G023082F00LogArgument = q11EdgeS005G023082F00LogK := by
  have hBridge1 : q11EdgeS005G023082F00LogArgument = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (24653336286288605121123528250560362870700121 : Int) * 1291879091107947781325097397434755100833746281 + (-30697807006297994417105164864609037702449190 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082F00LogArgument.num = (1291879091107947781325097397434755100833746281 : Int) ∧ q11EdgeS005G023082F00LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (24653336286288605121123528250560362870700121) (-30697807006297994417105164864609037702449190) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1291879091107947781325097397434755100833746281 := by decide +kernel
  have hInt6 : (1291879091107947781325097397434755100833746281 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1291879091107947781325097397434755100833746281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1291879091107947781325097397434755100833746281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (1291879091107947781325097397434755100833746281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F00LogArgument / pow2z (0 : Int)) = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1291879091107947781325097397434755100833746281 : Int) * 3 ≤ (4 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082F00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1037505046134888753246295861253029182025000000 ≤ (1291879091107947781325097397434755100833746281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082F00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082F00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1291879091107947781325097397434755100833746281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082F00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082F00LogDown_exact : rdn (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK) = q11EdgeS005G023082F00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogArgument = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1291879091107947781325097397434755100833746281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (1291879091107947781325097397434755100833746281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK) = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : (1369088360240 : Int) * 1037505046134888753246295861253029182025000000 ≤ (1291879091107947781325097397434755100833746281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1291879091107947781325097397434755100833746281 : Int) * 1099511627776 < ((1369088360240 : Int)+1) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK)) = N3.frac (1369088360240) 1099511627776 := root129_rdn_cert (1369088360240 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F00LogDown = N3.frac (85568022515) (68719476736) := by simp only [q11EdgeS005G023082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369088360240 : Int) * 68719476736 = (85568022515 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK)) = q11EdgeS005G023082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F00LogUp_exact : rup (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK) = q11EdgeS005G023082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogArgument = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1291879091107947781325097397434755100833746281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (1291879091107947781325097397434755100833746281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK) = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : ((1369088360241 : Int)-1) * 1037505046134888753246295861253029182025000000 < (1291879091107947781325097397434755100833746281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1291879091107947781325097397434755100833746281 : Int) * 1099511627776 ≤ (1369088360241 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK)) = N3.frac (1369088360241) 1099511627776 := root129_rup_cert (1369088360241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F00LogUp = N3.frac (1369088360241) (1099511627776) := by simp only [q11EdgeS005G023082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1369088360241 : Int) * 1099511627776 = (1369088360241 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082F00LogArgument / pow2z q11EdgeS005G023082F00LogK)) = q11EdgeS005G023082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F00LogY_exact : logCoordinate q11EdgeS005G023082F00LogDown = q11EdgeS005G023082F00LogY := by
  have hBridge1 : q11EdgeS005G023082F00LogDown = N3.frac (85568022515) (68719476736) := by simp only [q11EdgeS005G023082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((85568022515 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (16848545779 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082F00LogDown - (1 : Rat)) = N3.frac (16848545779) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((85568022515 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (154287499251 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F00LogDown + (1 : Rat)) = N3.frac (154287499251) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16848545779 : Int) * 68719476736 * (154287499251 : Int) = (16848545779 : Int) * 68719476736 * (154287499251 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082F00LogDown - (1 : Rat)) / (q11EdgeS005G023082F00LogDown + (1 : Rat))) = N3.frac (16848545779) (154287499251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082F00LogDown = ((q11EdgeS005G023082F00LogDown - (1 : Rat)) / (q11EdgeS005G023082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082F00LogDown = N3.frac (16848545779) (154287499251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16848545779 : Int) * 154287499251 = (16848545779 : Int) * 154287499251 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082F00LogDown = q11EdgeS005G023082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082F00LogH0 : Rat := ((984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324 : Rat) / 980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795)
def q11EdgeS005G023082F00LogH1 : Rat := ((13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569 : Rat) / 41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795)
def q11EdgeS005G023082F00LogH2 : Rat := ((349198119609702302063231996166146501418719521493670154220284477293344 : Rat) / 1731107006470542029361824676124073571961620501793720860130499592651795)
def q11EdgeS005G023082F00LogH3 : Rat := ((2097214688527316190354918900176488204705154317 : Rat) / 14544286805649196929176116399108911630551131359)
def q11EdgeS005G023082F00LogH4 : Rat := ((9792808078896448504540 : Rat) / 87283652225466860390337)
def q11EdgeS005G023082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F00LogP1 : Rat := ((283873494867058716841 : Rat) / 23804632425127325561001)
def q11EdgeS005G023082F00LogP2 : Rat := ((80584161088038011657413443357961417019281 : Rat) / 566660524895423256980887651913334219372122001)
def q11EdgeS005G023082F00LogP3 : Rat := ((22875707438991391284705365990505500049431823320137882816411321 : Rat) / 13489145504965262566455776697070703158142497416574448260757139683001)
def q11EdgeS005G023082F00LogP4 : Rat := ((6493807018262859618792455022835552269724364262491640155927015263417597162725756961 : Rat) / 321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001)
def q11EdgeS005G023082F00LogP5 : Rat := ((1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201 : Rat) / 7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001)
def q11EdgeS005G023082F00LogP6 : Rat := ((523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041 : Rat) / 181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001)
theorem q11EdgeS005G023082F00LogH6_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 6 0 = q11EdgeS005G023082F00LogH6 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082F00LogH5_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 5 1 = q11EdgeS005G023082F00LogH5 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (283873494867058716841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23804632425127325561001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH6)) = q11EdgeS005G023082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 5 0 q11EdgeS005G023082F00LogH6 q11EdgeS005G023082F00LogH5 q11EdgeS005G023082F00LogH6_exact hBridge32
theorem q11EdgeS005G023082F00LogH4_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 4 2 = q11EdgeS005G023082F00LogH4 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH4 = N3.frac (9792808078896448504540) (87283652225466860390337) := by simp only [q11EdgeS005G023082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (261850956676400581171011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (283873494867058716841 : Int) * (1 : Int) * (261850956676400581171011 : Int) = (283873494867058716841 : Int) * 23804632425127325561001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH5) = N3.frac (283873494867058716841) (261850956676400581171011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (261850956676400581171011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87283652225466860390337 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 261850956676400581171011 + (283873494867058716841 : Int) * 9) * (87283652225466860390337 : Int) = (9792808078896448504540 : Int) * 9 * 261850956676400581171011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH5)) = N3.frac (9792808078896448504540) (87283652225466860390337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87283652225466860390337 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87283652225466860390337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9792808078896448504540 : Int) * 87283652225466860390337 = (9792808078896448504540 : Int) * 87283652225466860390337 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH5)) = q11EdgeS005G023082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 4 1 q11EdgeS005G023082F00LogH5 q11EdgeS005G023082F00LogH4 q11EdgeS005G023082F00LogH5_exact hBridge32
theorem q11EdgeS005G023082F00LogH3_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 3 3 = q11EdgeS005G023082F00LogH3 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH3 = N3.frac (2097214688527316190354918900176488204705154317) (14544286805649196929176116399108911630551131359) := by simp only [q11EdgeS005G023082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F00LogH4 = N3.frac (9792808078896448504540) (87283652225466860390337) := by simp only [q11EdgeS005G023082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87283652225466860390337 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2077755257949885275596588057015558804364447337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (283873494867058716841 : Int) * (9792808078896448504540 : Int) * (2077755257949885275596588057015558804364447337 : Int) = (2779918653918702108332977594418485762958140 : Int) * 23804632425127325561001 * 87283652225466860390337 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH4) = N3.frac (2779918653918702108332977594418485762958140) (2077755257949885275596588057015558804364447337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2077755257949885275596588057015558804364447337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14544286805649196929176116399108911630551131359 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2077755257949885275596588057015558804364447337 + (2779918653918702108332977594418485762958140 : Int) * 7) * (14544286805649196929176116399108911630551131359 : Int) = (2097214688527316190354918900176488204705154317 : Int) * 7 * 2077755257949885275596588057015558804364447337 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH4)) = N3.frac (2097214688527316190354918900176488204705154317) (14544286805649196929176116399108911630551131359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14544286805649196929176116399108911630551131359 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14544286805649196929176116399108911630551131359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2097214688527316190354918900176488204705154317 : Int) * 14544286805649196929176116399108911630551131359 = (2097214688527316190354918900176488204705154317 : Int) * 14544286805649196929176116399108911630551131359 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH4)) = q11EdgeS005G023082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 3 2 q11EdgeS005G023082F00LogH4 q11EdgeS005G023082F00LogH3 q11EdgeS005G023082F00LogH4_exact hBridge32
theorem q11EdgeS005G023082F00LogH2_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 2 4 = q11EdgeS005G023082F00LogH2 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH2 = N3.frac (349198119609702302063231996166146501418719521493670154220284477293344) (1731107006470542029361824676124073571961620501793720860130499592651795) := by simp only [q11EdgeS005G023082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F00LogH3 = N3.frac (2097214688527316190354918900176488204705154317) (14544286805649196929176116399108911630551131359) := by simp only [q11EdgeS005G023082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14544286805649196929176116399108911630551131359 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (346221401294108405872364935224814714392324100358744172026099918530359 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (283873494867058716841 : Int) * (2097214688527316190354918900176488204705154317 : Int) * (346221401294108405872364935224814714392324100358744172026099918530359 : Int) = (595343663118779238173412188266357405279084226985196438836911752597 : Int) * 23804632425127325561001 * 14544286805649196929176116399108911630551131359 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH3) = N3.frac (595343663118779238173412188266357405279084226985196438836911752597) (346221401294108405872364935224814714392324100358744172026099918530359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (346221401294108405872364935224814714392324100358744172026099918530359 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1731107006470542029361824676124073571961620501793720860130499592651795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 346221401294108405872364935224814714392324100358744172026099918530359 + (595343663118779238173412188266357405279084226985196438836911752597 : Int) * 5) * (1731107006470542029361824676124073571961620501793720860130499592651795 : Int) = (349198119609702302063231996166146501418719521493670154220284477293344 : Int) * 5 * 346221401294108405872364935224814714392324100358744172026099918530359 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH3)) = N3.frac (349198119609702302063231996166146501418719521493670154220284477293344) (1731107006470542029361824676124073571961620501793720860130499592651795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1731107006470542029361824676124073571961620501793720860130499592651795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1731107006470542029361824676124073571961620501793720860130499592651795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (349198119609702302063231996166146501418719521493670154220284477293344 : Int) * 1731107006470542029361824676124073571961620501793720860130499592651795 = (349198119609702302063231996166146501418719521493670154220284477293344 : Int) * 1731107006470542029361824676124073571961620501793720860130499592651795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH3)) = q11EdgeS005G023082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 2 3 q11EdgeS005G023082F00LogH3 q11EdgeS005G023082F00LogH2 q11EdgeS005G023082F00LogH3_exact hBridge32
theorem q11EdgeS005G023082F00LogH1_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 1 5 = q11EdgeS005G023082F00LogH1 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH1 = N3.frac (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569) (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795) := by simp only [q11EdgeS005G023082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F00LogH2 = N3.frac (349198119609702302063231996166146501418719521493670154220284477293344) (1731107006470542029361824676124073571961620501793720860130499592651795) := by simp only [q11EdgeS005G023082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1731107006470542029361824676124073571961620501793720860130499592651795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (283873494867058716841 : Int) * (349198119609702302063231996166146501418719521493670154220284477293344 : Int) * (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) = (99128090614611382298611593445228333314721884536152579925610163865163663959893249390006304 : Int) * 23804632425127325561001 * 1731107006470542029361824676124073571961620501793720860130499592651795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH2) = N3.frac (99128090614611382298611593445228333314721884536152579925610163865163663959893249390006304) (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 + (99128090614611382298611593445228333314721884536152579925610163865163663959893249390006304 : Int) * 3) * (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) = (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569 : Int) * 3 * 41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH2)) = N3.frac (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569) (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569 : Int) * 41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 = (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569 : Int) * 41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH2)) = q11EdgeS005G023082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 1 4 q11EdgeS005G023082F00LogH2 q11EdgeS005G023082F00LogH1 q11EdgeS005G023082F00LogH2_exact hBridge32
theorem q11EdgeS005G023082F00LogH0_exact : hsum (q11EdgeS005G023082F00LogY ^ 2) 0 6 = q11EdgeS005G023082F00LogH0 := by
  have hBridge1 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge8 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F00LogH0 = N3.frac (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324) (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795) := by simp only [q11EdgeS005G023082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F00LogH1 = N3.frac (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569) (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795) := by simp only [q11EdgeS005G023082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (283873494867058716841 : Int) * (13835250083145865972373084007877657805015943567994482420890053153859671366012448841264888569 : Int) * (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) = (3927460793462381669500047939511325221242546138483032901151801142256725277087558501258818848741981660023988690529 : Int) * 23804632425127325561001 * 41208365977593763770223417243297288415103665050374989522893328969983523106157666775624646795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH1) = N3.frac (3927460793462381669500047939511325221242546138483032901151801142256725277087558501258818848741981660023988690529) (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 + (3927460793462381669500047939511325221242546138483032901151801142256725277087558501258818848741981660023988690529 : Int) * 1) * (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) = (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324 : Int) * 1 * 980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH1)) = N3.frac (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324) (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324 : Int) * 980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 = (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324 : Int) * 980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F00LogY ^ 2) * q11EdgeS005G023082F00LogH1)) = q11EdgeS005G023082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 0 5 q11EdgeS005G023082F00LogH1 q11EdgeS005G023082F00LogH0 q11EdgeS005G023082F00LogH1_exact hBridge32
theorem q11EdgeS005G023082F00LogP0_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F00LogP0 := by
  have hBridge1 : q11EdgeS005G023082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082F00LogP1_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F00LogP1 := by
  have hBridge1 : q11EdgeS005G023082F00LogP1 = N3.frac (283873494867058716841) (23804632425127325561001) := by simp only [q11EdgeS005G023082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge10 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (283873494867058716841 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 1 * 23804632425127325561001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogP0 * (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (283873494867058716841 : Int) * 23804632425127325561001 = (283873494867058716841 : Int) * 23804632425127325561001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F00LogP0 * (q11EdgeS005G023082F00LogY ^ 2)) = q11EdgeS005G023082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 0 q11EdgeS005G023082F00LogP0 q11EdgeS005G023082F00LogP1 q11EdgeS005G023082F00LogP0_exact hBridge19
theorem q11EdgeS005G023082F00LogP2_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F00LogP2 := by
  have hBridge1 : q11EdgeS005G023082F00LogP2 = N3.frac (80584161088038011657413443357961417019281) (566660524895423256980887651913334219372122001) := by simp only [q11EdgeS005G023082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F00LogP1 = N3.frac (283873494867058716841) (23804632425127325561001) := by simp only [q11EdgeS005G023082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge10 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge9.trans hBridge8
  have hInt11 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (566660524895423256980887651913334219372122001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (283873494867058716841 : Int) * (283873494867058716841 : Int) * (566660524895423256980887651913334219372122001 : Int) = (80584161088038011657413443357961417019281 : Int) * 23804632425127325561001 * 23804632425127325561001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogP1 * (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (80584161088038011657413443357961417019281) (566660524895423256980887651913334219372122001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566660524895423256980887651913334219372122001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (566660524895423256980887651913334219372122001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80584161088038011657413443357961417019281 : Int) * 566660524895423256980887651913334219372122001 = (80584161088038011657413443357961417019281 : Int) * 566660524895423256980887651913334219372122001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F00LogP1 * (q11EdgeS005G023082F00LogY ^ 2)) = q11EdgeS005G023082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 1 q11EdgeS005G023082F00LogP1 q11EdgeS005G023082F00LogP2 q11EdgeS005G023082F00LogP1_exact hBridge19
theorem q11EdgeS005G023082F00LogP3_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F00LogP3 := by
  have hBridge1 : q11EdgeS005G023082F00LogP3 = N3.frac (22875707438991391284705365990505500049431823320137882816411321) (13489145504965262566455776697070703158142497416574448260757139683001) := by simp only [q11EdgeS005G023082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F00LogP2 = N3.frac (80584161088038011657413443357961417019281) (566660524895423256980887651913334219372122001) := by simp only [q11EdgeS005G023082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge10 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge9.trans hBridge8
  have hInt11 : (566660524895423256980887651913334219372122001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13489145504965262566455776697070703158142497416574448260757139683001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80584161088038011657413443357961417019281 : Int) * (283873494867058716841 : Int) * (13489145504965262566455776697070703158142497416574448260757139683001 : Int) = (22875707438991391284705365990505500049431823320137882816411321 : Int) * 566660524895423256980887651913334219372122001 * 23804632425127325561001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogP2 * (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (22875707438991391284705365990505500049431823320137882816411321) (13489145504965262566455776697070703158142497416574448260757139683001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13489145504965262566455776697070703158142497416574448260757139683001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13489145504965262566455776697070703158142497416574448260757139683001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22875707438991391284705365990505500049431823320137882816411321 : Int) * 13489145504965262566455776697070703158142497416574448260757139683001 = (22875707438991391284705365990505500049431823320137882816411321 : Int) * 13489145504965262566455776697070703158142497416574448260757139683001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F00LogP2 * (q11EdgeS005G023082F00LogY ^ 2)) = q11EdgeS005G023082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 2 q11EdgeS005G023082F00LogP2 q11EdgeS005G023082F00LogP3 q11EdgeS005G023082F00LogP2_exact hBridge19
theorem q11EdgeS005G023082F00LogP4_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F00LogP4 := by
  have hBridge1 : q11EdgeS005G023082F00LogP4 = N3.frac (6493807018262859618792455022835552269724364262491640155927015263417597162725756961) (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001) := by simp only [q11EdgeS005G023082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F00LogP3 = N3.frac (22875707438991391284705365990505500049431823320137882816411321) (13489145504965262566455776697070703158142497416574448260757139683001) := by simp only [q11EdgeS005G023082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge10 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge9.trans hBridge8
  have hInt11 : (13489145504965262566455776697070703158142497416574448260757139683001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22875707438991391284705365990505500049431823320137882816411321 : Int) * (283873494867058716841 : Int) * (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 : Int) = (6493807018262859618792455022835552269724364262491640155927015263417597162725756961 : Int) * 13489145504965262566455776697070703158142497416574448260757139683001 * 23804632425127325561001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogP3 * (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (6493807018262859618792455022835552269724364262491640155927015263417597162725756961) (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6493807018262859618792455022835552269724364262491640155927015263417597162725756961 : Int) * 321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 = (6493807018262859618792455022835552269724364262491640155927015263417597162725756961 : Int) * 321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F00LogP3 * (q11EdgeS005G023082F00LogY ^ 2)) = q11EdgeS005G023082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 3 q11EdgeS005G023082F00LogP3 q11EdgeS005G023082F00LogP4 q11EdgeS005G023082F00LogP3_exact hBridge19
theorem q11EdgeS005G023082F00LogP5_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F00LogP5 := by
  have hBridge1 : q11EdgeS005G023082F00LogP5 = N3.frac (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201) (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001) := by simp only [q11EdgeS005G023082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F00LogP4 = N3.frac (6493807018262859618792455022835552269724364262491640155927015263417597162725756961) (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001) := by simp only [q11EdgeS005G023082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge10 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge9.trans hBridge8
  have hInt11 : (321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6493807018262859618792455022835552269724364262491640155927015263417597162725756961 : Int) * (283873494867058716841 : Int) * (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 : Int) = (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201 : Int) * 321104150474756600806935718778939909728080506886038879399168797168702777450579221628244001 * 23804632425127325561001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogP4 * (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201) (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201 : Int) * 7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 = (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201 : Int) * 7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F00LogP4 * (q11EdgeS005G023082F00LogY ^ 2)) = q11EdgeS005G023082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 4 q11EdgeS005G023082F00LogP4 q11EdgeS005G023082F00LogP5 q11EdgeS005G023082F00LogP4_exact hBridge19
theorem q11EdgeS005G023082F00LogP6_exact : (q11EdgeS005G023082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F00LogP6 := by
  have hBridge1 : q11EdgeS005G023082F00LogP6 = N3.frac (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041) (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001) := by simp only [q11EdgeS005G023082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F00LogP5 = N3.frac (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201) (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001) := by simp only [q11EdgeS005G023082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge10 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge9.trans hBridge8
  have hInt11 : (7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1843419693266511751086197582087678472218285004465027447044185450905270702813330596566328838585083680201 : Int) * (283873494867058716841 : Int) * (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 : Int) = (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041 : Int) * 7643766272234354889650511080822505281924911861940033036258275411024546880200216435781280293962542505093837805001 * 23804632425127325561001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F00LogP5 * (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041) (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041 : Int) * 181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 = (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041 : Int) * 181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F00LogP5 * (q11EdgeS005G023082F00LogY ^ 2)) = q11EdgeS005G023082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00LogY ^ 2) 5 q11EdgeS005G023082F00LogP5 q11EdgeS005G023082F00LogP6 q11EdgeS005G023082F00LogP5_exact hBridge19
def q11EdgeS005G023082F00LogPositive : QI := ⟨((120549894883 : Rat) / 549755813888), ((241099789769 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F00LogPositive_exact : logPos q11EdgeS005G023082F00LogArgument q11EdgeS005G023082F00LogK = q11EdgeS005G023082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082F00LogArgument q11EdgeS005G023082F00LogK q11EdgeS005G023082F00LogDown q11EdgeS005G023082F00LogUp q11EdgeS005G023082F00LogY q11EdgeS005G023082F00LogH0 q11EdgeS005G023082F00LogP6 q11EdgeS005G023082F00LogPositive
    q11EdgeS005G023082F00LogDown_exact q11EdgeS005G023082F00LogUp_exact q11EdgeS005G023082F00LogY_exact q11EdgeS005G023082F00LogH0_exact q11EdgeS005G023082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F00LogDown = N3.frac (85568022515) (68719476736) := by simp only [q11EdgeS005G023082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F00LogUp = N3.frac (1369088360241) (1099511627776) := by simp only [q11EdgeS005G023082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F00LogY = N3.frac (16848545779) (154287499251) := by simp only [q11EdgeS005G023082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082F00LogH0 = N3.frac (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324) (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795) := by simp only [q11EdgeS005G023082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F00LogP6 = N3.frac (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041) (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001) := by simp only [q11EdgeS005G023082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (85568022515 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (154287499251 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 154287499251 ≤ (16848545779 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G023082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16848545779 : Int) * (984877465730204592507982303311732836401606235087453939220963812223740241569448667759856456573934936480399840332324 : Int) * (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) = (16593753068060855739906780260269594001929980281002803763518292386754047250687374686542502887054668275457473846063451487460396 : Int) * 154287499251 * 980950004936742210838482255372221511180363688948970906319812011081483516292361109258597637725192954820375851641795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0) = N3.frac (16593753068060855739906780260269594001929980281002803763518292386754047250687374686542502887054668275457473846063451487460396) (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (16593753068060855739906780260269594001929980281002803763518292386754047250687374686542502887054668275457473846063451487460396 : Int) * (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) = (33187506136121711479813560520539188003859960562005607527036584773508094501374749373085005774109336550914947692126902974920792 : Int) * 1 * 151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) = N3.frac (33187506136121711479813560520539188003859960562005607527036584773508094501374749373085005774109336550914947692126902974920792) (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (28073697668504913472356771466376644556055321578027974548391255328950752783439051106878006550004481281580657513456946956977584500559223157781365251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16848545779 : Int) * (523297990834326077815988689534427565767925756983458405027411550226422172715420803649464845970435843910672958051689056965041 : Int) * (28073697668504913472356771466376644556055321578027974548391255328950752783439051106878006550004481281580657513456946956977584500559223157781365251 : Int) = (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * 154287499251 * 181957046454124548433904614718439283676035615661532208888463937690417189425984126950920311990561743255360305998359012556094854768366001 := by decide +kernel
  have hBridge31 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) = N3.frac (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939) (28073697668504913472356771466376644556055321578027974548391255328950752783439051106878006550004481281580657513456946956977584500559223157781365251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (154287499251 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (16848545779 : Int) * (16848545779 : Int) * (23804632425127325561001 : Int) = (283873494867058716841 : Int) * 154287499251 * 154287499251 := by decide +kernel
  have hBridge36 : (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) = N3.frac (283873494867058716841) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G023082F00LogY ^ 2) = (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogY) := pow_two q11EdgeS005G023082F00LogY
  have hBridge38 : (q11EdgeS005G023082F00LogY ^ 2) = N3.frac (283873494867058716841) (23804632425127325561001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 23804632425127325561001 - (283873494867058716841 : Int) * 1) * (23804632425127325561001 : Int) = (23520758930260266844160 : Int) * 1 * 23804632425127325561001 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2)) = N3.frac (23520758930260266844160) (23804632425127325561001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28073697668504913472356771466376644556055321578027974548391255328950752783439051106878006550004481281580657513456946956977584500559223157781365251 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (23804632425127325561001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (27738914987190015520165863212817948233044090026359800910296972061540112894452979320619699727705194051692454962448577290089342233386915046002524160 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (23520758930260266844160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * 23804632425127325561001 * (27738914987190015520165863212817948233044090026359800910296972061540112894452979320619699727705194051692454962448577290089342233386915046002524160 : Int) = (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * 28073697668504913472356771466376644556055321578027974548391255328950752783439051106878006550004481281580657513456946956977584500559223157781365251 * (23520758930260266844160 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))) = N3.frac (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939) (27738914987190015520165863212817948233044090026359800910296972061540112894452979320619699727705194051692454962448577290089342233386915046002524160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (27738914987190015520165863212817948233044090026359800910296972061540112894452979320619699727705194051692454962448577290089342233386915046002524160 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * (13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 : Int) = (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * 1 * 27738914987190015520165863212817948233044090026359800910296972061540112894452979320619699727705194051692454962448577290089342233386915046002524160 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2)))) = N3.frac (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939) (13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G023082F00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082F00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G023082F00LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G023082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1369088360241 : Int) * 68719476736 - (85568022515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G023082F00LogUp - q11EdgeS005G023082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1369088360240 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (85568022515 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1369088360240 : Int) = (1 : Int) * 1099511627776 * (85568022515 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G023082F00LogUp - q11EdgeS005G023082F00LogDown) / q11EdgeS005G023082F00LogDown) = N3.frac (1) (1369088360240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((33187506136121711479813560520539188003859960562005607527036584773508094501374749373085005774109336550914947692126902974920792 : Int) * 13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 - (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * 151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545) * (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) = (234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113 : Int) * 151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 * 13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) = N3.frac (234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113) (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G023082F00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113 : Int) * 1 + (0 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) * (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) = (234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogK : Rat) * L2.lo)) = N3.frac (234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113) (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((33187506136121711479813560520539188003859960562005607527036584773508094501374749373085005774109336550914947692126902974920792 : Int) * 13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 + (8816810154630865326696201773767021038400430406409027882846667253863231792376412149536978726184071996711471720431229724548832091111939 : Int) * 151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545) * (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) = (234178599397954538884895782103278609616157643574441265276996363312822561868455256964489655538912601373681464681439198253577143326447173118957951719 : Int) * 151348323151946060157122415057718417132446450784621945686038786826195191719926510941757412195836077360679216049721933182795545 * 13869457493595007760082931606408974116522045013179900455148486030770056447226489660309849863852597025846227481224288645044671116693457523001262080 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) = N3.frac (234178599397954538884895782103278609616157643574441265276996363312822561868455256964489655538912601373681464681439198253577143326447173118957951719) (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1369088360240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((234178599397954538884895782103278609616157643574441265276996363312822561868455256964489655538912601373681464681439198253577143326447173118957951719 : Int) * 1369088360240 + (1 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) * (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) = (234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 * 1369088360240 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogUp - q11EdgeS005G023082F00LogDown) / q11EdgeS005G023082F00LogDown)) = N3.frac (234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303) (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G023082F00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303 : Int) * 1 + (0 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) * (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Int) = (234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogUp - q11EdgeS005G023082F00LogDown) / q11EdgeS005G023082F00LogDown)) + ((q11EdgeS005G023082F00LogK : Rat) * L2.hi)) = N3.frac (234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303) (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Nat) := by decide +kernel
  have hInt113 : (241099789766 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 ≤ (234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (234178599396596750121082628842967394542997522334527598994409373018864175111360319268463688067883906649849117593945631608630733948866652976926713113 : Int) * 1099511627776 < ((241099789766 : Int)+1) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogK : Rat) * L2.lo))) = N3.frac (241099789766) 1099511627776 := root129_rdn_cert (241099789766 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 : Nat) := by decide +kernel
  have hInt117 : ((241099789769 : Int)-1) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 < (234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (234178599398734582202786239663835676889127369839194157604905833068557071716302485745949096766134482469057513681008450128713712141943977985713347303 : Int) * 1099511627776 ≤ (241099789769 : Int) * 1067948227006815597526385733693491006972197466014852335046433424369294346436439703843858439516649970990159516054270225668439675985396229271097180160 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogUp - q11EdgeS005G023082F00LogDown) / q11EdgeS005G023082F00LogDown)) + ((q11EdgeS005G023082F00LogK : Rat) * L2.hi))) = N3.frac (241099789769) 1099511627776 := root129_rup_cert (241099789769 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G023082F00LogPositive.lo = N3.frac (120549894883) (549755813888) := by simp only [q11EdgeS005G023082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G023082F00LogPositive.hi = N3.frac (241099789769) (1099511627776) := by simp only [q11EdgeS005G023082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (241099789766 : Int) * 549755813888 = (120549894883 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogK : Rat) * L2.lo))) = q11EdgeS005G023082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (241099789769 : Int) * 1099511627776 = (241099789769 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082F00LogY * q11EdgeS005G023082F00LogP6) / ((1 : Rat) - (q11EdgeS005G023082F00LogY ^ 2))))) + ((q11EdgeS005G023082F00LogUp - q11EdgeS005G023082F00LogDown) / q11EdgeS005G023082F00LogDown)) + ((q11EdgeS005G023082F00LogK : Rat) * L2.hi))) = q11EdgeS005G023082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G023082F00LogValue : QI := ⟨((120549894883 : Rat) / 549755813888), ((241099789769 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F00LogValue_exact : logI q11EdgeS005G023082F00LogArgument = q11EdgeS005G023082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082F00LogArgument q11EdgeS005G023082F00LogK q11EdgeS005G023082F00LogPositive q11EdgeS005G023082F00LogValue q11EdgeS005G023082F00LogK_exact q11EdgeS005G023082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F00LogArgument = N3.frac (1291879091107947781325097397434755100833746281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (1291879091107947781325097397434755100833746281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F00LogPositive.lo = N3.frac (120549894883) (549755813888) := by simp only [q11EdgeS005G023082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082F00LogPositive.hi = N3.frac (241099789769) (1099511627776) := by simp only [q11EdgeS005G023082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082F00LogValue.lo = N3.frac (120549894883) (549755813888) := by simp only [q11EdgeS005G023082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082F00LogValue.hi = N3.frac (241099789769) (1099511627776) := by simp only [q11EdgeS005G023082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (120549894883 : Int) * 549755813888 = (120549894883 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F00LogPositive.lo = q11EdgeS005G023082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (241099789769 : Int) * 1099511627776 = (241099789769 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082F00LogPositive.hi = q11EdgeS005G023082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082F00AtanMagnitude : Rat := ((8016723912247763738447 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082F00AtanReduced : Rat := ((8016723912247763738447 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082F00AtanRatio : Rat := ((5356067684641054953788 : Rat) / 59664609022543291215341)
def q11EdgeS005G023082F00AtanDown : Rat := ((49351355811 : Rat) / 549755813888)
def q11EdgeS005G023082F00AtanUp : Rat := ((98702711623 : Rat) / 1099511627776)
def q11EdgeS005G023082F00AtanIndex : Nat := 3
theorem q11EdgeS005G023082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082F00AtanArgument = q11EdgeS005G023082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082F00AtanArgument = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8903609321450000000000 ≤ (8016723912247763738447 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G023082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082F00AtanMagnitude = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8016723912247763738447 : Int) * 8903609321450000000000 = (8016723912247763738447 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F00AtanArgument = q11EdgeS005G023082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082F00AtanMagnitude = q11EdgeS005G023082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G023082F00AtanMagnitude = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8016723912247763738447 : Int) * 1 ≤ (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082F00AtanReduced = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8016723912247763738447 : Int) * 8903609321450000000000 = (8016723912247763738447 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F00AtanMagnitude = q11EdgeS005G023082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082F00AtanIndex_exact : atIdx q11EdgeS005G023082F00AtanReduced = q11EdgeS005G023082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G023082F00AtanReduced = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8903609321450000000000 ≤ (8016723912247763738447 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8903609321450000000000 ≤ (8016723912247763738447 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 8903609321450000000000 ≤ (8016723912247763738447 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G023082F00AtanIndex]
theorem q11EdgeS005G023082F00AtanRatio_exact : (q11EdgeS005G023082F00AtanReduced - (q11EdgeS005G023082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082F00AtanReduced * ((q11EdgeS005G023082F00AtanIndex : Rat) / 4)) = q11EdgeS005G023082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G023082F00AtanReduced = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G023082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G023082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8016723912247763738447 : Int) * 4 - (3 : Int) * 8903609321450000000000) * (8903609321450000000000 : Int) = (1339016921160263738447 : Int) * 8903609321450000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082F00AtanReduced - ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1339016921160263738447) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8016723912247763738447 : Int) * (3 : Int) * (35614437285800000000000 : Int) = (24050171736743291215341 : Int) * 8903609321450000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F00AtanReduced * ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (24050171736743291215341) (35614437285800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 35614437285800000000000 + (24050171736743291215341 : Int) * 1) * (35614437285800000000000 : Int) = (59664609022543291215341 : Int) * 1 * 35614437285800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082F00AtanReduced * ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59664609022543291215341) (35614437285800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59664609022543291215341 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59664609022543291215341 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1339016921160263738447 : Int) * 35614437285800000000000 * (59664609022543291215341 : Int) = (5356067684641054953788 : Int) * 8903609321450000000000 * (59664609022543291215341 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082F00AtanReduced - ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F00AtanReduced * ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5356067684641054953788) (59664609022543291215341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082F00AtanRatio = N3.frac (5356067684641054953788) (59664609022543291215341) := by simp only [q11EdgeS005G023082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (59664609022543291215341 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (59664609022543291215341 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5356067684641054953788 : Int) * 59664609022543291215341 = (5356067684641054953788 : Int) * 59664609022543291215341 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082F00AtanReduced - ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F00AtanReduced * ((q11EdgeS005G023082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082F00AtanDown_exact : rdn q11EdgeS005G023082F00AtanRatio = q11EdgeS005G023082F00AtanDown := by
  have hBridge1 : q11EdgeS005G023082F00AtanRatio = N3.frac (5356067684641054953788) (59664609022543291215341) := by simp only [q11EdgeS005G023082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59664609022543291215341 : Nat) := by decide +kernel
  have hInt3 : (98702711622 : Int) * 59664609022543291215341 ≤ (5356067684641054953788 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5356067684641054953788 : Int) * 1099511627776 < ((98702711622 : Int)+1) * 59664609022543291215341 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082F00AtanRatio) = N3.frac (98702711622) 1099511627776 := root129_rdn_cert (98702711622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (98702711622 : Int) * 549755813888 = (49351355811 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082F00AtanRatio) = q11EdgeS005G023082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082F00AtanUp_exact : rup q11EdgeS005G023082F00AtanRatio = q11EdgeS005G023082F00AtanUp := by
  have hBridge1 : q11EdgeS005G023082F00AtanRatio = N3.frac (5356067684641054953788) (59664609022543291215341) := by simp only [q11EdgeS005G023082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59664609022543291215341 : Nat) := by decide +kernel
  have hInt3 : ((98702711623 : Int)-1) * 59664609022543291215341 < (5356067684641054953788 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5356067684641054953788 : Int) * 1099511627776 ≤ (98702711623 : Int) * 59664609022543291215341 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082F00AtanRatio) = N3.frac (98702711623) 1099511627776 := root129_rup_cert (98702711623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F00AtanUp = N3.frac (98702711623) (1099511627776) := by simp only [q11EdgeS005G023082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (98702711623 : Int) * 1099511627776 = (98702711623 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082F00AtanRatio) = q11EdgeS005G023082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082F00AtanH0 : Rat := ((968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G023082F00AtanH1 : Rat := ((3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G023082F00AtanH2 : Rat := ((2113578041555255664581580480533790299541842435152316951615495652774565013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G023082F00AtanH3 : Rat := ((998526139959776734459354624226523794431943894711 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G023082F00AtanH4 : Rat := ((3302625997056774919232495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G023082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F00AtanP1 : Rat := ((2435556320383923467721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G023082F00AtanP2 : Rat := ((5931934589762076856555792322506917728933841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G023082F00AtanP3 : Rat := ((14447560782199042482305797514797020599390427559928654132908046361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G023082F00AtanP4 : Rat := ((35187847977215779051340152907656814603838879949043455210078969731445047100938555013281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G023082F00AtanP5 : Rat := ((85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G023082F00AtanP6 : Rat := ((208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G023082F00AtanH6_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 6 0 = q11EdgeS005G023082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082F00AtanH5_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 5 1 = q11EdgeS005G023082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2435556320383923467721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH6)) = q11EdgeS005G023082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F00AtanDown ^ 2) 5 0 q11EdgeS005G023082F00AtanH6 q11EdgeS005G023082F00AtanH5 q11EdgeS005G023082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdf6b6bb3f0c4c0c : q11EdgeS005G023082F00AtanH4 = N3.frac (3302625997056774919232495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanH4_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 4 2 = q11EdgeS005G023082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH4 = N3.frac (3302625997056774919232495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fdf6b6bb3f0c4c0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2435556320383923467721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2435556320383923467721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH5) = N3.frac (-2435556320383923467721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2435556320383923467721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3302625997056774919232495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH5)) = N3.frac (3302625997056774919232495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3302625997056774919232495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3302625997056774919232495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH5)) = q11EdgeS005G023082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F00AtanDown ^ 2) 4 1 q11EdgeS005G023082F00AtanH5 q11EdgeS005G023082F00AtanH4 q11EdgeS005G023082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e9dc2a4feafba71 : q11EdgeS005G023082F00AtanH3 = N3.frac (998526139959776734459354624226523794431943894711) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanH3_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 3 3 = q11EdgeS005G023082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH3 = N3.frac (998526139959776734459354624226523794431943894711) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e9dc2a4feafba71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F00AtanH4 = N3.frac (3302625997056774919232495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fdf6b6bb3f0c4c0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2435556320383923467721 : Int) * (3302625997056774919232495 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-893747957888431686525528323702968797358532655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH4) = N3.frac (-893747957888431686525528323702968797358532655) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-893747957888431686525528323702968797358532655 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998526139959776734459354624226523794431943894711 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH4)) = N3.frac (998526139959776734459354624226523794431943894711) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998526139959776734459354624226523794431943894711 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998526139959776734459354624226523794431943894711 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH4)) = q11EdgeS005G023082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F00AtanDown ^ 2) 3 2 q11EdgeS005G023082F00AtanH4 q11EdgeS005G023082F00AtanH3 q11EdgeS005G023082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_12600f8ad10bc59c : q11EdgeS005G023082F00AtanH2 = N3.frac (2113578041555255664581580480533790299541842435152316951615495652774565013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanH2_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 2 4 = q11EdgeS005G023082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH2 = N3.frac (2113578041555255664581580480533790299541842435152316951615495652774565013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_12600f8ad10bc59c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F00AtanH3 = N3.frac (998526139959776734459354624226523794431943894711) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e9dc2a4feafba71
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2435556320383923467721 : Int) * (998526139959776734459354624226523794431943894711 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2431966651247596389664865009506707962619825655232421474912361631123631 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH3) = N3.frac (-2431966651247596389664865009506707962619825655232421474912361631123631) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2431966651247596389664865009506707962619825655232421474912361631123631 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113578041555255664581580480533790299541842435152316951615495652774565013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH3)) = N3.frac (2113578041555255664581580480533790299541842435152316951615495652774565013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113578041555255664581580480533790299541842435152316951615495652774565013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113578041555255664581580480533790299541842435152316951615495652774565013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH3)) = q11EdgeS005G023082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F00AtanDown ^ 2) 2 3 q11EdgeS005G023082F00AtanH3 q11EdgeS005G023082F00AtanH2 q11EdgeS005G023082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_26fc5cdd23dfed84 : q11EdgeS005G023082F00AtanH1 = N3.frac (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanH1_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 1 5 = q11EdgeS005G023082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH1 = N3.frac (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26fc5cdd23dfed84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F00AtanH2 = N3.frac (2113578041555255664581580480533790299541842435152316951615495652774565013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_12600f8ad10bc59c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2435556320383923467721 : Int) * (2113578041555255664581580480533790299541842435152316951615495652774565013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5147738357734577774100322089731598754193205756295351179391323239939530216714443694858321445373 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH2) = N3.frac (-5147738357734577774100322089731598754193205756295351179391323239939530216714443694858321445373) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5147738357734577774100322089731598754193205756295351179391323239939530216714443694858321445373 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH2)) = N3.frac (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH2)) = q11EdgeS005G023082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F00AtanDown ^ 2) 1 4 q11EdgeS005G023082F00AtanH2 q11EdgeS005G023082F00AtanH1 q11EdgeS005G023082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bec1947098a598fe : q11EdgeS005G023082F00AtanH0 = N3.frac (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanH0_exact : hsum (-q11EdgeS005G023082F00AtanDown ^ 2) 0 6 = q11EdgeS005G023082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge8 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (-2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F00AtanH0 = N3.frac (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bec1947098a598fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F00AtanH1 = N3.frac (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26fc5cdd23dfed84
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2435556320383923467721 : Int) * (3196881038167227445279587146524858188589143980806548776264994073294066543824648121098395361720841 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2595394606007903225097608385599082422663694798644751773022225594207897497451083189332070163300861154661882472892157787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH1) = N3.frac (-2595394606007903225097608385599082422663694798644751773022225594207897497451083189332070163300861154661882472892157787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2595394606007903225097608385599082422663694798644751773022225594207897497451083189332070163300861154661882472892157787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH1)) = N3.frac (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F00AtanDown ^ 2)) * q11EdgeS005G023082F00AtanH1)) = q11EdgeS005G023082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F00AtanDown ^ 2) 0 5 q11EdgeS005G023082F00AtanH1 q11EdgeS005G023082F00AtanH0 q11EdgeS005G023082F00AtanH1_exact hBridge33
theorem q11EdgeS005G023082F00AtanP0_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe4f51a24d18e7df : q11EdgeS005G023082F00AtanP1 = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanP1_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP1 = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe4f51a24d18e7df
  have hBridge2 : q11EdgeS005G023082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge10 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2435556320383923467721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F00AtanP0 * (q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2435556320383923467721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2435556320383923467721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F00AtanP0 * (q11EdgeS005G023082F00AtanDown ^ 2)) = q11EdgeS005G023082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00AtanDown ^ 2) 0 q11EdgeS005G023082F00AtanP0 q11EdgeS005G023082F00AtanP1 q11EdgeS005G023082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e79a7b63cb23fe5c : q11EdgeS005G023082F00AtanP2 = N3.frac (5931934589762076856555792322506917728933841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanP2_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP2 = N3.frac (5931934589762076856555792322506917728933841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e79a7b63cb23fe5c
  have hBridge2 : q11EdgeS005G023082F00AtanP1 = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe4f51a24d18e7df
  have hBridge3 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge10 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2435556320383923467721 : Int) * (2435556320383923467721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5931934589762076856555792322506917728933841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F00AtanP1 * (q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (5931934589762076856555792322506917728933841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5931934589762076856555792322506917728933841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5931934589762076856555792322506917728933841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F00AtanP1 * (q11EdgeS005G023082F00AtanDown ^ 2)) = q11EdgeS005G023082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00AtanDown ^ 2) 1 q11EdgeS005G023082F00AtanP1 q11EdgeS005G023082F00AtanP2 q11EdgeS005G023082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c4426a9039e4d522 : q11EdgeS005G023082F00AtanP3 = N3.frac (14447560782199042482305797514797020599390427559928654132908046361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanP3_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP3 = N3.frac (14447560782199042482305797514797020599390427559928654132908046361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c4426a9039e4d522
  have hBridge2 : q11EdgeS005G023082F00AtanP2 = N3.frac (5931934589762076856555792322506917728933841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e79a7b63cb23fe5c
  have hBridge3 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge10 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5931934589762076856555792322506917728933841 : Int) * (2435556320383923467721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14447560782199042482305797514797020599390427559928654132908046361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F00AtanP2 * (q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (14447560782199042482305797514797020599390427559928654132908046361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14447560782199042482305797514797020599390427559928654132908046361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14447560782199042482305797514797020599390427559928654132908046361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F00AtanP2 * (q11EdgeS005G023082F00AtanDown ^ 2)) = q11EdgeS005G023082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00AtanDown ^ 2) 2 q11EdgeS005G023082F00AtanP2 q11EdgeS005G023082F00AtanP3 q11EdgeS005G023082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0ff74abe19e949a : q11EdgeS005G023082F00AtanP4 = N3.frac (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanP4_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP4 = N3.frac (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0ff74abe19e949a
  have hBridge2 : q11EdgeS005G023082F00AtanP3 = N3.frac (14447560782199042482305797514797020599390427559928654132908046361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c4426a9039e4d522
  have hBridge3 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge10 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14447560782199042482305797514797020599390427559928654132908046361 : Int) * (2435556320383923467721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F00AtanP3 * (q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F00AtanP3 * (q11EdgeS005G023082F00AtanDown ^ 2)) = q11EdgeS005G023082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00AtanDown ^ 2) 3 q11EdgeS005G023082F00AtanP3 q11EdgeS005G023082F00AtanP4 q11EdgeS005G023082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2812478d5e395af9 : q11EdgeS005G023082F00AtanP5 = N3.frac (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanP5_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP5 = N3.frac (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2812478d5e395af9
  have hBridge2 : q11EdgeS005G023082F00AtanP4 = N3.frac (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0ff74abe19e949a
  have hBridge3 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge10 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35187847977215779051340152907656814603838879949043455210078969731445047100938555013281 : Int) * (2435556320383923467721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F00AtanP4 * (q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F00AtanP4 * (q11EdgeS005G023082F00AtanDown ^ 2)) = q11EdgeS005G023082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00AtanDown ^ 2) 4 q11EdgeS005G023082F00AtanP4 q11EdgeS005G023082F00AtanP5 q11EdgeS005G023082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e8d9b688ff042230 : q11EdgeS005G023082F00AtanP6 = N3.frac (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanP6_exact : (q11EdgeS005G023082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G023082F00AtanP6 = N3.frac (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8d9b688ff042230
  have hBridge2 : q11EdgeS005G023082F00AtanP5 = N3.frac (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2812478d5e395af9
  have hBridge3 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49351355811 : Int) * (49351355811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2435556320383923467721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F00AtanDown ^ 2) = (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanDown) := pow_two q11EdgeS005G023082F00AtanDown
  have hBridge10 : (q11EdgeS005G023082F00AtanDown ^ 2) = N3.frac (2435556320383923467721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85701985541616547289267171176078990396082065676916682920346141529682749808939954173606731440365770729802601 : Int) * (2435556320383923467721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F00AtanP5 * (q11EdgeS005G023082F00AtanDown ^ 2)) = N3.frac (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F00AtanP5 * (q11EdgeS005G023082F00AtanDown ^ 2)) = q11EdgeS005G023082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F00AtanDown ^ 2) 5 q11EdgeS005G023082F00AtanP5 q11EdgeS005G023082F00AtanP6 q11EdgeS005G023082F00AtanP5_exact hBridge19
def q11EdgeS005G023082F00AtanSeries : QI := ⟨((187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141 : Rat) / (5005 * 2 ^ 507)), ((187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G023082F00AtanShifted : QI := ⟨((146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Rat) / (477313995361328125 * 2 ^ 507)), ((146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G023082F00AtanPositive : QI := ⟨((146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Rat) / (477313995361328125 * 2 ^ 507)), ((146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G023082F00AtanValue : QI := ⟨((25186743853 : Rat) / 34359738368), ((402987901649 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_96b50524a7030532 : q11EdgeS005G023082F00AtanSeries.lo = N3.frac (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5290233e4f7de8b4 : q11EdgeS005G023082F00AtanSeries.hi = N3.frac (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanSeries_exact : atser q11EdgeS005G023082F00AtanRatio = q11EdgeS005G023082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082F00AtanRatio q11EdgeS005G023082F00AtanDown q11EdgeS005G023082F00AtanUp q11EdgeS005G023082F00AtanH0 q11EdgeS005G023082F00AtanP6 q11EdgeS005G023082F00AtanSeries
    q11EdgeS005G023082F00AtanDown_exact q11EdgeS005G023082F00AtanUp_exact q11EdgeS005G023082F00AtanH0_exact q11EdgeS005G023082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F00AtanDown = N3.frac (49351355811) (549755813888) := by simp only [q11EdgeS005G023082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F00AtanUp = N3.frac (98702711623) (1099511627776) := by simp only [q11EdgeS005G023082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F00AtanH0 = N3.frac (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bec1947098a598fe
  have hBridge7 : q11EdgeS005G023082F00AtanP6 = N3.frac (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8d9b688ff042230
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (49351355811 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (49351355811 : Int) * (968270038073152064565457939681939561734501080825623854125223723886406686952240186275915450357063460234813431208267788453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (47785439170078644384679159881398375481756763154389432470983076147496476154029696596435622410323745823155127252760995272914080250383 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanH0) = N3.frac (47785439170078644384679159881398375481756763154389432470983076147496476154029696596435622410323745823155127252760995272914080250383) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49351355811 : Int) * (208732012555335808246665956121791452721161322174745987146863825720209192773860550647681329367523479200935321033204975497725342321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) = N3.frac (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) / (13 : Rat)) = N3.frac (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((47785439170078644384679159881398375481756763154389432470983076147496476154029696596435622410323745823155127252760995272914080250383 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanH0) - ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) / (13 : Rat))) = N3.frac (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((47785439170078644384679159881398375481756763154389432470983076147496476154029696596435622410323745823155127252760995272914080250383 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10301207820764496799370479655027043633980616579777093530229309375882737205935882095110107787758134809942016992307210891483780190035447577331 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (187749416446584040081026750934619825931679496052255473330679038474622112051731128241356921438955847085549130302794917166456851354280911130174381175060785011 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanH0) + ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) / (13 : Rat))) = N3.frac (187749416446584040081026750934619825931679496052255473330679038474622112051731128241356921438955847085549130302794917166456851354280911130174381175060785011) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((98702711623 : Int) * 549755813888 - (49351355811 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082F00AtanUp - q11EdgeS005G023082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((187749416446584040081026750934619825931679496052255473330679038474622112051731128241356921438955847085549130302794917166456851354280911130174381175060785011 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanH0) + ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F00AtanUp - q11EdgeS005G023082F00AtanDown)) = N3.frac (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082F00AtanSeries.lo = N3.frac (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96b50524a7030532
  have hBridge52 : q11EdgeS005G023082F00AtanSeries.hi = N3.frac (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5290233e4f7de8b4
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanH0) - ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) / (13 : Rat))) = q11EdgeS005G023082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanH0) + ((q11EdgeS005G023082F00AtanDown * q11EdgeS005G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F00AtanUp - q11EdgeS005G023082F00AtanDown)) = q11EdgeS005G023082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_417051a61243eb5a : q11EdgeS005G023082F00AtanShifted.lo = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_038136e7935eb694 : q11EdgeS005G023082F00AtanShifted.hi = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanShifted_exact : atanS q11EdgeS005G023082F00AtanReduced = q11EdgeS005G023082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082F00AtanReduced q11EdgeS005G023082F00AtanRatio q11EdgeS005G023082F00AtanIndex q11EdgeS005G023082F00AtanSeries q11EdgeS005G023082F00AtanShifted
    q11EdgeS005G023082F00AtanIndex_exact q11EdgeS005G023082F00AtanRatio_exact q11EdgeS005G023082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F00AtanSeries.lo = N3.frac (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96b50524a7030532
  have hBridge9 : q11EdgeS005G023082F00AtanSeries.hi = N3.frac (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5290233e4f7de8b4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (187749416446576108151004762272084310662345125228657308255912610112603835483511698533708350809742612302552556538991261813372774801894468619428053880426240141 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G023082F00AtanSeries.lo) = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (187749416448491309550549644137508606954032376589398018948847761693622366029138963391844339276932181563800201752459826076401021294172478161213790094489249651 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G023082F00AtanSeries.hi) = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082F00AtanShifted.lo = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_417051a61243eb5a
  have hBridge21 : q11EdgeS005G023082F00AtanShifted.hi = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_038136e7935eb694
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G023082F00AtanSeries.lo) = q11EdgeS005G023082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G023082F00AtanSeries.hi) = q11EdgeS005G023082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c6c8c9af50088681 : q11EdgeS005G023082F00AtanPositive.lo = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_606fdd7b406c8cf7 : q11EdgeS005G023082F00AtanPositive.hi = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F00AtanPositive_exact : atanP q11EdgeS005G023082F00AtanMagnitude = q11EdgeS005G023082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082F00AtanMagnitude q11EdgeS005G023082F00AtanReduced q11EdgeS005G023082F00AtanShifted q11EdgeS005G023082F00AtanPositive
    q11EdgeS005G023082F00AtanReduced_exact q11EdgeS005G023082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F00AtanMagnitude = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8016723912247763738447 : Int) * 1 ≤ (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F00AtanShifted.lo = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_417051a61243eb5a
  have hBridge10 : q11EdgeS005G023082F00AtanShifted.hi = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_038136e7935eb694
  have hBridge11 : q11EdgeS005G023082F00AtanPositive.lo = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6c8c9af50088681
  have hBridge12 : q11EdgeS005G023082F00AtanPositive.hi = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_606fdd7b406c8cf7
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082F00AtanShifted.lo = q11EdgeS005G023082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082F00AtanShifted.hi = q11EdgeS005G023082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082F00AtanValue_exact : atanI q11EdgeS005G023082F00AtanArgument = q11EdgeS005G023082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082F00AtanArgument q11EdgeS005G023082F00AtanMagnitude q11EdgeS005G023082F00AtanPositive q11EdgeS005G023082F00AtanValue
    q11EdgeS005G023082F00AtanMagnitude_exact q11EdgeS005G023082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F00AtanArgument = N3.frac (8016723912247763738447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8903609321450000000000 ≤ (8016723912247763738447 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G023082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F00AtanPositive.lo = N3.frac (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6c8c9af50088681
  have hBridge10 : q11EdgeS005G023082F00AtanPositive.hi = N3.frac (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_606fdd7b406c8cf7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (805975803296 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143968772415520691216785031665010155735606315025307345272192544232699700914089231259538186584971397335966623292863906039945309303863765077401774914024832196069056397180928 rfl
  have hInt13 : (146600059776499045588157251263126489871881201483444478125320714490510141648580943721365698328475561075595006211305709651412549392517276802344237744727340529738438665113853 : Int) * 1099511627776 < ((805975803296 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56022926711923035094445613264459250475871876386381366536448487228740114161660233427849103601688152304416529222497887849228669810054159632460398921239167803930943602819071 rfl
  have hBridge14 : (rdn q11EdgeS005G023082F00AtanPositive.lo) = N3.frac (805975803296) 1099511627776 := root129_rdn_cert (805975803296 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((805975803298 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144800495780887568246772767961066124204308456704710135419550540186148826951451310119921592828102760841052507149445526985953858363342945526879950609141203470290053907873791 rfl
  have hInt17 : (146600059776681693426906368811541376405550911757961188770406165725460737463511081416696613362056175162517467088287085488954643674438424113142604401726601005679685116292867 : Int) * 1099511627776 ≤ (805975803298 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55191203346556158064457876968403282007169734706978576389090491275290988124298154567465697358556788799330645365916266903220120750574979182982223226122796529709946092126208 rfl
  have hBridge18 : (rup q11EdgeS005G023082F00AtanPositive.hi) = N3.frac (805975803298) 1099511627776 := root129_rup_cert (805975803298 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G023082F00AtanValue.lo = N3.frac (25186743853) (34359738368) := by simp only [q11EdgeS005G023082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G023082F00AtanValue.hi = N3.frac (402987901649) (549755813888) := by simp only [q11EdgeS005G023082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (805975803296 : Int) * 34359738368 = (25186743853 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G023082F00AtanPositive.lo) = q11EdgeS005G023082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (805975803298 : Int) * 549755813888 = (402987901649 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G023082F00AtanPositive.hi) = q11EdgeS005G023082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G023082F00 : EV := ⟨⟨((-15646510593 : Rat) / 274877906944), ((-30559591 : Rat) / 536870912)⟩, ⟨((120549894883 : Rat) / 1099511627776), ((241099789769 : Rat) / 2199023255552)⟩, ⟨((25186743853 : Rat) / 34359738368), ((402987901649 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G023082F00AtU_exact : edge q11EdgeS005G023082F00U q11EdgeS005G023082Y = q11EdgeS005G023082F00 := by
  refine q11Edge082_exact q11EdgeS005G023082F00U q11EdgeS005G023082Y q11EdgeS005G023082F00LogArgument q11EdgeS005G023082F00AtanArgument q11EdgeS005G023082F00LogValue q11EdgeS005G023082F00AtanValue q11EdgeS005G023082F00
    q11EdgeS005G023082F00LogArgument_exact q11EdgeS005G023082F00AtanArgument_exact q11EdgeS005G023082F00LogValue_exact q11EdgeS005G023082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F00U = N3.frac (24050171736743291215341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 32210325147922502045000 ≤ (24050171736743291215341 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G023082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082F00LogValue.lo = N3.frac (120549894883) (549755813888) := by simp only [q11EdgeS005G023082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082F00LogValue.hi = N3.frac (241099789769) (1099511627776) := by simp only [q11EdgeS005G023082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (120549894883 : Int) * (1099511627776 : Int) = (120549894883 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) = N3.frac (120549894883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (241099789769 : Int) * (2199023255552 : Int) = (241099789769 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) = N3.frac (241099789769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082F00AtanValue.lo = N3.frac (25186743853) (34359738368) := by simp only [q11EdgeS005G023082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082F00AtanValue.hi = N3.frac (402987901649) (549755813888) := by simp only [q11EdgeS005G023082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((120549894883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-978961732893 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) - (1 : Rat)) = N3.frac (-978961732893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35415627034586498208196638801920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (24050171736743291215341 : Int) * (-978961732893 : Int) * (35415627034586498208196638801920000 : Int) = (-23544197799776463768462369385911513 : Int) * 32210325147922502045000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) - (1 : Rat))) = N3.frac (-23544197799776463768462369385911513) (35415627034586498208196638801920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1729278663798168857822101504 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (25186743853 : Int) * (1729278663798168857822101504 : Int) = (1051185596936926352563359375 : Int) * 6442065029584500409 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.lo) = N3.frac (1051185596936926352563359375) (1729278663798168857822101504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35415627034586498208196638801920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1729278663798168857822101504 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35415627034586498208196638801920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-23544197799776463768462369385911513 : Int) * 1729278663798168857822101504 + (1051185596936926352563359375 : Int) * 35415627034586498208196638801920000) * (35415627034586498208196638801920000 : Int) = (-2015916774508212067964769385911513 : Int) * 35415627034586498208196638801920000 * 1729278663798168857822101504 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.lo)) = N3.frac (-2015916774508212067964769385911513) (35415627034586498208196638801920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((241099789769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1957923465783 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1957923465783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (24050171736743291215341 : Int) * (-1957923465783 : Int) * (70831254069172996416393277603840000 : Int) = (-47088395599480777021714508898177003 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) - (1 : Rat))) = N3.frac (-47088395599480777021714508898177003) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (402987901649 : Int) * (27668458620770701725153624064 : Int) = (16818969551032557309708046875 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.hi) = N3.frac (16818969551032557309708046875) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-47088395599480777021714508898177003 : Int) * 27668458620770701725153624064 + (16818969551032557309708046875 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (-4031833548837430308861908898177003 : Int) * 70831254069172996416393277603840000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.hi)) = N3.frac (-4031833548837430308861908898177003) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35415627034586498208196638801920000 : Nat) := by decide +kernel
  have hInt79 : (-62586042372 : Int) * 35415627034586498208196638801920000 ≤ (-2015916774508212067964769385911513 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2015916774508212067964769385911513 : Int) * 1099511627776 < ((-62586042372 : Int)+1) * 35415627034586498208196638801920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.lo))) = N3.frac (-62586042372) 1099511627776 := root129_rdn_cert (-62586042372 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((-62586042368 : Int)-1) * 70831254069172996416393277603840000 < (-4031833548837430308861908898177003 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-4031833548837430308861908898177003 : Int) * 1099511627776 ≤ (-62586042368 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.hi))) = N3.frac (-62586042368) 1099511627776 := root129_rup_cert (-62586042368 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082F00.g.lo = N3.frac (-15646510593) (274877906944) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-62586042372 : Int) * 274877906944 = (-15646510593 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.lo))) = q11EdgeS005G023082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082F00.g.hi = N3.frac (-30559591) (536870912) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-62586042368 : Int) * 536870912 = (-30559591 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F00AtanValue.hi))) = q11EdgeS005G023082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082F00.l.lo = N3.frac (120549894883) (1099511627776) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (120549894883 : Int) * 1099511627776 = (120549894883 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.lo) = q11EdgeS005G023082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082F00.l.hi = N3.frac (241099789769) (2199023255552) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (241099789769 : Int) * 2199023255552 = (241099789769 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F00LogValue.hi) = q11EdgeS005G023082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082F00.a.lo = N3.frac (25186743853) (34359738368) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (25186743853 : Int) * 34359738368 = (25186743853 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082F00AtanValue.lo = q11EdgeS005G023082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082F00.a.hi = N3.frac (402987901649) (549755813888) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (402987901649 : Int) * 549755813888 = (402987901649 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082F00AtanValue.hi = q11EdgeS005G023082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082F00_exact : edge (q11EdgeS005G023082X + frequencyEdge 0) q11EdgeS005G023082Y = q11EdgeS005G023082F00 := by
  rw [q11EdgeS005G023082F00U_exact]
  exact q11EdgeS005G023082F00AtU_exact

end Li2Lean.P0.Q11Data
end
