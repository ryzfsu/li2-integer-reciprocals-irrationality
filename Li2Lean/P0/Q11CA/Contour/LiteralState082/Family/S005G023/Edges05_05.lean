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

def q11EdgeS005G023082P05U : Rat := ((-10119512670825074548267 : Rat) / 16105162573961251022500)
def q11EdgeS005G023082P05LogArgument : Rat := ((280771619330264724808176239095977994112703289 : Rat) / 259376261533722188311573965313257295506250000)
def q11EdgeS005G023082P05AtanArgument : Rat := ((-10119512670825074548267 : Rat) / 13355413982175000000000)
theorem q11EdgeS005G023082P05U_exact : q11EdgeS005G023082X - pinnedEdge 5 = q11EdgeS005G023082P05U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (28 : Int) * 32210325147922502045000) * (16105162573961251022500 : Int) = (-10119512670825074548267 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 5) = N3.frac (-10119512670825074548267) (16105162573961251022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P05U = N3.frac (-10119512670825074548267) (16105162573961251022500) := by simp only [q11EdgeS005G023082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10119512670825074548267 : Int) * 16105162573961251022500 = (-10119512670825074548267 : Int) * 16105162573961251022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 5) = q11EdgeS005G023082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P05LogArgument_exact : q11EdgeS005G023082P05U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P05LogArgument := by
  have hBridge1 : q11EdgeS005G023082P05U = N3.frac (-10119512670825074548267) (16105162573961251022500) := by simp only [q11EdgeS005G023082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10119512670825074548267 : Int) * (-10119512670825074548267 : Int) * (259376261533722188311573965313257295506250000 : Int) = (102404536694989233590445614095977994112703289 : Int) * 16105162573961251022500 * 16105162573961251022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05U * q11EdgeS005G023082P05U) = N3.frac (102404536694989233590445614095977994112703289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05U ^ 2) = (q11EdgeS005G023082P05U * q11EdgeS005G023082P05U) := pow_two q11EdgeS005G023082P05U
  have hBridge8 : (q11EdgeS005G023082P05U ^ 2) = N3.frac (102404536694989233590445614095977994112703289) (259376261533722188311573965313257295506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((102404536694989233590445614095977994112703289 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 259376261533722188311573965313257295506250000) * (259376261533722188311573965313257295506250000 : Int) = (280771619330264724808176239095977994112703289 : Int) * 259376261533722188311573965313257295506250000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P05U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P05LogArgument = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (280771619330264724808176239095977994112703289 : Int) * 259376261533722188311573965313257295506250000 = (280771619330264724808176239095977994112703289 : Int) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P05U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P05AtanArgument_exact : q11EdgeS005G023082P05U / q11EdgeS005G023082Y = q11EdgeS005G023082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P05U = N3.frac (-10119512670825074548267) (16105162573961251022500) := by simp only [q11EdgeS005G023082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10119512670825074548267 : Int) * 6442065029584500409 * (13355413982175000000000 : Int) = (-10119512670825074548267 : Int) * 16105162573961251022500 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05U / q11EdgeS005G023082Y) = N3.frac (-10119512670825074548267) (13355413982175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P05AtanArgument = N3.frac (-10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10119512670825074548267 : Int) * 13355413982175000000000 = (-10119512670825074548267 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P05U / q11EdgeS005G023082Y) = q11EdgeS005G023082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P05LogK : Int := 0
def q11EdgeS005G023082P05LogDown : Rat := ((1190207840831 : Rat) / 1099511627776)
def q11EdgeS005G023082P05LogUp : Rat := ((18596997513 : Rat) / 17179869184)
def q11EdgeS005G023082P05LogY : Rat := ((90696213055 : Rat) / 2289719468607)
theorem q11EdgeS005G023082P05LogK_exact : logRed q11EdgeS005G023082P05LogArgument = q11EdgeS005G023082P05LogK := by
  have hBridge1 : q11EdgeS005G023082P05LogArgument = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259376261533722188311573965313257295506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-24786280757269646383621920725490915696276391 : Int) * 280771619330264724808176239095977994112703289 + (26830844674227768647756438763475806881769251 : Int) * 259376261533722188311573965313257295506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P05LogArgument.num = (280771619330264724808176239095977994112703289 : Int) ∧ q11EdgeS005G023082P05LogArgument.den = (259376261533722188311573965313257295506250000 : Nat) := N3.canonical hInt2 (-24786280757269646383621920725490915696276391) (26830844674227768647756438763475806881769251) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 280771619330264724808176239095977994112703289 := by decide +kernel
  have hInt6 : (280771619330264724808176239095977994112703289 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 280771619330264724808176239095977994112703289 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259376261533722188311573965313257295506250000 := by decide +kernel
  have hInt9 : (259376261533722188311573965313257295506250000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259376261533722188311573965313257295506250000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (280771619330264724808176239095977994112703289 : Int) * 1 * (259376261533722188311573965313257295506250000 : Int) = (280771619330264724808176239095977994112703289 : Int) * 259376261533722188311573965313257295506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P05LogArgument / pow2z (0 : Int)) = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259376261533722188311573965313257295506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (280771619330264724808176239095977994112703289 : Int) * 3 ≤ (4 : Int) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259376261533722188311573965313257295506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259376261533722188311573965313257295506250000 ≤ (280771619330264724808176239095977994112703289 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 280771619330264724808176239095977994112703289 : Int) - (Nat.log2 259376261533722188311573965313257295506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082P05LogDown_exact : rdn (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK) = q11EdgeS005G023082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogArgument = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280771619330264724808176239095977994112703289 : Int) * 1 * (259376261533722188311573965313257295506250000 : Int) = (280771619330264724808176239095977994112703289 : Int) * 259376261533722188311573965313257295506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK) = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259376261533722188311573965313257295506250000 : Nat) := by decide +kernel
  have hInt17 : (1190207840831 : Int) * 259376261533722188311573965313257295506250000 ≤ (280771619330264724808176239095977994112703289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (280771619330264724808176239095977994112703289 : Int) * 1099511627776 < ((1190207840831 : Int)+1) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK)) = N3.frac (1190207840831) 1099511627776 := root129_rdn_cert (1190207840831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P05LogDown = N3.frac (1190207840831) (1099511627776) := by simp only [q11EdgeS005G023082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1190207840831 : Int) * 1099511627776 = (1190207840831 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK)) = q11EdgeS005G023082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P05LogUp_exact : rup (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK) = q11EdgeS005G023082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogArgument = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259376261533722188311573965313257295506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (280771619330264724808176239095977994112703289 : Int) * 1 * (259376261533722188311573965313257295506250000 : Int) = (280771619330264724808176239095977994112703289 : Int) * 259376261533722188311573965313257295506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK) = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259376261533722188311573965313257295506250000 : Nat) := by decide +kernel
  have hInt17 : ((1190207840832 : Int)-1) * 259376261533722188311573965313257295506250000 < (280771619330264724808176239095977994112703289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (280771619330264724808176239095977994112703289 : Int) * 1099511627776 ≤ (1190207840832 : Int) * 259376261533722188311573965313257295506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK)) = N3.frac (1190207840832) 1099511627776 := root129_rup_cert (1190207840832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P05LogUp = N3.frac (18596997513) (17179869184) := by simp only [q11EdgeS005G023082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1190207840832 : Int) * 17179869184 = (18596997513 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P05LogArgument / pow2z q11EdgeS005G023082P05LogK)) = q11EdgeS005G023082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P05LogY_exact : logCoordinate q11EdgeS005G023082P05LogDown = q11EdgeS005G023082P05LogY := by
  have hBridge1 : q11EdgeS005G023082P05LogDown = N3.frac (1190207840831) (1099511627776) := by simp only [q11EdgeS005G023082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1190207840831 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (90696213055 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P05LogDown - (1 : Rat)) = N3.frac (90696213055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1190207840831 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2289719468607 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P05LogDown + (1 : Rat)) = N3.frac (2289719468607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90696213055 : Int) * 1099511627776 * (2289719468607 : Int) = (90696213055 : Int) * 1099511627776 * (2289719468607 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P05LogDown - (1 : Rat)) / (q11EdgeS005G023082P05LogDown + (1 : Rat))) = N3.frac (90696213055) (2289719468607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P05LogDown = ((q11EdgeS005G023082P05LogDown - (1 : Rat)) / (q11EdgeS005G023082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P05LogDown = N3.frac (90696213055) (2289719468607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (90696213055 : Int) * 2289719468607 = (90696213055 : Int) * 2289719468607 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P05LogDown = q11EdgeS005G023082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P05LogH0 : Rat := ((538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644 : Rat) / 537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219)
def q11EdgeS005G023082P05LogH1 : Rat := ((34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697 : Rat) / 102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731)
def q11EdgeS005G023082P05LogH2 : Rat := ((19592432458485263966968151789166983416158399653415953818195042536873270944 : Rat) / 97852366074888754409225770675820822330180814027434374955089685150665609095)
def q11EdgeS005G023082P05LogH3 : Rat := ((3737378670126801875635373640458674881694008743431 : Rat) / 26129723460623094994091207561966802233972563449917)
def q11EdgeS005G023082P05LogH4 : Rat := ((712901233600738377970644 : Rat) / 6407885299344127449302771)
def q11EdgeS005G023082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P05LogP1 : Rat := ((8225803062517952433025 : Rat) / 5242815244917922458520449)
def q11EdgeS005G023082P05LogP2 : Rat := ((67663836023329725263363064567976517110650625 : Rat) / 27487111692343775253524517045705337414958151161601)
def q11EdgeS005G023082P05LogP3 : Rat := ((556589389582418206003078924802928649779788911475740784359486890625 : Rat) / 144109848219381620129950680449845211068084471567676079479313899949162078849)
def q11EdgeS005G023082P05LogP4 : Rat := ((4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625 : Rat) / 755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201)
def q11EdgeS005G023082P05LogP5 : Rat := ((37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625 : Rat) / 3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249)
def q11EdgeS005G023082P05LogP6 : Rat := ((309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625 : Rat) / 20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801)
theorem q11EdgeS005G023082P05LogH6_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 6 0 = q11EdgeS005G023082P05LogH6 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P05LogH5_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 5 1 = q11EdgeS005G023082P05LogH5 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8225803062517952433025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5242815244917922458520449 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH6)) = q11EdgeS005G023082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 5 0 q11EdgeS005G023082P05LogH6 q11EdgeS005G023082P05LogH5 q11EdgeS005G023082P05LogH6_exact hBridge32
theorem q11EdgeS005G023082P05LogH4_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 4 2 = q11EdgeS005G023082P05LogH4 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH4 = N3.frac (712901233600738377970644) (6407885299344127449302771) := by simp only [q11EdgeS005G023082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57670967694097147043724939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8225803062517952433025 : Int) * (1 : Int) * (57670967694097147043724939 : Int) = (8225803062517952433025 : Int) * 5242815244917922458520449 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH5) = N3.frac (8225803062517952433025) (57670967694097147043724939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57670967694097147043724939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6407885299344127449302771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57670967694097147043724939 + (8225803062517952433025 : Int) * 9) * (6407885299344127449302771 : Int) = (712901233600738377970644 : Int) * 9 * 57670967694097147043724939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH5)) = N3.frac (712901233600738377970644) (6407885299344127449302771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6407885299344127449302771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6407885299344127449302771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (712901233600738377970644 : Int) * 6407885299344127449302771 = (712901233600738377970644 : Int) * 6407885299344127449302771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH5)) = q11EdgeS005G023082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 4 1 q11EdgeS005G023082P05LogH5 q11EdgeS005G023082P05LogH4 q11EdgeS005G023082P05LogH5_exact hBridge32
theorem q11EdgeS005G023082P05LogH3_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 3 3 = q11EdgeS005G023082P05LogH3 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH3 = N3.frac (3737378670126801875635373640458674881694008743431) (26129723460623094994091207561966802233972563449917) := by simp only [q11EdgeS005G023082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P05LogH4 = N3.frac (712901233600738377970644) (6407885299344127449302771) := by simp only [q11EdgeS005G023082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6407885299344127449302771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3732817637231870713441601080280971747710366207131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8225803062517952433025 : Int) * (712901233600738377970644 : Int) * (3732817637231870713441601080280971747710366207131 : Int) = (651576127847308884824651453957590569091790900 : Int) * 5242815244917922458520449 * 6407885299344127449302771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH4) = N3.frac (651576127847308884824651453957590569091790900) (3732817637231870713441601080280971747710366207131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3732817637231870713441601080280971747710366207131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26129723460623094994091207561966802233972563449917 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3732817637231870713441601080280971747710366207131 + (651576127847308884824651453957590569091790900 : Int) * 7) * (26129723460623094994091207561966802233972563449917 : Int) = (3737378670126801875635373640458674881694008743431 : Int) * 7 * 3732817637231870713441601080280971747710366207131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH4)) = N3.frac (3737378670126801875635373640458674881694008743431) (26129723460623094994091207561966802233972563449917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26129723460623094994091207561966802233972563449917 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26129723460623094994091207561966802233972563449917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3737378670126801875635373640458674881694008743431 : Int) * 26129723460623094994091207561966802233972563449917 = (3737378670126801875635373640458674881694008743431 : Int) * 26129723460623094994091207561966802233972563449917 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH4)) = q11EdgeS005G023082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 3 2 q11EdgeS005G023082P05LogH4 q11EdgeS005G023082P05LogH3 q11EdgeS005G023082P05LogH4_exact hBridge32
theorem q11EdgeS005G023082P05LogH2_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 2 4 = q11EdgeS005G023082P05LogH2 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH2 = N3.frac (19592432458485263966968151789166983416158399653415953818195042536873270944) (97852366074888754409225770675820822330180814027434374955089685150665609095) := by simp only [q11EdgeS005G023082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P05LogH3 = N3.frac (3737378670126801875635373640458674881694008743431) (26129723460623094994091207561966802233972563449917) := by simp only [q11EdgeS005G023082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26129723460623094994091207561966802233972563449917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19570473214977750881845154135164164466036162805486874991017937030133121819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8225803062517952433025 : Int) * (3737378670126801875635373640458674881694008743431 : Int) * (19570473214977750881845154135164164466036162805486874991017937030133121819 : Int) = (4391848701502617024599530800563790024447369585815765435421101348029825 : Int) * 5242815244917922458520449 * 26129723460623094994091207561966802233972563449917 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH3) = N3.frac (4391848701502617024599530800563790024447369585815765435421101348029825) (19570473214977750881845154135164164466036162805486874991017937030133121819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19570473214977750881845154135164164466036162805486874991017937030133121819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (97852366074888754409225770675820822330180814027434374955089685150665609095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19570473214977750881845154135164164466036162805486874991017937030133121819 + (4391848701502617024599530800563790024447369585815765435421101348029825 : Int) * 5) * (97852366074888754409225770675820822330180814027434374955089685150665609095 : Int) = (19592432458485263966968151789166983416158399653415953818195042536873270944 : Int) * 5 * 19570473214977750881845154135164164466036162805486874991017937030133121819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH3)) = N3.frac (19592432458485263966968151789166983416158399653415953818195042536873270944) (97852366074888754409225770675820822330180814027434374955089685150665609095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97852366074888754409225770675820822330180814027434374955089685150665609095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97852366074888754409225770675820822330180814027434374955089685150665609095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19592432458485263966968151789166983416158399653415953818195042536873270944 : Int) * 97852366074888754409225770675820822330180814027434374955089685150665609095 = (19592432458485263966968151789166983416158399653415953818195042536873270944 : Int) * 97852366074888754409225770675820822330180814027434374955089685150665609095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH3)) = q11EdgeS005G023082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 2 3 q11EdgeS005G023082P05LogH3 q11EdgeS005G023082P05LogH2 q11EdgeS005G023082P05LogH3_exact hBridge32
theorem q11EdgeS005G023082P05LogH1_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 1 5 = q11EdgeS005G023082P05LogH1 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH1 = N3.frac (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697) (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731) := by simp only [q11EdgeS005G023082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P05LogH2 = N3.frac (19592432458485263966968151789166983416158399653415953818195042536873270944) (97852366074888754409225770675820822330180814027434374955089685150665609095) := by simp only [q11EdgeS005G023082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97852366074888754409225770675820822330180814027434374955089685150665609095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8225803062517952433025 : Int) * (19592432458485263966968151789166983416158399653415953818195042536873270944 : Int) * (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) = (32232698183836844056423062924322213613165106008897552175327296449103512166615541897906967705120 : Int) * 5242815244917922458520449 * 97852366074888754409225770675820822330180814027434374955089685150665609095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH2) = N3.frac (32232698183836844056423062924322213613165106008897552175327296449103512166615541897906967705120) (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 + (32232698183836844056423062924322213613165106008897552175327296449103512166615541897906967705120 : Int) * 3) * (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) = (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697 : Int) * 3 * 102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH2)) = N3.frac (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697) (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697 : Int) * 102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 = (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697 : Int) * 102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH2)) = q11EdgeS005G023082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 1 4 q11EdgeS005G023082P05LogH2 q11EdgeS005G023082P05LogH1 q11EdgeS005G023082P05LogH2_exact hBridge32
theorem q11EdgeS005G023082P05LogH0_exact : hsum (q11EdgeS005G023082P05LogY ^ 2) 0 6 = q11EdgeS005G023082P05LogH0 := by
  have hBridge1 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge8 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P05LogH0 = N3.frac (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644) (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219) := by simp only [q11EdgeS005G023082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P05LogH1 = N3.frac (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697) (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731) := by simp only [q11EdgeS005G023082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8225803062517952433025 : Int) * (34233691138764909621414152951726070491247064211523771337613976100936026747150455006133128374230697 : Int) * (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) = (281599601410546084078731467952350340994643948573926927829480020992015307502548130597706170816548394415481666223791568425 : Int) * 5242815244917922458520449 * 102604375321743218332073189666405244832901697316544621356315946413460769704951518392705664219576731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH1) = N3.frac (281599601410546084078731467952350340994643948573926927829480020992015307502548130597706170816548394415481666223791568425) (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 + (281599601410546084078731467952350340994643948573926927829480020992015307502548130597706170816548394415481666223791568425 : Int) * 1) * (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) = (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644 : Int) * 1 * 537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH1)) = N3.frac (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644) (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644 : Int) * 537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 = (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644 : Int) * 537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P05LogY ^ 2) * q11EdgeS005G023082P05LogH1)) = q11EdgeS005G023082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 0 5 q11EdgeS005G023082P05LogH1 q11EdgeS005G023082P05LogH0 q11EdgeS005G023082P05LogH1_exact hBridge32
theorem q11EdgeS005G023082P05LogP0_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P05LogP0 := by
  have hBridge1 : q11EdgeS005G023082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P05LogP1_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P05LogP1 := by
  have hBridge1 : q11EdgeS005G023082P05LogP1 = N3.frac (8225803062517952433025) (5242815244917922458520449) := by simp only [q11EdgeS005G023082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge10 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8225803062517952433025 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 1 * 5242815244917922458520449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogP0 * (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8225803062517952433025 : Int) * 5242815244917922458520449 = (8225803062517952433025 : Int) * 5242815244917922458520449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P05LogP0 * (q11EdgeS005G023082P05LogY ^ 2)) = q11EdgeS005G023082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 0 q11EdgeS005G023082P05LogP0 q11EdgeS005G023082P05LogP1 q11EdgeS005G023082P05LogP0_exact hBridge19
theorem q11EdgeS005G023082P05LogP2_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P05LogP2 := by
  have hBridge1 : q11EdgeS005G023082P05LogP2 = N3.frac (67663836023329725263363064567976517110650625) (27487111692343775253524517045705337414958151161601) := by simp only [q11EdgeS005G023082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P05LogP1 = N3.frac (8225803062517952433025) (5242815244917922458520449) := by simp only [q11EdgeS005G023082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge10 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge9.trans hBridge8
  have hInt11 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27487111692343775253524517045705337414958151161601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8225803062517952433025 : Int) * (8225803062517952433025 : Int) * (27487111692343775253524517045705337414958151161601 : Int) = (67663836023329725263363064567976517110650625 : Int) * 5242815244917922458520449 * 5242815244917922458520449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogP1 * (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (67663836023329725263363064567976517110650625) (27487111692343775253524517045705337414958151161601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27487111692343775253524517045705337414958151161601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27487111692343775253524517045705337414958151161601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67663836023329725263363064567976517110650625 : Int) * 27487111692343775253524517045705337414958151161601 = (67663836023329725263363064567976517110650625 : Int) * 27487111692343775253524517045705337414958151161601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P05LogP1 * (q11EdgeS005G023082P05LogY ^ 2)) = q11EdgeS005G023082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 1 q11EdgeS005G023082P05LogP1 q11EdgeS005G023082P05LogP2 q11EdgeS005G023082P05LogP1_exact hBridge19
theorem q11EdgeS005G023082P05LogP3_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P05LogP3 := by
  have hBridge1 : q11EdgeS005G023082P05LogP3 = N3.frac (556589389582418206003078924802928649779788911475740784359486890625) (144109848219381620129950680449845211068084471567676079479313899949162078849) := by simp only [q11EdgeS005G023082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P05LogP2 = N3.frac (67663836023329725263363064567976517110650625) (27487111692343775253524517045705337414958151161601) := by simp only [q11EdgeS005G023082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge10 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge9.trans hBridge8
  have hInt11 : (27487111692343775253524517045705337414958151161601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (144109848219381620129950680449845211068084471567676079479313899949162078849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67663836023329725263363064567976517110650625 : Int) * (8225803062517952433025 : Int) * (144109848219381620129950680449845211068084471567676079479313899949162078849 : Int) = (556589389582418206003078924802928649779788911475740784359486890625 : Int) * 27487111692343775253524517045705337414958151161601 * 5242815244917922458520449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogP2 * (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (556589389582418206003078924802928649779788911475740784359486890625) (144109848219381620129950680449845211068084471567676079479313899949162078849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144109848219381620129950680449845211068084471567676079479313899949162078849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (144109848219381620129950680449845211068084471567676079479313899949162078849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (556589389582418206003078924802928649779788911475740784359486890625 : Int) * 144109848219381620129950680449845211068084471567676079479313899949162078849 = (556589389582418206003078924802928649779788911475740784359486890625 : Int) * 144109848219381620129950680449845211068084471567676079479313899949162078849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P05LogP2 * (q11EdgeS005G023082P05LogY ^ 2)) = q11EdgeS005G023082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 2 q11EdgeS005G023082P05LogP2 q11EdgeS005G023082P05LogP3 q11EdgeS005G023082P05LogP2_exact hBridge19
theorem q11EdgeS005G023082P05LogP4_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P05LogP4 := by
  have hBridge1 : q11EdgeS005G023082P05LogP4 = N3.frac (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625) (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201) := by simp only [q11EdgeS005G023082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P05LogP3 = N3.frac (556589389582418206003078924802928649779788911475740784359486890625) (144109848219381620129950680449845211068084471567676079479313899949162078849) := by simp only [q11EdgeS005G023082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge10 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge9.trans hBridge8
  have hInt11 : (144109848219381620129950680449845211068084471567676079479313899949162078849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (556589389582418206003078924802928649779788911475740784359486890625 : Int) * (8225803062517952433025 : Int) * (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 : Int) = (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625 : Int) * 144109848219381620129950680449845211068084471567676079479313899949162078849 * 5242815244917922458520449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogP3 * (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625) (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625 : Int) * 755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 = (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625 : Int) * 755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P05LogP3 * (q11EdgeS005G023082P05LogY ^ 2)) = q11EdgeS005G023082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 3 q11EdgeS005G023082P05LogP3 q11EdgeS005G023082P05LogP4 q11EdgeS005G023082P05LogP3_exact hBridge19
theorem q11EdgeS005G023082P05LogP5_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P05LogP5 := by
  have hBridge1 : q11EdgeS005G023082P05LogP5 = N3.frac (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625) (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249) := by simp only [q11EdgeS005G023082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P05LogP4 = N3.frac (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625) (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201) := by simp only [q11EdgeS005G023082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge10 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge9.trans hBridge8
  have hInt11 : (755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4578394705392053408834786499633948623668891166529715279872325256175202194989810812890625 : Int) * (8225803062517952433025 : Int) * (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 : Int) = (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625 : Int) * 755541309187381880445266214816256802860457952967283120896508332680938395100097544528105345616883201 * 5242815244917922458520449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogP4 * (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625) (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625 : Int) * 3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 = (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625 : Int) * 3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P05LogP4 * (q11EdgeS005G023082P05LogY ^ 2)) = q11EdgeS005G023082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 4 q11EdgeS005G023082P05LogP4 q11EdgeS005G023082P05LogP5 q11EdgeS005G023082P05LogP4_exact hBridge19
theorem q11EdgeS005G023082P05LogP6_exact : (q11EdgeS005G023082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P05LogP6 := by
  have hBridge1 : q11EdgeS005G023082P05LogP6 = N3.frac (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625) (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801) := by simp only [q11EdgeS005G023082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P05LogP5 = N3.frac (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625) (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249) := by simp only [q11EdgeS005G023082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge10 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge9.trans hBridge8
  have hInt11 : (3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37660973189029931517867316790411919165468077593302036144869956536476302301816409226042705171714902251962890625 : Int) * (8225803062517952433025 : Int) * (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 : Int) = (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625 : Int) * 3961163493972851311290867495785094435719864579713706011485408230031750831395121878951237893342537405854012897181789303077249 * 5242815244917922458520449 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P05LogP5 * (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625) (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625 : Int) * 20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 = (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625 : Int) * 20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P05LogP5 * (q11EdgeS005G023082P05LogY ^ 2)) = q11EdgeS005G023082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05LogY ^ 2) 5 q11EdgeS005G023082P05LogP5 q11EdgeS005G023082P05LogP6 q11EdgeS005G023082P05LogP5_exact hBridge19
def q11EdgeS005G023082P05LogPositive : QI := ⟨((43574658219 : Rat) / 549755813888), ((10893664555 : Rat) / 137438953472)⟩
theorem q11EdgeS005G023082P05LogPositive_exact : logPos q11EdgeS005G023082P05LogArgument q11EdgeS005G023082P05LogK = q11EdgeS005G023082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P05LogArgument q11EdgeS005G023082P05LogK q11EdgeS005G023082P05LogDown q11EdgeS005G023082P05LogUp q11EdgeS005G023082P05LogY q11EdgeS005G023082P05LogH0 q11EdgeS005G023082P05LogP6 q11EdgeS005G023082P05LogPositive
    q11EdgeS005G023082P05LogDown_exact q11EdgeS005G023082P05LogUp_exact q11EdgeS005G023082P05LogY_exact q11EdgeS005G023082P05LogH0_exact q11EdgeS005G023082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P05LogDown = N3.frac (1190207840831) (1099511627776) := by simp only [q11EdgeS005G023082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P05LogUp = N3.frac (18596997513) (17179869184) := by simp only [q11EdgeS005G023082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P05LogY = N3.frac (90696213055) (2289719468607) := by simp only [q11EdgeS005G023082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P05LogH0 = N3.frac (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644) (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219) := by simp only [q11EdgeS005G023082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P05LogP6 = N3.frac (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625) (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801) := by simp only [q11EdgeS005G023082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1190207840831 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2289719468607 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2289719468607 ≤ (90696213055 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G023082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90696213055 : Int) * (538217382733526156259381724722718261364679957243027829722144177926538424509309223049901617612395702275824640542763079640644 : Int) * (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) = (48814278414304366559516106748025016231470188454001942457773849812653157087940343124610394007762981022574539974485231109475781061407420 : Int) * 2289719468607 * 537935783132115610175302993254765911023685313294453902794314697905546409201806674919303911441579153881409158876539288072219 := by decide +kernel
  have hBridge21 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0) = N3.frac (48814278414304366559516106748025016231470188454001942457773849812653157087940343124610394007762981022574539974485231109475781061407420) (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (48814278414304366559516106748025016231470188454001942457773849812653157087940343124610394007762981022574539974485231109475781061407420 : Int) * (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) = (97628556828608733119032213496050032462940376908003884915547699625306314175880686249220788015525962045149079948970462218951562122814840 : Int) * 1 * 1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) = N3.frac (97628556828608733119032213496050032462940376908003884915547699625306314175880686249220788015525962045149079948970462218951562122814840) (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (47552088752910216737754885833239063900759299260472806954749583297550617063898236712118734492720515927194097449684756754385997043568457784349107856254044996902207 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90696213055 : Int) * (309791748595728908182670628433522884903326084853951297963726240134475567525012970110908351379753555071469525246550324531230712890625 : Int) * (47552088752910216737754885833239063900759299260472806954749583297550617063898236712118734492720515927194097449684756754385997043568457784349107856254044996902207 : Int) = (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * 2289719468607 * 20767648353813207909970160865089511592365063353650628741164047110973002596463762143313021292671959761029650237807978955453661635027896426955293164801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) = N3.frac (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375) (47552088752910216737754885833239063900759299260472806954749583297550617063898236712118734492720515927194097449684756754385997043568457784349107856254044996902207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2289719468607 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (90696213055 : Int) * (90696213055 : Int) * (5242815244917922458520449 : Int) = (8225803062517952433025 : Int) * 2289719468607 * 2289719468607 := by decide +kernel
  have hBridge36 : (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) = N3.frac (8225803062517952433025) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G023082P05LogY ^ 2) = (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogY) := pow_two q11EdgeS005G023082P05LogY
  have hBridge38 : (q11EdgeS005G023082P05LogY ^ 2) = N3.frac (8225803062517952433025) (5242815244917922458520449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5242815244917922458520449 - (8225803062517952433025 : Int) * 1) * (5242815244917922458520449 : Int) = (5234589441855404506087424 : Int) * 1 * 5242815244917922458520449 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2)) = N3.frac (5234589441855404506087424) (5242815244917922458520449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47552088752910216737754885833239063900759299260472806954749583297550617063898236712118734492720515927194097449684756754385997043568457784349107856254044996902207 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5242815244917922458520449 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (47477481104343547104007870022408915298397027436684453350064333097591137128885645277346608521378411930953862647417465387929661422029223923606801168184414287429632 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5234589441855404506087424 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * 5242815244917922458520449 * (47477481104343547104007870022408915298397027436684453350064333097591137128885645277346608521378411930953862647417465387929661422029223923606801168184414287429632 : Int) = (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * 47552088752910216737754885833239063900759299260472806954749583297550617063898236712118734492720515927194097449684756754385997043568457784349107856254044996902207 * (5234589441855404506087424 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))) = N3.frac (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375) (47477481104343547104007870022408915298397027436684453350064333097591137128885645277346608521378411930953862647417465387929661422029223923606801168184414287429632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47477481104343547104007870022408915298397027436684453350064333097591137128885645277346608521378411930953862647417465387929661422029223923606801168184414287429632 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * (23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 : Int) = (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * 1 * 47477481104343547104007870022408915298397027436684453350064333097591137128885645277346608521378411930953862647417465387929661422029223923606801168184414287429632 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2)))) = N3.frac (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375) (23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G023082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G023082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G023082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((18596997513 : Int) * 1099511627776 - (1190207840831 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G023082P05LogUp - q11EdgeS005G023082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1190207840831 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1190207840831 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1190207840831 : Int) = (1 : Int) * 1099511627776 * (1190207840831 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G023082P05LogUp - q11EdgeS005G023082P05LogDown) / q11EdgeS005G023082P05LogDown) = N3.frac (1) (1190207840831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((97628556828608733119032213496050032462940376908003884915547699625306314175880686249220788015525962045149079948970462218951562122814840 : Int) * 23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 - (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * 1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933) * (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) = (20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355 : Int) * 1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 * 23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) = N3.frac (20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355) (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G023082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355 : Int) * 1 + (0 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) * (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) = (20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogK : Rat) * L2.lo)) = N3.frac (20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355) (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((97628556828608733119032213496050032462940376908003884915547699625306314175880686249220788015525962045149079948970462218951562122814840 : Int) * 23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 + (28096938433319226119558028175297532473410305670052975478711902736930487922940615378817290816316931644155675813700829637463893737687659912109375 : Int) * 1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933) * (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) = (20697339218343933264907044501588188844784890289386778719739162851186033518913797401601454112241466452763961770569375925482588889082416432165347551285366218375605 : Int) * 1231722035497958149006284331830519107159330978947367302826455482509017459955537754720574146712349207550268860759132375803879382119328933 * 23738740552171773552003935011204457649198513718342226675032166548795568564442822638673304260689205965476931323708732693964830711014611961803400584092207143714816 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) = N3.frac (20697339218343933264907044501588188844784890289386778719739162851186033518913797401601454112241466452763961770569375925482588889082416432165347551285366218375605) (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1190207840831 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((20697339218343933264907044501588188844784890289386778719739162851186033518913797401601454112241466452763961770569375925482588889082416432165347551285366218375605 : Int) * 1190207840831 + (1 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) * (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) = (20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 * 1190207840831 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogUp - q11EdgeS005G023082P05LogDown) / q11EdgeS005G023082P05LogDown)) = N3.frac (20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901) (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G023082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901 : Int) * 1 + (0 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) * (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Int) = (20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogUp - q11EdgeS005G023082P05LogDown) / q11EdgeS005G023082P05LogDown)) + ((q11EdgeS005G023082P05LogK : Rat) * L2.hi)) = N3.frac (20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901) (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Nat) := by decide +kernel
  have hInt113 : (87149316438 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 ≤ (20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (20697339218343932646774398968565214214508270432841064304712438110020572987251937189130719807547928118783563811596879754057720987664164407959685322156848151969355 : Int) * 1099511627776 < ((87149316438 : Int)+1) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogK : Rat) * L2.lo))) = N3.frac (87149316438) 1099511627776 := root129_rdn_cert (87149316438 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 : Nat) := by decide +kernel
  have hInt117 : ((87149316440 : Int)-1) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 < (20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (20697339218563328682342348840688581074877092581496166560907192123632030435413799465608501262792541771474379335766971370561823323273985295472420882420253943742901 : Int) * 1099511627776 ≤ (87149316440 : Int) * 261126146073889509072043285123249034141183650901764493425353832036751254208871049025406346867581265620246244560796059633613137821160731579837406425014278580862976 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogUp - q11EdgeS005G023082P05LogDown) / q11EdgeS005G023082P05LogDown)) + ((q11EdgeS005G023082P05LogK : Rat) * L2.hi))) = N3.frac (87149316440) 1099511627776 := root129_rup_cert (87149316440 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G023082P05LogPositive.lo = N3.frac (43574658219) (549755813888) := by simp only [q11EdgeS005G023082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G023082P05LogPositive.hi = N3.frac (10893664555) (137438953472) := by simp only [q11EdgeS005G023082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (87149316438 : Int) * 549755813888 = (43574658219 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogK : Rat) * L2.lo))) = q11EdgeS005G023082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (87149316440 : Int) * 137438953472 = (10893664555 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P05LogY * q11EdgeS005G023082P05LogP6) / ((1 : Rat) - (q11EdgeS005G023082P05LogY ^ 2))))) + ((q11EdgeS005G023082P05LogUp - q11EdgeS005G023082P05LogDown) / q11EdgeS005G023082P05LogDown)) + ((q11EdgeS005G023082P05LogK : Rat) * L2.hi))) = q11EdgeS005G023082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G023082P05LogValue : QI := ⟨((43574658219 : Rat) / 549755813888), ((10893664555 : Rat) / 137438953472)⟩
theorem q11EdgeS005G023082P05LogValue_exact : logI q11EdgeS005G023082P05LogArgument = q11EdgeS005G023082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P05LogArgument q11EdgeS005G023082P05LogK q11EdgeS005G023082P05LogPositive q11EdgeS005G023082P05LogValue q11EdgeS005G023082P05LogK_exact q11EdgeS005G023082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P05LogArgument = N3.frac (280771619330264724808176239095977994112703289) (259376261533722188311573965313257295506250000) := by simp only [q11EdgeS005G023082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259376261533722188311573965313257295506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259376261533722188311573965313257295506250000 < (280771619330264724808176239095977994112703289 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P05LogPositive.lo = N3.frac (43574658219) (549755813888) := by simp only [q11EdgeS005G023082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P05LogPositive.hi = N3.frac (10893664555) (137438953472) := by simp only [q11EdgeS005G023082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P05LogValue.lo = N3.frac (43574658219) (549755813888) := by simp only [q11EdgeS005G023082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P05LogValue.hi = N3.frac (10893664555) (137438953472) := by simp only [q11EdgeS005G023082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (43574658219 : Int) * 549755813888 = (43574658219 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P05LogPositive.lo = q11EdgeS005G023082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10893664555 : Int) * 137438953472 = (10893664555 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P05LogPositive.hi = q11EdgeS005G023082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P05AtanMagnitude : Rat := ((10119512670825074548267 : Rat) / 13355413982175000000000)
def q11EdgeS005G023082P05AtanReduced : Rat := ((10119512670825074548267 : Rat) / 13355413982175000000000)
def q11EdgeS005G023082P05AtanRatio : Rat := ((411808736775298193068 : Rat) / 83780193941175223644801)
def q11EdgeS005G023082P05AtanDown : Rat := ((675560167 : Rat) / 137438953472)
def q11EdgeS005G023082P05AtanUp : Rat := ((5404481337 : Rat) / 1099511627776)
def q11EdgeS005G023082P05AtanIndex : Nat := 3
theorem q11EdgeS005G023082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P05AtanArgument = q11EdgeS005G023082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P05AtanArgument = N3.frac (-10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10119512670825074548267 : Int) * 1 < (0 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P05AtanArgument) = N3.frac (10119512670825074548267) (13355413982175000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10119512670825074548267) (13355413982175000000000))
  have hBridge8 : q11EdgeS005G023082P05AtanMagnitude = N3.frac (10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10119512670825074548267 : Int) * 13355413982175000000000 = (10119512670825074548267 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P05AtanArgument) = q11EdgeS005G023082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P05AtanMagnitude = q11EdgeS005G023082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P05AtanMagnitude = N3.frac (10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (10119512670825074548267 : Int) * 1 ≤ (1 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P05AtanReduced = N3.frac (10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10119512670825074548267 : Int) * 13355413982175000000000 = (10119512670825074548267 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P05AtanMagnitude = q11EdgeS005G023082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P05AtanIndex_exact : atIdx q11EdgeS005G023082P05AtanReduced = q11EdgeS005G023082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P05AtanReduced = N3.frac (10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 13355413982175000000000 ≤ (10119512670825074548267 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 13355413982175000000000 ≤ (10119512670825074548267 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 13355413982175000000000 ≤ (10119512670825074548267 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G023082P05AtanIndex]
theorem q11EdgeS005G023082P05AtanRatio_exact : (q11EdgeS005G023082P05AtanReduced - (q11EdgeS005G023082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P05AtanReduced * ((q11EdgeS005G023082P05AtanIndex : Rat) / 4)) = q11EdgeS005G023082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P05AtanReduced = N3.frac (10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G023082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G023082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10119512670825074548267 : Int) * 4 - (3 : Int) * 13355413982175000000000) * (13355413982175000000000 : Int) = (102952184193824548267 : Int) * 13355413982175000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P05AtanReduced - ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (102952184193824548267) (13355413982175000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17807218642900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10119512670825074548267 : Int) * (3 : Int) * (17807218642900000000000 : Int) = (10119512670825074548267 : Int) * 13355413982175000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P05AtanReduced * ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10119512670825074548267) (17807218642900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17807218642900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17807218642900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 17807218642900000000000 + (10119512670825074548267 : Int) * 1) * (17807218642900000000000 : Int) = (27926731313725074548267 : Int) * 1 * 17807218642900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P05AtanReduced * ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (27926731313725074548267) (17807218642900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13355413982175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17807218642900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83780193941175223644801 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27926731313725074548267 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (102952184193824548267 : Int) * 17807218642900000000000 * (83780193941175223644801 : Int) = (411808736775298193068 : Int) * 13355413982175000000000 * (27926731313725074548267 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P05AtanReduced - ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P05AtanReduced * ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (411808736775298193068) (83780193941175223644801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P05AtanRatio = N3.frac (411808736775298193068) (83780193941175223644801) := by simp only [q11EdgeS005G023082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (83780193941175223644801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (83780193941175223644801 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (411808736775298193068 : Int) * 83780193941175223644801 = (411808736775298193068 : Int) * 83780193941175223644801 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P05AtanReduced - ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P05AtanReduced * ((q11EdgeS005G023082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P05AtanDown_exact : rdn q11EdgeS005G023082P05AtanRatio = q11EdgeS005G023082P05AtanDown := by
  have hBridge1 : q11EdgeS005G023082P05AtanRatio = N3.frac (411808736775298193068) (83780193941175223644801) := by simp only [q11EdgeS005G023082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (83780193941175223644801 : Nat) := by decide +kernel
  have hInt3 : (5404481336 : Int) * 83780193941175223644801 ≤ (411808736775298193068 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (411808736775298193068 : Int) * 1099511627776 < ((5404481336 : Int)+1) * 83780193941175223644801 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P05AtanRatio) = N3.frac (5404481336) 1099511627776 := root129_rdn_cert (5404481336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5404481336 : Int) * 137438953472 = (675560167 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P05AtanRatio) = q11EdgeS005G023082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P05AtanUp_exact : rup q11EdgeS005G023082P05AtanRatio = q11EdgeS005G023082P05AtanUp := by
  have hBridge1 : q11EdgeS005G023082P05AtanRatio = N3.frac (411808736775298193068) (83780193941175223644801) := by simp only [q11EdgeS005G023082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (83780193941175223644801 : Nat) := by decide +kernel
  have hInt3 : ((5404481337 : Int)-1) * 83780193941175223644801 < (411808736775298193068 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (411808736775298193068 : Int) * 1099511627776 ≤ (5404481337 : Int) * 83780193941175223644801 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P05AtanRatio) = N3.frac (5404481337) 1099511627776 := root129_rup_cert (5404481337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P05AtanUp = N3.frac (5404481337) (1099511627776) := by simp only [q11EdgeS005G023082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (5404481337 : Int) * 1099511627776 = (5404481337 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P05AtanRatio) = q11EdgeS005G023082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P05AtanH0 : Rat := ((8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G023082P05AtanH1 : Rat := ((147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G023082P05AtanH2 : Rat := ((4670730154623067877419282439946635335694291643322418286982723920294997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G023082P05AtanH3 : Rat := ((35323716605722043520765649823757797532853522015 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G023082P05AtanH4 : Rat := ((207780017812411255791623 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G023082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P05AtanP1 : Rat := ((456381539237067889 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G023082P05AtanP2 : Rat := ((208284109356395337114803525994916321 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G023082P05AtanP3 : Rat := ((95057022426693477562243644095436239311569455951116369 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G023082P05AtanP4 : Rat := ((43382270210386851612440602560993420582758752600055781451521535792175041 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G023082P05AtanP5 : Rat := ((19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G023082P05AtanP6 : Rat := ((9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G023082P05AtanH6_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 6 0 = q11EdgeS005G023082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P05AtanH5_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 5 1 = q11EdgeS005G023082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-456381539237067889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH6)) = q11EdgeS005G023082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P05AtanDown ^ 2) 5 0 q11EdgeS005G023082P05AtanH6 q11EdgeS005G023082P05AtanH5 q11EdgeS005G023082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80fe6f4e5b9c2037 : q11EdgeS005G023082P05AtanH4 = N3.frac (207780017812411255791623) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanH4_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 4 2 = q11EdgeS005G023082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH4 = N3.frac (207780017812411255791623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_80fe6f4e5b9c2037
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-456381539237067889 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-456381539237067889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH5) = N3.frac (-456381539237067889) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-456381539237067889 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207780017812411255791623 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH5)) = N3.frac (207780017812411255791623) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207780017812411255791623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207780017812411255791623 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH5)) = q11EdgeS005G023082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P05AtanDown ^ 2) 4 1 q11EdgeS005G023082P05AtanH5 q11EdgeS005G023082P05AtanH4 q11EdgeS005G023082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4d0c83791a31e26 : q11EdgeS005G023082P05AtanH3 = N3.frac (35323716605722043520765649823757797532853522015) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanH3_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 3 3 = q11EdgeS005G023082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH3 = N3.frac (35323716605722043520765649823757797532853522015) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e4d0c83791a31e26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P05AtanH4 = N3.frac (207780017812411255791623) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_80fe6f4e5b9c2037
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-456381539237067889 : Int) * (207780017812411255791623 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-94826964351933632418274302458156088493847 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH4) = N3.frac (-94826964351933632418274302458156088493847) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-94826964351933632418274302458156088493847 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323716605722043520765649823757797532853522015 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH4)) = N3.frac (35323716605722043520765649823757797532853522015) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323716605722043520765649823757797532853522015 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323716605722043520765649823757797532853522015 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH4)) = q11EdgeS005G023082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P05AtanDown ^ 2) 3 2 q11EdgeS005G023082P05AtanH4 q11EdgeS005G023082P05AtanH3 q11EdgeS005G023082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_59377b6bd5993813 : q11EdgeS005G023082P05AtanH2 = N3.frac (4670730154623067877419282439946635335694291643322418286982723920294997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanH2_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 2 4 = q11EdgeS005G023082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH2 = N3.frac (4670730154623067877419282439946635335694291643322418286982723920294997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_59377b6bd5993813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P05AtanH3 = N3.frac (35323716605722043520765649823757797532853522015) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e4d0c83791a31e26
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-456381539237067889 : Int) * (35323716605722043520765649823757797532853522015 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-16121092156093401355584775903135702668725576547179073695311076335 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH3) = N3.frac (-16121092156093401355584775903135702668725576547179073695311076335) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-16121092156093401355584775903135702668725576547179073695311076335 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670730154623067877419282439946635335694291643322418286982723920294997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH3)) = N3.frac (4670730154623067877419282439946635335694291643322418286982723920294997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670730154623067877419282439946635335694291643322418286982723920294997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670730154623067877419282439946635335694291643322418286982723920294997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH3)) = q11EdgeS005G023082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P05AtanDown ^ 2) 2 3 q11EdgeS005G023082P05AtanH3 q11EdgeS005G023082P05AtanH2 q11EdgeS005G023082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2bbf1d2e706775d0 : q11EdgeS005G023082P05AtanH1 = N3.frac (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanH1_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 1 5 = q11EdgeS005G023082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH1 = N3.frac (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2bbf1d2e706775d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P05AtanH2 = N3.frac (4670730154623067877419282439946635335694291643322418286982723920294997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_59377b6bd5993813
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-456381539237067889 : Int) * (4670730154623067877419282439946635335694291643322418286982723920294997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-2131635017327863820643209760622020568308860565380176400247705858826334604114522196051333 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH2) = N3.frac (-2131635017327863820643209760622020568308860565380176400247705858826334604114522196051333) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-2131635017327863820643209760622020568308860565380176400247705858826334604114522196051333 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH2)) = N3.frac (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH2)) = q11EdgeS005G023082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P05AtanDown ^ 2) 1 4 q11EdgeS005G023082P05AtanH2 q11EdgeS005G023082P05AtanH1 q11EdgeS005G023082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43e79f4d39911568 : q11EdgeS005G023082P05AtanH0 = N3.frac (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanH0_exact : hsum (-q11EdgeS005G023082P05AtanDown ^ 2) 0 6 = q11EdgeS005G023082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge8 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (-456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P05AtanH0 = N3.frac (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_43e79f4d39911568
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P05AtanH1 = N3.frac (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2bbf1d2e706775d0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-456381539237067889 : Int) * (147046402906628386488682779922291363980334565807194392916396140981910573742061753955417946747 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-67109263697801116648909708876081782126583452579732707340998724896311905435103059207022390442464236381025707083 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH1) = N3.frac (-67109263697801116648909708876081782126583452579732707340998724896311905435103059207022390442464236381025707083) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-67109263697801116648909708876081782126583452579732707340998724896311905435103059207022390442464236381025707083 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH1)) = N3.frac (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P05AtanDown ^ 2)) * q11EdgeS005G023082P05AtanH1)) = q11EdgeS005G023082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P05AtanDown ^ 2) 0 5 q11EdgeS005G023082P05AtanH1 q11EdgeS005G023082P05AtanH0 q11EdgeS005G023082P05AtanH1_exact hBridge33
theorem q11EdgeS005G023082P05AtanP0_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e27a83622fda142 : q11EdgeS005G023082P05AtanP1 = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanP1_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP1 = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2e27a83622fda142
  have hBridge2 : q11EdgeS005G023082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge10 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (456381539237067889 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P05AtanP0 * (q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (456381539237067889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (456381539237067889 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P05AtanP0 * (q11EdgeS005G023082P05AtanDown ^ 2)) = q11EdgeS005G023082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05AtanDown ^ 2) 0 q11EdgeS005G023082P05AtanP0 q11EdgeS005G023082P05AtanP1 q11EdgeS005G023082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f430b940ad762436 : q11EdgeS005G023082P05AtanP2 = N3.frac (208284109356395337114803525994916321) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanP2_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP2 = N3.frac (208284109356395337114803525994916321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f430b940ad762436
  have hBridge2 : q11EdgeS005G023082P05AtanP1 = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2e27a83622fda142
  have hBridge3 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge10 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (456381539237067889 : Int) * (456381539237067889 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (208284109356395337114803525994916321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P05AtanP1 * (q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (208284109356395337114803525994916321) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208284109356395337114803525994916321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (208284109356395337114803525994916321 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P05AtanP1 * (q11EdgeS005G023082P05AtanDown ^ 2)) = q11EdgeS005G023082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05AtanDown ^ 2) 1 q11EdgeS005G023082P05AtanP1 q11EdgeS005G023082P05AtanP2 q11EdgeS005G023082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_73a22f483aebcf0e : q11EdgeS005G023082P05AtanP3 = N3.frac (95057022426693477562243644095436239311569455951116369) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanP3_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP3 = N3.frac (95057022426693477562243644095436239311569455951116369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_73a22f483aebcf0e
  have hBridge2 : q11EdgeS005G023082P05AtanP2 = N3.frac (208284109356395337114803525994916321) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f430b940ad762436
  have hBridge3 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge10 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208284109356395337114803525994916321 : Int) * (456381539237067889 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (95057022426693477562243644095436239311569455951116369 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P05AtanP2 * (q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (95057022426693477562243644095436239311569455951116369) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95057022426693477562243644095436239311569455951116369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (95057022426693477562243644095436239311569455951116369 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P05AtanP2 * (q11EdgeS005G023082P05AtanDown ^ 2)) = q11EdgeS005G023082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05AtanDown ^ 2) 2 q11EdgeS005G023082P05AtanP2 q11EdgeS005G023082P05AtanP3 q11EdgeS005G023082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac545612e46be1ef : q11EdgeS005G023082P05AtanP4 = N3.frac (43382270210386851612440602560993420582758752600055781451521535792175041) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanP4_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP4 = N3.frac (43382270210386851612440602560993420582758752600055781451521535792175041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ac545612e46be1ef
  have hBridge2 : q11EdgeS005G023082P05AtanP3 = N3.frac (95057022426693477562243644095436239311569455951116369) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_73a22f483aebcf0e
  have hBridge3 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge10 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95057022426693477562243644095436239311569455951116369 : Int) * (456381539237067889 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (43382270210386851612440602560993420582758752600055781451521535792175041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P05AtanP3 * (q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (43382270210386851612440602560993420582758752600055781451521535792175041) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43382270210386851612440602560993420582758752600055781451521535792175041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (43382270210386851612440602560993420582758752600055781451521535792175041 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P05AtanP3 * (q11EdgeS005G023082P05AtanDown ^ 2)) = q11EdgeS005G023082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05AtanDown ^ 2) 3 q11EdgeS005G023082P05AtanP3 q11EdgeS005G023082P05AtanP4 q11EdgeS005G023082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2f38184c24b708b : q11EdgeS005G023082P05AtanP5 = N3.frac (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanP5_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP5 = N3.frac (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a2f38184c24b708b
  have hBridge2 : q11EdgeS005G023082P05AtanP4 = N3.frac (43382270210386851612440602560993420582758752600055781451521535792175041) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ac545612e46be1ef
  have hBridge3 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge10 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43382270210386851612440602560993420582758752600055781451521535792175041 : Int) * (456381539237067889 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P05AtanP4 * (q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P05AtanP4 * (q11EdgeS005G023082P05AtanDown ^ 2)) = q11EdgeS005G023082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05AtanDown ^ 2) 4 q11EdgeS005G023082P05AtanP4 q11EdgeS005G023082P05AtanP5 q11EdgeS005G023082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3e4d602911df9143 : q11EdgeS005G023082P05AtanP6 = N3.frac (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanP6_exact : (q11EdgeS005G023082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P05AtanP6 = N3.frac (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3e4d602911df9143
  have hBridge2 : q11EdgeS005G023082P05AtanP5 = N3.frac (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a2f38184c24b708b
  have hBridge3 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (675560167 : Int) * (675560167 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (456381539237067889 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P05AtanDown ^ 2) = (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanDown) := pow_two q11EdgeS005G023082P05AtanDown
  have hBridge10 : (q11EdgeS005G023082P05AtanDown ^ 2) = N3.frac (456381539237067889) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19798867254214748343054270527991058441456420337777476299861537787433995697256978688358449 : Int) * (456381539237067889 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P05AtanP5 * (q11EdgeS005G023082P05AtanDown ^ 2)) = N3.frac (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P05AtanP5 * (q11EdgeS005G023082P05AtanDown ^ 2)) = q11EdgeS005G023082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P05AtanDown ^ 2) 5 q11EdgeS005G023082P05AtanP5 q11EdgeS005G023082P05AtanP6 q11EdgeS005G023082P05AtanP5_exact hBridge19
def q11EdgeS005G023082P05AtanSeries : QI := ⟨((1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473 : Rat) / (45045 * 2 ^ 481)), ((1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G023082P05AtanShifted : QI := ⟨((17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G023082P05AtanPositive : QI := ⟨((17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G023082P05AtanValue : QI := ⟨((-356470694709 : Rat) / 549755813888), ((-89117673677 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_46d158ba368ea9c2 : q11EdgeS005G023082P05AtanSeries.lo = N3.frac (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34f3475249d4c344 : q11EdgeS005G023082P05AtanSeries.hi = N3.frac (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanSeries_exact : atser q11EdgeS005G023082P05AtanRatio = q11EdgeS005G023082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P05AtanRatio q11EdgeS005G023082P05AtanDown q11EdgeS005G023082P05AtanUp q11EdgeS005G023082P05AtanH0 q11EdgeS005G023082P05AtanP6 q11EdgeS005G023082P05AtanSeries
    q11EdgeS005G023082P05AtanDown_exact q11EdgeS005G023082P05AtanUp_exact q11EdgeS005G023082P05AtanH0_exact q11EdgeS005G023082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P05AtanDown = N3.frac (675560167) (137438953472) := by simp only [q11EdgeS005G023082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P05AtanUp = N3.frac (5404481337) (1099511627776) := by simp only [q11EdgeS005G023082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P05AtanH0 = N3.frac (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_43e79f4d39911568
  have hBridge7 : q11EdgeS005G023082P05AtanP6 = N3.frac (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3e4d602911df9143
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (675560167 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (675560167 : Int) * (8332937741231106304751690564595177985271175209281964499741440534826826462645213991700951215718458457113409378737077 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (5629400812066688960832804971350242727124518664668783887533399024528180201184620025984231217349614820270097177838985987211859 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanH0) = N3.frac (5629400812066688960832804971350242727124518664668783887533399024528180201184620025984231217349614820270097177838985987211859) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (675560167 : Int) * (9035837512628906749848724686441025556256578150777488128240407360491487572794226099067025366440137379744161 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) = N3.frac (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) / (13 : Rat)) = N3.frac (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((5629400812066688960832804971350242727124518664668783887533399024528180201184620025984231217349614820270097177838985987211859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanH0) - ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) / (13 : Rat))) = N3.frac (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((5629400812066688960832804971350242727124518664668783887533399024528180201184620025984231217349614820270097177838985987211859 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (6104251899016448852955231673909121860435961830387791059754607012601658546755292040121478200745535403762907822434887 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1382372873104230517616413874314837433139943748453850472370268236817096128263065999126898794540830524959303624255609213365529903233658397055318768383 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanH0) + ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) / (13 : Rat))) = N3.frac (1382372873104230517616413874314837433139943748453850472370268236817096128263065999126898794540830524959303624255609213365529903233658397055318768383) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((5404481337 : Int) * 137438953472 - (675560167 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P05AtanUp - q11EdgeS005G023082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1382372873104230517616413874314837433139943748453850472370268236817096128263065999126898794540830524959303624255609213365529903233658397055318768383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanH0) + ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P05AtanUp - q11EdgeS005G023082P05AtanDown)) = N3.frac (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P05AtanSeries.lo = N3.frac (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46d158ba368ea9c2
  have hBridge52 : q11EdgeS005G023082P05AtanSeries.hi = N3.frac (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34f3475249d4c344
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanH0) - ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) / (13 : Rat))) = q11EdgeS005G023082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanH0) + ((q11EdgeS005G023082P05AtanDown * q11EdgeS005G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P05AtanUp - q11EdgeS005G023082P05AtanDown)) = q11EdgeS005G023082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1123bd69f99fbab4 : q11EdgeS005G023082P05AtanShifted.lo = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_565842bf9c857508 : q11EdgeS005G023082P05AtanShifted.hi = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanShifted_exact : atanS q11EdgeS005G023082P05AtanReduced = q11EdgeS005G023082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P05AtanReduced q11EdgeS005G023082P05AtanRatio q11EdgeS005G023082P05AtanIndex q11EdgeS005G023082P05AtanSeries q11EdgeS005G023082P05AtanShifted
    q11EdgeS005G023082P05AtanIndex_exact q11EdgeS005G023082P05AtanRatio_exact q11EdgeS005G023082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P05AtanSeries.lo = N3.frac (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46d158ba368ea9c2
  have hBridge9 : q11EdgeS005G023082P05AtanSeries.hi = N3.frac (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34f3475249d4c344
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1382372873104230517616413874272534967479759757902870716870078022324274912778478607082799367943501031230289450417567369434363342885581445845845001473 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G023082P05AtanSeries.lo) = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (1382372873360015285865598346071042831001780969156661215277770127640375237810658942353992618417613930267127685276582242941735059366596413698763668223 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G023082P05AtanSeries.hi) = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P05AtanShifted.lo = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1123bd69f99fbab4
  have hBridge21 : q11EdgeS005G023082P05AtanShifted.hi = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_565842bf9c857508
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G023082P05AtanSeries.lo) = q11EdgeS005G023082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G023082P05AtanSeries.hi) = q11EdgeS005G023082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_89d4977b1df8c941 : q11EdgeS005G023082P05AtanPositive.lo = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bef2d17ab4f32618 : q11EdgeS005G023082P05AtanPositive.hi = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P05AtanPositive_exact : atanP q11EdgeS005G023082P05AtanMagnitude = q11EdgeS005G023082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P05AtanMagnitude q11EdgeS005G023082P05AtanReduced q11EdgeS005G023082P05AtanShifted q11EdgeS005G023082P05AtanPositive
    q11EdgeS005G023082P05AtanReduced_exact q11EdgeS005G023082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P05AtanMagnitude = N3.frac (10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (10119512670825074548267 : Int) * 1 ≤ (1 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P05AtanShifted.lo = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1123bd69f99fbab4
  have hBridge10 : q11EdgeS005G023082P05AtanShifted.hi = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_565842bf9c857508
  have hBridge11 : q11EdgeS005G023082P05AtanPositive.lo = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89d4977b1df8c941
  have hBridge12 : q11EdgeS005G023082P05AtanPositive.hi = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bef2d17ab4f32618
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P05AtanShifted.lo = q11EdgeS005G023082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P05AtanShifted.hi = q11EdgeS005G023082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P05AtanValue_exact : atanI q11EdgeS005G023082P05AtanArgument = q11EdgeS005G023082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P05AtanArgument q11EdgeS005G023082P05AtanMagnitude q11EdgeS005G023082P05AtanPositive q11EdgeS005G023082P05AtanValue
    q11EdgeS005G023082P05AtanMagnitude_exact q11EdgeS005G023082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P05AtanArgument = N3.frac (-10119512670825074548267) (13355413982175000000000) := by simp only [q11EdgeS005G023082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (13355413982175000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10119512670825074548267 : Int) * 1 < (0 : Int) * 13355413982175000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P05AtanPositive.lo = N3.frac (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89d4977b1df8c941
  have hBridge10 : q11EdgeS005G023082P05AtanPositive.hi = N3.frac (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bef2d17ab4f32618
  have hBridge11 : (-q11EdgeS005G023082P05AtanPositive.hi) = N3.frac (-17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-712941389418 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17225569883770505772213247160596542279910459445279622811032870910254731462507145630192952993674590586284300822340662278169309219710370608117062523683851491919003648 rfl
  have hInt14 : (-17391161734330218572943050925390625156725843495719306637427462404351024262424269454455846075887605689765781478670898581055911430548558757431734586747827642717598927 : Int) * 1099511627776 < ((-712941389418 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9595407031395179893410235966240840273656588310218047456158200647042950341222167716349250606731101674628480723749227501555852154281317321345721476316148508080996351 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P05AtanPositive.hi)) = N3.frac (-712941389418) 1099511627776 := root129_rdn_cert (-712941389418 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P05AtanPositive.lo) = N3.frac (-17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-712941389416 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17225569913260481763185324290754677066228715017936096439037291483506374317688575036374803180257447482688227828309691133829011618574925333480960029701288196971692031 rfl
  have hInt19 : (-17391161734305825036515512740395310024236907137678892127569084631830120906252367581271275478198512521149155062303939498911254245498954104024678772493167314651417393 : Int) * 1099511627776 ≤ (-712941389416 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9595407001905203902438158836082705487338332737561573828153780073791307486040738310167400420148244778224553717780198645896149755416762595981823970298711803028307968 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P05AtanPositive.lo)) = N3.frac (-712941389416) 1099511627776 := root129_rup_cert (-712941389416 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P05AtanValue.lo = N3.frac (-356470694709) (549755813888) := by simp only [q11EdgeS005G023082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P05AtanValue.hi = N3.frac (-89117673677) (137438953472) := by simp only [q11EdgeS005G023082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-712941389418 : Int) * 549755813888 = (-356470694709 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P05AtanPositive.hi)) = q11EdgeS005G023082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-712941389416 : Int) * 137438953472 = (-89117673677 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P05AtanPositive.lo)) = q11EdgeS005G023082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P05 : EV := ⟨⟨((72271244513 : Rat) / 1099511627776), ((18067811129 : Rat) / 274877906944)⟩, ⟨((43574658219 : Rat) / 1099511627776), ((10893664555 : Rat) / 274877906944)⟩, ⟨((-356470694709 : Rat) / 549755813888), ((-89117673677 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G023082P05AtU_exact : edge q11EdgeS005G023082P05U q11EdgeS005G023082Y = q11EdgeS005G023082P05 := by
  refine q11Edge082_exact q11EdgeS005G023082P05U q11EdgeS005G023082Y q11EdgeS005G023082P05LogArgument q11EdgeS005G023082P05AtanArgument q11EdgeS005G023082P05LogValue q11EdgeS005G023082P05AtanValue q11EdgeS005G023082P05
    q11EdgeS005G023082P05LogArgument_exact q11EdgeS005G023082P05AtanArgument_exact q11EdgeS005G023082P05LogValue_exact q11EdgeS005G023082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P05U = N3.frac (-10119512670825074548267) (16105162573961251022500) := by simp only [q11EdgeS005G023082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (16105162573961251022500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10119512670825074548267 : Int) * 1 < (0 : Int) * 16105162573961251022500 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P05LogValue.lo = N3.frac (43574658219) (549755813888) := by simp only [q11EdgeS005G023082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P05LogValue.hi = N3.frac (10893664555) (137438953472) := by simp only [q11EdgeS005G023082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (43574658219 : Int) * (1099511627776 : Int) = (43574658219 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) = N3.frac (43574658219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (10893664555 : Int) * (274877906944 : Int) = (10893664555 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) = N3.frac (10893664555) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P05AtanValue.lo = N3.frac (-356470694709) (549755813888) := by simp only [q11EdgeS005G023082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P05AtanValue.hi = N3.frac (-89117673677) (137438953472) := by simp only [q11EdgeS005G023082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((10893664555 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-263984242389 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) - (1 : Rat)) = N3.frac (-263984242389) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10119512670825074548267 : Int) * (-263984242389 : Int) * (4426953379323312276024579850240000 : Int) = (2671391885753643248168710407889863 : Int) * 16105162573961251022500 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) - (1 : Rat))) = N3.frac (2671391885753643248168710407889863) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-356470694709 : Int) * (27668458620770701725153624064 : Int) = (-14877542813600669977537734375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.lo) = N3.frac (-14877542813600669977537734375) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2671391885753643248168710407889863 : Int) * 27668458620770701725153624064 + (-14877542813600669977537734375 : Int) * 4426953379323312276024579850240000) * (4426953379323312276024579850240000 : Int) = (290985035577536051762672907889863 : Int) * 4426953379323312276024579850240000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.lo)) = N3.frac (290985035577536051762672907889863) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((43574658219 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1055936969557 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1055936969557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16105162573961251022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10119512670825074548267 : Int) * (-1055936969557 : Int) * (17707813517293249104098319400960000 : Int) = (10685567543024692505345666706107719 : Int) * 16105162573961251022500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) - (1 : Rat))) = N3.frac (10685567543024692505345666706107719) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6917114655192675431288406016 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-89117673677 : Int) * (6917114655192675431288406016 : Int) = (-3719385703389733577210859375 : Int) * 6442065029584500409 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.hi) = N3.frac (-3719385703389733577210859375) (6917114655192675431288406016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6917114655192675431288406016 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10685567543024692505345666706107719 : Int) * 6917114655192675431288406016 + (-3719385703389733577210859375 : Int) * 17707813517293249104098319400960000) * (17707813517293249104098319400960000 : Int) = (1163940142346974547685866706107719 : Int) * 17707813517293249104098319400960000 * 6917114655192675431288406016 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.hi)) = N3.frac (1163940142346974547685866706107719) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4426953379323312276024579850240000 : Nat) := by decide +kernel
  have hInt79 : (72271244513 : Int) * 4426953379323312276024579850240000 ≤ (290985035577536051762672907889863 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (290985035577536051762672907889863 : Int) * 1099511627776 < ((72271244513 : Int)+1) * 4426953379323312276024579850240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.lo))) = N3.frac (72271244513) 1099511627776 := root129_rdn_cert (72271244513 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17707813517293249104098319400960000 : Nat) := by decide +kernel
  have hInt83 : ((72271244516 : Int)-1) * 17707813517293249104098319400960000 < (1163940142346974547685866706107719 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1163940142346974547685866706107719 : Int) * 1099511627776 ≤ (72271244516 : Int) * 17707813517293249104098319400960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.hi))) = N3.frac (72271244516) 1099511627776 := root129_rup_cert (72271244516 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P05.g.lo = N3.frac (72271244513) (1099511627776) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72271244513 : Int) * 1099511627776 = (72271244513 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.lo))) = q11EdgeS005G023082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P05.g.hi = N3.frac (18067811129) (274877906944) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (72271244516 : Int) * 274877906944 = (18067811129 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P05AtanValue.hi))) = q11EdgeS005G023082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P05.l.lo = N3.frac (43574658219) (1099511627776) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (43574658219 : Int) * 1099511627776 = (43574658219 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.lo) = q11EdgeS005G023082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P05.l.hi = N3.frac (10893664555) (274877906944) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (10893664555 : Int) * 274877906944 = (10893664555 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P05LogValue.hi) = q11EdgeS005G023082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P05.a.lo = N3.frac (-356470694709) (549755813888) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-356470694709 : Int) * 549755813888 = (-356470694709 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P05AtanValue.lo = q11EdgeS005G023082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P05.a.hi = N3.frac (-89117673677) (137438953472) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-89117673677 : Int) * 137438953472 = (-89117673677 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P05AtanValue.hi = q11EdgeS005G023082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P05_exact : edge (q11EdgeS005G023082X - pinnedEdge 5) q11EdgeS005G023082Y = q11EdgeS005G023082P05 := by
  rw [q11EdgeS005G023082P05U_exact]
  exact q11EdgeS005G023082P05AtU_exact

end Li2Lean.P0.Q11Data
end
