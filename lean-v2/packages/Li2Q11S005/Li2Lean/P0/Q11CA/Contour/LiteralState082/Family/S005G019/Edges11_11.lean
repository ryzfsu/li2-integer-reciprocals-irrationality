/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G019.Coordinates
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

def q11EdgeS005G019082F02U : Rat := ((989313666925840001629 : Rat) / 336019785482100605000)
def q11EdgeS005G019082F02LogArgument : Rat := ((1084399816296461559661157694944386722653641 : Rat) / 112909296235436908513360843341366025000000)
def q11EdgeS005G019082F02AtanArgument : Rat := ((989313666925840001629 : Rat) / 325051203243750000000)
theorem q11EdgeS005G019082F02U_exact : q11EdgeS005G019082X + frequencyEdge 2 = q11EdgeS005G019082F02U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 2 + (5 : Int) * 336019785482100605000) * (336019785482100605000 : Int) = (989313666925840001629 : Int) * 336019785482100605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X + frequencyEdge 2) = N3.frac (989313666925840001629) (336019785482100605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082F02U = N3.frac (989313666925840001629) (336019785482100605000) := by simp only [q11EdgeS005G019082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (989313666925840001629 : Int) * 336019785482100605000 = (989313666925840001629 : Int) * 336019785482100605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X + frequencyEdge 2) = q11EdgeS005G019082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082F02LogArgument_exact : q11EdgeS005G019082F02U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082F02LogArgument := by
  have hBridge1 : q11EdgeS005G019082F02U = N3.frac (989313666925840001629) (336019785482100605000) := by simp only [q11EdgeS005G019082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (989313666925840001629 : Int) * (989313666925840001629 : Int) * (112909296235436908513360843341366025000000 : Int) = (978741531566251889139243632444386722653641 : Int) * 336019785482100605000 * 336019785482100605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02U * q11EdgeS005G019082F02U) = N3.frac (978741531566251889139243632444386722653641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02U ^ 2) = (q11EdgeS005G019082F02U * q11EdgeS005G019082F02U) := pow_two q11EdgeS005G019082F02U
  have hBridge8 : (q11EdgeS005G019082F02U ^ 2) = N3.frac (978741531566251889139243632444386722653641) (112909296235436908513360843341366025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((978741531566251889139243632444386722653641 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 112909296235436908513360843341366025000000) * (112909296235436908513360843341366025000000 : Int) = (1084399816296461559661157694944386722653641 : Int) * 112909296235436908513360843341366025000000 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082F02U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (1084399816296461559661157694944386722653641) (112909296235436908513360843341366025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082F02LogArgument = N3.frac (1084399816296461559661157694944386722653641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1084399816296461559661157694944386722653641 : Int) * 112909296235436908513360843341366025000000 = (1084399816296461559661157694944386722653641 : Int) * 112909296235436908513360843341366025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082F02U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082F02AtanArgument_exact : q11EdgeS005G019082F02U / q11EdgeS005G019082Y = q11EdgeS005G019082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G019082F02U = N3.frac (989313666925840001629) (336019785482100605000) := by simp only [q11EdgeS005G019082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (989313666925840001629 : Int) * 67203957096420121 * (325051203243750000000 : Int) = (989313666925840001629 : Int) * 336019785482100605000 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02U / q11EdgeS005G019082Y) = N3.frac (989313666925840001629) (325051203243750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082F02AtanArgument = N3.frac (989313666925840001629) (325051203243750000000) := by simp only [q11EdgeS005G019082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (989313666925840001629 : Int) * 325051203243750000000 = (989313666925840001629 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F02U / q11EdgeS005G019082Y) = q11EdgeS005G019082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082F02LogK : Int := 3
def q11EdgeS005G019082F02LogDown : Rat := ((659993379049 : Rat) / 549755813888)
def q11EdgeS005G019082F02LogUp : Rat := ((1319986758099 : Rat) / 1099511627776)
def q11EdgeS005G019082F02LogY : Rat := ((110237565161 : Rat) / 1209749192937)
theorem q11EdgeS005G019082F02LogK_exact : logRed q11EdgeS005G019082F02LogArgument = q11EdgeS005G019082F02LogK := by
  have hBridge1 : q11EdgeS005G019082F02LogArgument = N3.frac (1084399816296461559661157694944386722653641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (112909296235436908513360843341366025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-29027540130823396463674346952685127188039 : Int) * 1084399816296461559661157694944386722653641 + (278785363428062581930698054397479606508979 : Int) * 112909296235436908513360843341366025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082F02LogArgument.num = (1084399816296461559661157694944386722653641 : Int) ∧ q11EdgeS005G019082F02LogArgument.den = (112909296235436908513360843341366025000000 : Nat) := N3.canonical hInt2 (-29027540130823396463674346952685127188039) (278785363428062581930698054397479606508979) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1084399816296461559661157694944386722653641 := by decide +kernel
  have hInt6 : (1084399816296461559661157694944386722653641 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1084399816296461559661157694944386722653641 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 112909296235436908513360843341366025000000 := by decide +kernel
  have hInt9 : (112909296235436908513360843341366025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 112909296235436908513360843341366025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (903274369883495268106886746730928200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1084399816296461559661157694944386722653641 : Int) * 1 * (903274369883495268106886746730928200000000 : Int) = (1084399816296461559661157694944386722653641 : Int) * 112909296235436908513360843341366025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F02LogArgument / pow2z (3 : Int)) = N3.frac (1084399816296461559661157694944386722653641) (903274369883495268106886746730928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (903274369883495268106886746730928200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1084399816296461559661157694944386722653641 : Int) * 3 ≤ (4 : Int) * 903274369883495268106886746730928200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (903274369883495268106886746730928200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 903274369883495268106886746730928200000000 ≤ (1084399816296461559661157694944386722653641 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1084399816296461559661157694944386722653641 : Int) - (Nat.log2 112909296235436908513360843341366025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G019082F02LogDown_exact : rdn (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK) = q11EdgeS005G019082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogArgument = N3.frac (1084399816296461559661157694944386722653641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903274369883495268106886746730928200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1084399816296461559661157694944386722653641 : Int) * 1 * (903274369883495268106886746730928200000000 : Int) = (1084399816296461559661157694944386722653641 : Int) * 112909296235436908513360843341366025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK) = N3.frac (1084399816296461559661157694944386722653641) (903274369883495268106886746730928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (903274369883495268106886746730928200000000 : Nat) := by decide +kernel
  have hInt17 : (1319986758098 : Int) * 903274369883495268106886746730928200000000 ≤ (1084399816296461559661157694944386722653641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1084399816296461559661157694944386722653641 : Int) * 1099511627776 < ((1319986758098 : Int)+1) * 903274369883495268106886746730928200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK)) = N3.frac (1319986758098) 1099511627776 := root129_rdn_cert (1319986758098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F02LogDown = N3.frac (659993379049) (549755813888) := by simp only [q11EdgeS005G019082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1319986758098 : Int) * 549755813888 = (659993379049 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK)) = q11EdgeS005G019082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F02LogUp_exact : rup (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK) = q11EdgeS005G019082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G019082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogArgument = N3.frac (1084399816296461559661157694944386722653641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (112909296235436908513360843341366025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (903274369883495268106886746730928200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1084399816296461559661157694944386722653641 : Int) * 1 * (903274369883495268106886746730928200000000 : Int) = (1084399816296461559661157694944386722653641 : Int) * 112909296235436908513360843341366025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK) = N3.frac (1084399816296461559661157694944386722653641) (903274369883495268106886746730928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (903274369883495268106886746730928200000000 : Nat) := by decide +kernel
  have hInt17 : ((1319986758099 : Int)-1) * 903274369883495268106886746730928200000000 < (1084399816296461559661157694944386722653641 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1084399816296461559661157694944386722653641 : Int) * 1099511627776 ≤ (1319986758099 : Int) * 903274369883495268106886746730928200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK)) = N3.frac (1319986758099) 1099511627776 := root129_rup_cert (1319986758099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082F02LogUp = N3.frac (1319986758099) (1099511627776) := by simp only [q11EdgeS005G019082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1319986758099 : Int) * 1099511627776 = (1319986758099 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082F02LogArgument / pow2z q11EdgeS005G019082F02LogK)) = q11EdgeS005G019082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082F02LogY_exact : logCoordinate q11EdgeS005G019082F02LogDown = q11EdgeS005G019082F02LogY := by
  have hBridge1 : q11EdgeS005G019082F02LogDown = N3.frac (659993379049) (549755813888) := by simp only [q11EdgeS005G019082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((659993379049 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (110237565161 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082F02LogDown - (1 : Rat)) = N3.frac (110237565161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((659993379049 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1209749192937 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082F02LogDown + (1 : Rat)) = N3.frac (1209749192937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (110237565161 : Int) * 549755813888 * (1209749192937 : Int) = (110237565161 : Int) * 549755813888 * (1209749192937 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082F02LogDown - (1 : Rat)) / (q11EdgeS005G019082F02LogDown + (1 : Rat))) = N3.frac (110237565161) (1209749192937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082F02LogDown = ((q11EdgeS005G019082F02LogDown - (1 : Rat)) / (q11EdgeS005G019082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082F02LogDown = N3.frac (110237565161) (1209749192937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (110237565161 : Int) * 1209749192937 = (110237565161 : Int) * 1209749192937 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082F02LogDown = q11EdgeS005G019082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082F02LogH0 : Rat := ((2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148 : Rat) / 2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865)
def q11EdgeS005G019082F02LogH1 : Rat := ((591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123 : Rat) / 1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585)
def q11EdgeS005G019082F02LogH2 : Rat := ((242799443898312610934807481331478232770018234497063780935458487977903478368 : Rat) / 1206792981702406409100111206159546599835961800723851341515537685603387660465)
def q11EdgeS005G019082F02LogH3 : Rat := ((23713125826582486724780463443793272225538250341655 : Rat) / 164919530349911835840834576338176840136746717109997)
def q11EdgeS005G019082F02LogH4 : Rat := ((1800866121653620316238772 : Rat) / 16098424207928951357545659)
def q11EdgeS005G019082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F02LogP1 : Rat := ((12152320772625720955921 : Rat) / 1463493109811722850685969)
def q11EdgeS005G019082F02LogP2 : Rat := ((147678900160790599524620456096702690024958241 : Rat) / 2141812082466387478452397095300997923853853468961)
def q11EdgeS005G019082F02LogP3 : Rat := ((1794641366102495525123350308577730340662117050155431073906626694961 : Rat) / 3134527225201055608052236899115705454119381300581432055884513469099708209)
def q11EdgeS005G019082F02LogP4 : Rat := ((21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081 : Rat) / 4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521)
def q11EdgeS005G019082F02LogP5 : Rat := ((265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601 : Rat) / 6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849)
def q11EdgeS005G019082F02LogP6 : Rat := ((3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521 : Rat) / 9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681)
theorem q11EdgeS005G019082F02LogH6_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 6 0 = q11EdgeS005G019082F02LogH6 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082F02LogH5_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 5 1 = q11EdgeS005G019082F02LogH5 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12152320772625720955921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1463493109811722850685969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH6)) = q11EdgeS005G019082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 5 0 q11EdgeS005G019082F02LogH6 q11EdgeS005G019082F02LogH5 q11EdgeS005G019082F02LogH6_exact hBridge32
theorem q11EdgeS005G019082F02LogH4_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 4 2 = q11EdgeS005G019082F02LogH4 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH4 = N3.frac (1800866121653620316238772) (16098424207928951357545659) := by simp only [q11EdgeS005G019082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16098424207928951357545659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12152320772625720955921 : Int) * (1 : Int) * (16098424207928951357545659 : Int) = (12152320772625720955921 : Int) * 1463493109811722850685969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH5) = N3.frac (12152320772625720955921) (16098424207928951357545659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16098424207928951357545659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16098424207928951357545659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16098424207928951357545659 + (12152320772625720955921 : Int) * 9) * (16098424207928951357545659 : Int) = (1800866121653620316238772 : Int) * 9 * 16098424207928951357545659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH5)) = N3.frac (1800866121653620316238772) (16098424207928951357545659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16098424207928951357545659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16098424207928951357545659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1800866121653620316238772 : Int) * 16098424207928951357545659 = (1800866121653620316238772 : Int) * 16098424207928951357545659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH5)) = q11EdgeS005G019082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 4 1 q11EdgeS005G019082F02LogH5 q11EdgeS005G019082F02LogH4 q11EdgeS005G019082F02LogH5_exact hBridge32
theorem q11EdgeS005G019082F02LogH3_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 3 3 = q11EdgeS005G019082F02LogH3 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH3 = N3.frac (23713125826582486724780463443793272225538250341655) (164919530349911835840834576338176840136746717109997) := by simp only [q11EdgeS005G019082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F02LogH4 = N3.frac (1800866121653620316238772) (16098424207928951357545659) := by simp only [q11EdgeS005G019082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16098424207928951357545659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23559932907130262262976368048310977162392388158571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12152320772625720955921 : Int) * (1800866121653620316238772 : Int) * (23559932907130262262976368048310977162392388158571 : Int) = (21884702778889208829156485068899294735123169012 : Int) * 1463493109811722850685969 * 16098424207928951357545659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH4) = N3.frac (21884702778889208829156485068899294735123169012) (23559932907130262262976368048310977162392388158571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23559932907130262262976368048310977162392388158571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (164919530349911835840834576338176840136746717109997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23559932907130262262976368048310977162392388158571 + (21884702778889208829156485068899294735123169012 : Int) * 7) * (164919530349911835840834576338176840136746717109997 : Int) = (23713125826582486724780463443793272225538250341655 : Int) * 7 * 23559932907130262262976368048310977162392388158571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH4)) = N3.frac (23713125826582486724780463443793272225538250341655) (164919530349911835840834576338176840136746717109997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164919530349911835840834576338176840136746717109997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (164919530349911835840834576338176840136746717109997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23713125826582486724780463443793272225538250341655 : Int) * 164919530349911835840834576338176840136746717109997 = (23713125826582486724780463443793272225538250341655 : Int) * 164919530349911835840834576338176840136746717109997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH4)) = q11EdgeS005G019082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 3 2 q11EdgeS005G019082F02LogH4 q11EdgeS005G019082F02LogH3 q11EdgeS005G019082F02LogH4_exact hBridge32
theorem q11EdgeS005G019082F02LogH2_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 2 4 = q11EdgeS005G019082F02LogH2 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH2 = N3.frac (242799443898312610934807481331478232770018234497063780935458487977903478368) (1206792981702406409100111206159546599835961800723851341515537685603387660465) := by simp only [q11EdgeS005G019082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F02LogH3 = N3.frac (23713125826582486724780463443793272225538250341655) (164919530349911835840834576338176840136746717109997) := by simp only [q11EdgeS005G019082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (164919530349911835840834576338176840136746717109997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (241358596340481281820022241231909319967192360144770268303107537120677532093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12152320772625720955921 : Int) * (23713125826582486724780463443793272225538250341655 : Int) * (241358596340481281820022241231909319967192360144770268303107537120677532093 : Int) = (288169511566265822957048019913782560565174870458702526470190171445189255 : Int) * 1463493109811722850685969 * 164919530349911835840834576338176840136746717109997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH3) = N3.frac (288169511566265822957048019913782560565174870458702526470190171445189255) (241358596340481281820022241231909319967192360144770268303107537120677532093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (241358596340481281820022241231909319967192360144770268303107537120677532093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1206792981702406409100111206159546599835961800723851341515537685603387660465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 241358596340481281820022241231909319967192360144770268303107537120677532093 + (288169511566265822957048019913782560565174870458702526470190171445189255 : Int) * 5) * (1206792981702406409100111206159546599835961800723851341515537685603387660465 : Int) = (242799443898312610934807481331478232770018234497063780935458487977903478368 : Int) * 5 * 241358596340481281820022241231909319967192360144770268303107537120677532093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH3)) = N3.frac (242799443898312610934807481331478232770018234497063780935458487977903478368) (1206792981702406409100111206159546599835961800723851341515537685603387660465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1206792981702406409100111206159546599835961800723851341515537685603387660465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1206792981702406409100111206159546599835961800723851341515537685603387660465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (242799443898312610934807481331478232770018234497063780935458487977903478368 : Int) * 1206792981702406409100111206159546599835961800723851341515537685603387660465 = (242799443898312610934807481331478232770018234497063780935458487977903478368 : Int) * 1206792981702406409100111206159546599835961800723851341515537685603387660465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH3)) = q11EdgeS005G019082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 2 3 q11EdgeS005G019082F02LogH3 q11EdgeS005G019082F02LogH2 q11EdgeS005G019082F02LogH3_exact hBridge32
theorem q11EdgeS005G019082F02LogH1_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 1 5 = q11EdgeS005G019082F02LogH1 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH1 = N3.frac (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123) (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585) := by simp only [q11EdgeS005G019082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F02LogH2 = N3.frac (242799443898312610934807481331478232770018234497063780935458487977903478368) (1206792981702406409100111206159546599835961800723851341515537685603387660465) := by simp only [q11EdgeS005G019082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1206792981702406409100111206159546599835961800723851341515537685603387660465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12152320772625720955921 : Int) * (242799443898312610934807481331478232770018234497063780935458487977903478368 : Int) * (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) = (2950576725667437697745754670838542240187778611574294715508933262472230337884446110905895905016928 : Int) * 1463493109811722850685969 * 1206792981702406409100111206159546599835961800723851341515537685603387660465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH2) = N3.frac (2950576725667437697745754670838542240187778611574294715508933262472230337884446110905895905016928) (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 + (2950576725667437697745754670838542240187778611574294715508933262472230337884446110905895905016928 : Int) * 3) * (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) = (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123 : Int) * 3 * 1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH2)) = N3.frac (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123) (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123 : Int) * 1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 = (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123 : Int) * 1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH2)) = q11EdgeS005G019082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 1 4 q11EdgeS005G019082F02LogH2 q11EdgeS005G019082F02LogH1 q11EdgeS005G019082F02LogH2_exact hBridge32
theorem q11EdgeS005G019082F02LogH0_exact : hsum (q11EdgeS005G019082F02LogY ^ 2) 0 6 = q11EdgeS005G019082F02LogH0 := by
  have hBridge1 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge8 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082F02LogH0 = N3.frac (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148) (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865) := by simp only [q11EdgeS005G019082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082F02LogH1 = N3.frac (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123) (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585) := by simp only [q11EdgeS005G019082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12152320772625720955921 : Int) * (591661647955872873607994220826372218589877622095341667104164457829946063162756748693623347675522123 : Int) * (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) = (7190062134820120353278501705104225473456415567109802497938950407532491131445739397834773669299593380343090792136343340283 : Int) * 1463493109811722850685969 * 1766133213690616307730745398466601029049069530451302117165966573702421498474616907748152355311515585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH1) = N3.frac (7190062134820120353278501705104225473456415567109802497938950407532491131445739397834773669299593380343090792136343340283) (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 + (7190062134820120353278501705104225473456415567109802497938950407532491131445739397834773669299593380343090792136343340283 : Int) * 1) * (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) = (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148 : Int) * 1 * 2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH1)) = N3.frac (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148) (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148 : Int) * 2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 = (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148 : Int) * 2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082F02LogY ^ 2) * q11EdgeS005G019082F02LogH1)) = q11EdgeS005G019082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 0 5 q11EdgeS005G019082F02LogH1 q11EdgeS005G019082F02LogH0 q11EdgeS005G019082F02LogH1_exact hBridge32
theorem q11EdgeS005G019082F02LogP0_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F02LogP0 := by
  have hBridge1 : q11EdgeS005G019082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082F02LogP1_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F02LogP1 := by
  have hBridge1 : q11EdgeS005G019082F02LogP1 = N3.frac (12152320772625720955921) (1463493109811722850685969) := by simp only [q11EdgeS005G019082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge10 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12152320772625720955921 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1 * 1463493109811722850685969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogP0 * (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12152320772625720955921 : Int) * 1463493109811722850685969 = (12152320772625720955921 : Int) * 1463493109811722850685969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F02LogP0 * (q11EdgeS005G019082F02LogY ^ 2)) = q11EdgeS005G019082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 0 q11EdgeS005G019082F02LogP0 q11EdgeS005G019082F02LogP1 q11EdgeS005G019082F02LogP0_exact hBridge19
theorem q11EdgeS005G019082F02LogP2_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F02LogP2 := by
  have hBridge1 : q11EdgeS005G019082F02LogP2 = N3.frac (147678900160790599524620456096702690024958241) (2141812082466387478452397095300997923853853468961) := by simp only [q11EdgeS005G019082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F02LogP1 = N3.frac (12152320772625720955921) (1463493109811722850685969) := by simp only [q11EdgeS005G019082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge10 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge9.trans hBridge8
  have hInt11 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2141812082466387478452397095300997923853853468961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12152320772625720955921 : Int) * (12152320772625720955921 : Int) * (2141812082466387478452397095300997923853853468961 : Int) = (147678900160790599524620456096702690024958241 : Int) * 1463493109811722850685969 * 1463493109811722850685969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogP1 * (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (147678900160790599524620456096702690024958241) (2141812082466387478452397095300997923853853468961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2141812082466387478452397095300997923853853468961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2141812082466387478452397095300997923853853468961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (147678900160790599524620456096702690024958241 : Int) * 2141812082466387478452397095300997923853853468961 = (147678900160790599524620456096702690024958241 : Int) * 2141812082466387478452397095300997923853853468961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F02LogP1 * (q11EdgeS005G019082F02LogY ^ 2)) = q11EdgeS005G019082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 1 q11EdgeS005G019082F02LogP1 q11EdgeS005G019082F02LogP2 q11EdgeS005G019082F02LogP1_exact hBridge19
theorem q11EdgeS005G019082F02LogP3_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F02LogP3 := by
  have hBridge1 : q11EdgeS005G019082F02LogP3 = N3.frac (1794641366102495525123350308577730340662117050155431073906626694961) (3134527225201055608052236899115705454119381300581432055884513469099708209) := by simp only [q11EdgeS005G019082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F02LogP2 = N3.frac (147678900160790599524620456096702690024958241) (2141812082466387478452397095300997923853853468961) := by simp only [q11EdgeS005G019082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge10 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge9.trans hBridge8
  have hInt11 : (2141812082466387478452397095300997923853853468961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3134527225201055608052236899115705454119381300581432055884513469099708209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (147678900160790599524620456096702690024958241 : Int) * (12152320772625720955921 : Int) * (3134527225201055608052236899115705454119381300581432055884513469099708209 : Int) = (1794641366102495525123350308577730340662117050155431073906626694961 : Int) * 2141812082466387478452397095300997923853853468961 * 1463493109811722850685969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogP2 * (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (1794641366102495525123350308577730340662117050155431073906626694961) (3134527225201055608052236899115705454119381300581432055884513469099708209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3134527225201055608052236899115705454119381300581432055884513469099708209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3134527225201055608052236899115705454119381300581432055884513469099708209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1794641366102495525123350308577730340662117050155431073906626694961 : Int) * 3134527225201055608052236899115705454119381300581432055884513469099708209 = (1794641366102495525123350308577730340662117050155431073906626694961 : Int) * 3134527225201055608052236899115705454119381300581432055884513469099708209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F02LogP2 * (q11EdgeS005G019082F02LogY ^ 2)) = q11EdgeS005G019082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 2 q11EdgeS005G019082F02LogP2 q11EdgeS005G019082F02LogP3 q11EdgeS005G019082F02LogP2_exact hBridge19
theorem q11EdgeS005G019082F02LogP4_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F02LogP4 := by
  have hBridge1 : q11EdgeS005G019082F02LogP4 = N3.frac (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081) (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521) := by simp only [q11EdgeS005G019082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F02LogP3 = N3.frac (1794641366102495525123350308577730340662117050155431073906626694961) (3134527225201055608052236899115705454119381300581432055884513469099708209) := by simp only [q11EdgeS005G019082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge10 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge9.trans hBridge8
  have hInt11 : (3134527225201055608052236899115705454119381300581432055884513469099708209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1794641366102495525123350308577730340662117050155431073906626694961 : Int) * (12152320772625720955921 : Int) * (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 : Int) = (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081 : Int) * 3134527225201055608052236899115705454119381300581432055884513469099708209 * 1463493109811722850685969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogP3 * (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081) (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081 : Int) * 4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 = (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081 : Int) * 4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F02LogP3 * (q11EdgeS005G019082F02LogY ^ 2)) = q11EdgeS005G019082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 3 q11EdgeS005G019082F02LogP3 q11EdgeS005G019082F02LogP4 q11EdgeS005G019082F02LogP3_exact hBridge19
theorem q11EdgeS005G019082F02LogP5_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F02LogP5 := by
  have hBridge1 : q11EdgeS005G019082F02LogP5 = N3.frac (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601) (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849) := by simp only [q11EdgeS005G019082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F02LogP4 = N3.frac (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081) (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521) := by simp only [q11EdgeS005G019082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge10 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge9.trans hBridge8
  have hInt11 : (4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21809057552700757762126560643205569821964289016790875724744615806818950085359493793814081 : Int) * (12152320772625720955921 : Int) * (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 : Int) = (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601 : Int) * 4587358996599003396703234801211950724802778001172213291340172918707588307726277682462733390419521 * 1463493109811722850685969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogP4 * (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601) (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601 : Int) * 6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 = (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601 : Int) * 6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F02LogP4 * (q11EdgeS005G019082F02LogY ^ 2)) = q11EdgeS005G019082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 4 q11EdgeS005G019082F02LogP4 q11EdgeS005G019082F02LogP5 q11EdgeS005G019082F02LogP4_exact hBridge19
theorem q11EdgeS005G019082F02LogP6_exact : (q11EdgeS005G019082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F02LogP6 := by
  have hBridge1 : q11EdgeS005G019082F02LogP6 = N3.frac (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521) (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681) := by simp only [q11EdgeS005G019082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082F02LogP5 = N3.frac (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601) (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849) := by simp only [q11EdgeS005G019082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge10 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge9.trans hBridge8
  have hInt11 : (6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (265030663129075287592442860779523619069003537023670220555396057042603381041785989635560668645988545639870123601 : Int) * (12152320772625720955921 : Int) * (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 : Int) = (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521 : Int) * 6713568283755460029182046857452326852288490358521365347925601577737600134679847821151877250345907544603564042847538400849 * 1463493109811722850685969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082F02LogP5 * (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521) (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521 : Int) * 9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 = (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521 : Int) * 9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082F02LogP5 * (q11EdgeS005G019082F02LogY ^ 2)) = q11EdgeS005G019082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02LogY ^ 2) 5 q11EdgeS005G019082F02LogP5 q11EdgeS005G019082F02LogP6 q11EdgeS005G019082F02LogP5_exact hBridge19
def q11EdgeS005G019082F02LogPositive : QI := ⟨((2487312059767 : Rat) / 1099511627776), ((2487312059769 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082F02LogPositive_exact : logPos q11EdgeS005G019082F02LogArgument q11EdgeS005G019082F02LogK = q11EdgeS005G019082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082F02LogArgument q11EdgeS005G019082F02LogK q11EdgeS005G019082F02LogDown q11EdgeS005G019082F02LogUp q11EdgeS005G019082F02LogY q11EdgeS005G019082F02LogH0 q11EdgeS005G019082F02LogP6 q11EdgeS005G019082F02LogPositive
    q11EdgeS005G019082F02LogDown_exact q11EdgeS005G019082F02LogUp_exact q11EdgeS005G019082F02LogY_exact q11EdgeS005G019082F02LogH0_exact q11EdgeS005G019082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F02LogDown = N3.frac (659993379049) (549755813888) := by simp only [q11EdgeS005G019082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F02LogUp = N3.frac (1319986758099) (1099511627776) := by simp only [q11EdgeS005G019082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F02LogY = N3.frac (110237565161) (1209749192937) := by simp only [q11EdgeS005G019082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082F02LogH0 = N3.frac (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148) (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865) := by simp only [q11EdgeS005G019082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F02LogP6 = N3.frac (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521) (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681) := by simp only [q11EdgeS005G019082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (659993379049 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1209749192937 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1209749192937 ≤ (110237565161 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G019082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110237565161 : Int) * (2591913851380672231588366541824250063604525203597835461449295557836508542983187150541307515052473998052715247288438627667148 : Int) * (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) = (285726272083275324945705839183902998196562241666083178320073222554549954691842262835255303612736090694594384185937481779406645069030828 : Int) * 1209749192937 * 2584723789245852111235088040119145838131068788030725658951356607428976051851741411143472741383174404672372156496302284326865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0) = N3.frac (285726272083275324945705839183902998196562241666083178320073222554549954691842262835255303612736090694594384185937481779406645069030828) (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (285726272083275324945705839183902998196562241666083178320073222554549954691842262835255303612736090694594384185937481779406645069030828 : Int) * (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) = (571452544166550649891411678367805996393124483332166356640146445109099909383684525670510607225472181389188768371874963558813290138061656 : Int) * 1 * 3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) = N3.frac (571452544166550649891411678367805996393124483332166356640146445109099909383684525670510607225472181389188768371874963558813290138061656) (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11886101475051281311478508605064693432484608247958040850019184644670502548782131969834255160513942017171501459176929135618818775763878258345971487462346209097 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110237565161 : Int) * (3220737632926231374443018765235230325779402422461073034180541926295509280738978913634733561732723737653421619938435810321906142791521 : Int) * (11886101475051281311478508605064693432484608247958040850019184644670502548782131969834255160513942017171501459176929135618818775763878258345971487462346209097 : Int) = (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * 1209749192937 * 9825260925526629179397754922384769049062592512139815230514473262552458974298267529586230536032996172407101757032192164737279458670675768941987681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) = N3.frac (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881) (11886101475051281311478508605064693432484608247958040850019184644670502548782131969834255160513942017171501459176929135618818775763878258345971487462346209097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1209749192937 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (110237565161 : Int) * (110237565161 : Int) * (1463493109811722850685969 : Int) = (12152320772625720955921 : Int) * 1209749192937 * 1209749192937 := by decide +kernel
  have hBridge36 : (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) = N3.frac (12152320772625720955921) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G019082F02LogY ^ 2) = (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogY) := pow_two q11EdgeS005G019082F02LogY
  have hBridge38 : (q11EdgeS005G019082F02LogY ^ 2) = N3.frac (12152320772625720955921) (1463493109811722850685969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1463493109811722850685969 - (12152320772625720955921 : Int) * 1) * (1463493109811722850685969 : Int) = (1451340789039097129730048 : Int) * 1 * 1463493109811722850685969 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2)) = N3.frac (1451340789039097129730048) (1463493109811722850685969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (11886101475051281311478508605064693432484608247958040850019184644670502548782131969834255160513942017171501459176929135618818775763878258345971487462346209097 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1463493109811722850685969 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (11787403560525817320456416925414920682011364002327357477615054695298544691297579702076108605663737956618341976029958059946052473020788581792072954185330458624 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1451340789039097129730048 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * 1463493109811722850685969 * (11787403560525817320456416925414920682011364002327357477615054695298544691297579702076108605663737956618341976029958059946052473020788581792072954185330458624 : Int) = (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * 11886101475051281311478508605064693432484608247958040850019184644670502548782131969834255160513942017171501459176929135618818775763878258345971487462346209097 * (1451340789039097129730048 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))) = N3.frac (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881) (11787403560525817320456416925414920682011364002327357477615054695298544691297579702076108605663737956618341976029958059946052473020788581792072954185330458624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (11787403560525817320456416925414920682011364002327357477615054695298544691297579702076108605663737956618341976029958059946052473020788581792072954185330458624 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * (5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 : Int) = (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * 1 * 11787403560525817320456416925414920682011364002327357477615054695298544691297579702076108605663737956618341976029958059946052473020788581792072954185330458624 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2)))) = N3.frac (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881) (5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G019082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G019082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G019082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G019082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1319986758099 : Int) * 549755813888 - (659993379049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G019082F02LogUp - q11EdgeS005G019082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1319986758098 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (659993379049 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1319986758098 : Int) = (1 : Int) * 1099511627776 * (659993379049 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G019082F02LogUp - q11EdgeS005G019082F02LogDown) / q11EdgeS005G019082F02LogDown) = N3.frac (1) (1319986758098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (756358395133739944729286752714124077095729190149338771480299342948323284358261364216550302196756518883010276795255642179871700352167267331658014560225371095040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((571452544166550649891411678367805996393124483332166356640146445109099909383684525670510607225472181389188768371874963558813290138061656 : Int) * 5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 - (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * 3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505) * (756358395133739944729286752714124077095729190149338771480299342948323284358261364216550302196756518883010276795255642179871700352167267331658014560225371095040 : Int) = (138228731058134622707368189709899407347745244772308398702653817867612004631324541213794768887232830535047218774566280928332824549402426695736003205659482321853 : Int) * 3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 * 5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) = N3.frac (138228731058134622707368189709899407347745244772308398702653817867612004631324541213794768887232830535047218774566280928332824549402426695736003205659482321853) (756358395133739944729286752714124077095729190149338771480299342948323284358261364216550302196756518883010276795255642179871700352167267331658014560225371095040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G019082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (756358395133739944729286752714124077095729190149338771480299342948323284358261364216550302196756518883010276795255642179871700352167267331658014560225371095040 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72131957543729776833466220160877616605351370825704457424192365927536323962999473973898916454005863083172824553990902154910249743668295605817605453512704000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((138228731058134622707368189709899407347745244772308398702653817867612004631324541213794768887232830535047218774566280928332824549402426695736003205659482321853 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 756358395133739944729286752714124077095729190149338771480299342948323284358261364216550302196756518883010276795255642179871700352167267331658014560225371095040) * (72131957543729776833466220160877616605351370825704457424192365927536323962999473973898916454005863083172824553990902154910249743668295605817605453512704000000000000000000000 : Int) = (163176708059074909793345813676730690491242903904523389432295469640019810447317838635135272061719890731229423516158668154722680786724239185584951484089923811574394584541078829 : Int) * 756358395133739944729286752714124077095729190149338771480299342948323284358261364216550302196756518883010276795255642179871700352167267331658014560225371095040 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogK : Rat) * L2.lo)) = N3.frac (163176708059074909793345813676730690491242903904523389432295469640019810447317838635135272061719890731229423516158668154722680786724239185584951484089923811574394584541078829) (72131957543729776833466220160877616605351370825704457424192365927536323962999473973898916454005863083172824553990902154910249743668295605817605453512704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((571452544166550649891411678367805996393124483332166356640146445109099909383684525670510607225472181389188768371874963558813290138061656 : Int) * 5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 + (355046274676190330246324871214164464530950132657693788591457470838293663677143430224413932364384749095580535062569494448776964801706466675799881 : Int) * 3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505) * (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 : Int) = (414686193174677253753605235683987892194070640954614027710107877820051436146519109762415707102971290333062232580502439796996652158932838350105323596318812873929 : Int) * 3126867518005234071441505306810277755000862906745401091474861165578486117275944836508837647203754157123517658222711950089214438057352505 * 5893701780262908660228208462707460341005682001163678738807527347649272345648789851038054302831868978309170988014979029973026236510394290896036477092665229312 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) = N3.frac (414686193174677253753605235683987892194070640954614027710107877820051436146519109762415707102971290333062232580502439796996652158932838350105323596318812873929) (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1319986758098 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((414686193174677253753605235683987892194070640954614027710107877820051436146519109762415707102971290333062232580502439796996652158932838350105323596318812873929 : Int) * 1319986758098 + (1 : Int) * 2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120) * (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 : Int) = (414686193176396267350886153635177164881399996351017868559548005242296201984893514728161653174050397470305587454520942680138418982620718067710103984327603463369 : Int) * 2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 * 1319986758098 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogUp - q11EdgeS005G019082F02LogDown) / q11EdgeS005G019082F02LogDown)) = N3.frac (414686193176396267350886153635177164881399996351017868559548005242296201984893514728161653174050397470305587454520942680138418982620718067710103984327603463369) (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G019082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (216395872631189330500398660482632849816054112477113372272577097782608971888998421921696749362017589249518473661972706464730749231004886817452816360538112000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((414686193176396267350886153635177164881399996351017868559548005242296201984893514728161653174050397470305587454520942680138418982620718067710103984327603463369 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120) * (216395872631189330500398660482632849816054112477113372272577097782608971888998421921696749362017589249518473661972706464730749231004886817452816360538112000000000000000000000 : Int) = (489530124177414739377938290378420774242123929876919299799557470850792562467808254634244951934173216099243316997240129197624371498506108628085968236155599634471692410224382073 : Int) * 2269075185401219834187860258142372231287187570448016314440898028844969853074784092649650906590269556649030830385766926539615101056501801994974043680676113285120 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogUp - q11EdgeS005G019082F02LogDown) / q11EdgeS005G019082F02LogDown)) + ((q11EdgeS005G019082F02LogK : Rat) * L2.hi)) = N3.frac (489530124177414739377938290378420774242123929876919299799557470850792562467808254634244951934173216099243316997240129197624371498506108628085968236155599634471692410224382073) (216395872631189330500398660482632849816054112477113372272577097782608971888998421921696749362017589249518473661972706464730749231004886817452816360538112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (72131957543729776833466220160877616605351370825704457424192365927536323962999473973898916454005863083172824553990902154910249743668295605817605453512704000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2487312059767 : Int) * 72131957543729776833466220160877616605351370825704457424192365927536323962999473973898916454005863083172824553990902154910249743668295605817605453512704000000000000000000000 ≤ (163176708059074909793345813676730690491242903904523389432295469640019810447317838635135272061719890731229423516158668154722680786724239185584951484089923811574394584541078829 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (163176708059074909793345813676730690491242903904523389432295469640019810447317838635135272061719890731229423516158668154722680786724239185584951484089923811574394584541078829 : Int) * 1099511627776 < ((2487312059767 : Int)+1) * 72131957543729776833466220160877616605351370825704457424192365927536323962999473973898916454005863083172824553990902154910249743668295605817605453512704000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogK : Rat) * L2.lo))) = N3.frac (2487312059767) 1099511627776 := root129_rdn_cert (2487312059767 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (216395872631189330500398660482632849816054112477113372272577097782608971888998421921696749362017589249518473661972706464730749231004886817452816360538112000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2487312059769 : Int)-1) * 216395872631189330500398660482632849816054112477113372272577097782608971888998421921696749362017589249518473661972706464730749231004886817452816360538112000000000000000000000 < (489530124177414739377938290378420774242123929876919299799557470850792562467808254634244951934173216099243316997240129197624371498506108628085968236155599634471692410224382073 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (489530124177414739377938290378420774242123929876919299799557470850792562467808254634244951934173216099243316997240129197624371498506108628085968236155599634471692410224382073 : Int) * 1099511627776 ≤ (2487312059769 : Int) * 216395872631189330500398660482632849816054112477113372272577097782608971888998421921696749362017589249518473661972706464730749231004886817452816360538112000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogUp - q11EdgeS005G019082F02LogDown) / q11EdgeS005G019082F02LogDown)) + ((q11EdgeS005G019082F02LogK : Rat) * L2.hi))) = N3.frac (2487312059769) 1099511627776 := root129_rup_cert (2487312059769 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G019082F02LogPositive.lo = N3.frac (2487312059767) (1099511627776) := by simp only [q11EdgeS005G019082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G019082F02LogPositive.hi = N3.frac (2487312059769) (1099511627776) := by simp only [q11EdgeS005G019082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2487312059767 : Int) * 1099511627776 = (2487312059767 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogK : Rat) * L2.lo))) = q11EdgeS005G019082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2487312059769 : Int) * 1099511627776 = (2487312059769 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G019082F02LogY * q11EdgeS005G019082F02LogP6) / ((1 : Rat) - (q11EdgeS005G019082F02LogY ^ 2))))) + ((q11EdgeS005G019082F02LogUp - q11EdgeS005G019082F02LogDown) / q11EdgeS005G019082F02LogDown)) + ((q11EdgeS005G019082F02LogK : Rat) * L2.hi))) = q11EdgeS005G019082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G019082F02LogValue : QI := ⟨((2487312059767 : Rat) / 1099511627776), ((2487312059769 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G019082F02LogValue_exact : logI q11EdgeS005G019082F02LogArgument = q11EdgeS005G019082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082F02LogArgument q11EdgeS005G019082F02LogK q11EdgeS005G019082F02LogPositive q11EdgeS005G019082F02LogValue q11EdgeS005G019082F02LogK_exact q11EdgeS005G019082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F02LogArgument = N3.frac (1084399816296461559661157694944386722653641) (112909296235436908513360843341366025000000) := by simp only [q11EdgeS005G019082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (112909296235436908513360843341366025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 112909296235436908513360843341366025000000 < (1084399816296461559661157694944386722653641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F02LogPositive.lo = N3.frac (2487312059767) (1099511627776) := by simp only [q11EdgeS005G019082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082F02LogPositive.hi = N3.frac (2487312059769) (1099511627776) := by simp only [q11EdgeS005G019082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082F02LogValue.lo = N3.frac (2487312059767) (1099511627776) := by simp only [q11EdgeS005G019082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082F02LogValue.hi = N3.frac (2487312059769) (1099511627776) := by simp only [q11EdgeS005G019082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2487312059767 : Int) * 1099511627776 = (2487312059767 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082F02LogPositive.lo = q11EdgeS005G019082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2487312059769 : Int) * 1099511627776 = (2487312059769 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082F02LogPositive.hi = q11EdgeS005G019082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082F02AtanMagnitude : Rat := ((989313666925840001629 : Rat) / 325051203243750000000)
def q11EdgeS005G019082F02AtanReduced : Rat := ((325051203243750000000 : Rat) / 989313666925840001629)
def q11EdgeS005G019082F02AtanRatio : Rat := ((310891146049159998371 : Rat) / 4282305870947110006516)
def q11EdgeS005G019082F02AtanDown : Rat := ((79823450345 : Rat) / 1099511627776)
def q11EdgeS005G019082F02AtanUp : Rat := ((39911725173 : Rat) / 549755813888)
def q11EdgeS005G019082F02AtanIndex : Nat := 1
theorem q11EdgeS005G019082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082F02AtanArgument = q11EdgeS005G019082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082F02AtanArgument = N3.frac (989313666925840001629) (325051203243750000000) := by simp only [q11EdgeS005G019082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 325051203243750000000 ≤ (989313666925840001629 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G019082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082F02AtanMagnitude = N3.frac (989313666925840001629) (325051203243750000000) := by simp only [q11EdgeS005G019082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (989313666925840001629 : Int) * 325051203243750000000 = (989313666925840001629 : Int) * 325051203243750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082F02AtanArgument = q11EdgeS005G019082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082F02AtanMagnitude = q11EdgeS005G019082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G019082F02AtanMagnitude = N3.frac (989313666925840001629) (325051203243750000000) := by simp only [q11EdgeS005G019082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 325051203243750000000 < (989313666925840001629 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (325051203243750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 325051203243750000000 * (989313666925840001629 : Int) = (325051203243750000000 : Int) * 1 * (989313666925840001629 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G019082F02AtanMagnitude) = N3.frac (325051203243750000000) (989313666925840001629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G019082F02AtanReduced = N3.frac (325051203243750000000) (989313666925840001629) := by simp only [q11EdgeS005G019082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (325051203243750000000 : Int) * 989313666925840001629 = (325051203243750000000 : Int) * 989313666925840001629 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G019082F02AtanMagnitude) = q11EdgeS005G019082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G019082F02AtanIndex_exact : atIdx q11EdgeS005G019082F02AtanReduced = q11EdgeS005G019082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G019082F02AtanReduced = N3.frac (325051203243750000000) (989313666925840001629) := by simp only [q11EdgeS005G019082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (989313666925840001629 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 989313666925840001629 ≤ (325051203243750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (989313666925840001629 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (325051203243750000000 : Int) * 8 < (3 : Int) * 989313666925840001629 := by decide +kernel
  have hBridge25 : q11EdgeS005G019082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G019082F02AtanIndex]
theorem q11EdgeS005G019082F02AtanRatio_exact : (q11EdgeS005G019082F02AtanReduced - (q11EdgeS005G019082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082F02AtanReduced * ((q11EdgeS005G019082F02AtanIndex : Rat) / 4)) = q11EdgeS005G019082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G019082F02AtanReduced = N3.frac (325051203243750000000) (989313666925840001629) := by simp only [q11EdgeS005G019082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G019082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G019082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3957254667703360006516 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((325051203243750000000 : Int) * 4 - (1 : Int) * 989313666925840001629) * (3957254667703360006516 : Int) = (310891146049159998371 : Int) * 989313666925840001629 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082F02AtanReduced - ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (310891146049159998371) (3957254667703360006516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (325051203243750000000 : Int) * (1 : Int) * (989313666925840001629 : Int) = (81262800810937500000 : Int) * 989313666925840001629 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082F02AtanReduced * ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (81262800810937500000) (989313666925840001629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 989313666925840001629 + (81262800810937500000 : Int) * 1) * (989313666925840001629 : Int) = (1070576467736777501629 : Int) * 1 * 989313666925840001629 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082F02AtanReduced * ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1070576467736777501629) (989313666925840001629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3957254667703360006516 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (989313666925840001629 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4282305870947110006516 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1070576467736777501629 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (310891146049159998371 : Int) * 989313666925840001629 * (4282305870947110006516 : Int) = (310891146049159998371 : Int) * 3957254667703360006516 * (1070576467736777501629 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082F02AtanReduced - ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F02AtanReduced * ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (310891146049159998371) (4282305870947110006516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082F02AtanRatio = N3.frac (310891146049159998371) (4282305870947110006516) := by simp only [q11EdgeS005G019082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4282305870947110006516 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4282305870947110006516 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (310891146049159998371 : Int) * 4282305870947110006516 = (310891146049159998371 : Int) * 4282305870947110006516 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082F02AtanReduced - ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082F02AtanReduced * ((q11EdgeS005G019082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082F02AtanDown_exact : rdn q11EdgeS005G019082F02AtanRatio = q11EdgeS005G019082F02AtanDown := by
  have hBridge1 : q11EdgeS005G019082F02AtanRatio = N3.frac (310891146049159998371) (4282305870947110006516) := by simp only [q11EdgeS005G019082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4282305870947110006516 : Nat) := by decide +kernel
  have hInt3 : (79823450345 : Int) * 4282305870947110006516 ≤ (310891146049159998371 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310891146049159998371 : Int) * 1099511627776 < ((79823450345 : Int)+1) * 4282305870947110006516 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082F02AtanRatio) = N3.frac (79823450345) 1099511627776 := root129_rdn_cert (79823450345 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (79823450345 : Int) * 1099511627776 = (79823450345 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082F02AtanRatio) = q11EdgeS005G019082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082F02AtanUp_exact : rup q11EdgeS005G019082F02AtanRatio = q11EdgeS005G019082F02AtanUp := by
  have hBridge1 : q11EdgeS005G019082F02AtanRatio = N3.frac (310891146049159998371) (4282305870947110006516) := by simp only [q11EdgeS005G019082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4282305870947110006516 : Nat) := by decide +kernel
  have hInt3 : ((79823450346 : Int)-1) * 4282305870947110006516 < (310891146049159998371 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (310891146049159998371 : Int) * 1099511627776 ≤ (79823450346 : Int) * 4282305870947110006516 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082F02AtanRatio) = N3.frac (79823450346) 1099511627776 := root129_rup_cert (79823450346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082F02AtanUp = N3.frac (39911725173) (549755813888) := by simp only [q11EdgeS005G019082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (79823450346 : Int) * 549755813888 = (39911725173 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082F02AtanRatio) = q11EdgeS005G019082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082F02AtanH0 : Rat := ((1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G019082F02AtanH1 : Rat := ((491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G019082F02AtanH2 : Rat := ((1219834206996814093509368040699880399294112686706080253158320313843883699893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G019082F02AtanH3 : Rat := ((144098087851071434437945639793210768195623278567199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G019082F02AtanH4 : Rat := ((13240837966736094796196711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G019082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082F02AtanP1 : Rat := ((6371783224980680619025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G019082F02AtanP2 : Rat := ((40599621466145202809772594949731257191950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G019082F02AtanP3 : Rat := ((258691986998549549122986639327666705618883378271708622172235640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G019082F02AtanP4 : Rat := ((1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G019082F02AtanP5 : Rat := ((10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G019082F02AtanP6 : Rat := ((66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G019082F02AtanH6_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 6 0 = q11EdgeS005G019082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082F02AtanH5_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 5 1 = q11EdgeS005G019082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6371783224980680619025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH6)) = q11EdgeS005G019082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F02AtanDown ^ 2) 5 0 q11EdgeS005G019082F02AtanH6 q11EdgeS005G019082F02AtanH5 q11EdgeS005G019082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b678828be1a2055b : q11EdgeS005G019082F02AtanH4 = N3.frac (13240837966736094796196711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanH4_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 4 2 = q11EdgeS005G019082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH4 = N3.frac (13240837966736094796196711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b678828be1a2055b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6371783224980680619025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6371783224980680619025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH5) = N3.frac (-6371783224980680619025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6371783224980680619025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240837966736094796196711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH5)) = N3.frac (13240837966736094796196711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240837966736094796196711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240837966736094796196711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH5)) = q11EdgeS005G019082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F02AtanDown ^ 2) 4 1 q11EdgeS005G019082F02AtanH5 q11EdgeS005G019082F02AtanH4 q11EdgeS005G019082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb22552a6cc8b94a : q11EdgeS005G019082F02AtanH3 = N3.frac (144098087851071434437945639793210768195623278567199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanH3_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 3 3 = q11EdgeS005G019082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH3 = N3.frac (144098087851071434437945639793210768195623278567199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb22552a6cc8b94a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F02AtanH4 = N3.frac (13240837966736094796196711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b678828be1a2055b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6371783224980680619025 : Int) * (13240837966736094796196711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-84367749241136352031308377957321535759149026775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH4) = N3.frac (-84367749241136352031308377957321535759149026775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-84367749241136352031308377957321535759149026775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144098087851071434437945639793210768195623278567199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH4)) = N3.frac (144098087851071434437945639793210768195623278567199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144098087851071434437945639793210768195623278567199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144098087851071434437945639793210768195623278567199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH4)) = q11EdgeS005G019082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F02AtanDown ^ 2) 3 2 q11EdgeS005G019082F02AtanH4 q11EdgeS005G019082F02AtanH3 q11EdgeS005G019082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4faea6a93a75ca58 : q11EdgeS005G019082F02AtanH2 = N3.frac (1219834206996814093509368040699880399294112686706080253158320313843883699893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanH2_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 2 4 = q11EdgeS005G019082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH2 = N3.frac (1219834206996814093509368040699880399294112686706080253158320313843883699893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4faea6a93a75ca58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F02AtanH3 = N3.frac (144098087851071434437945639793210768195623278567199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb22552a6cc8b94a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6371783224980680619025 : Int) * (144098087851071434437945639793210768195623278567199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-918161778921249378371425462992426434866730765744736963990556730380360975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH3) = N3.frac (-918161778921249378371425462992426434866730765744736963990556730380360975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-918161778921249378371425462992426434866730765744736963990556730380360975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219834206996814093509368040699880399294112686706080253158320313843883699893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH3)) = N3.frac (1219834206996814093509368040699880399294112686706080253158320313843883699893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219834206996814093509368040699880399294112686706080253158320313843883699893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219834206996814093509368040699880399294112686706080253158320313843883699893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH3)) = q11EdgeS005G019082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F02AtanDown ^ 2) 2 3 q11EdgeS005G019082F02AtanH3 q11EdgeS005G019082F02AtanH2 q11EdgeS005G019082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7927df0233611ac : q11EdgeS005G019082F02AtanH1 = N3.frac (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanH1_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 1 5 = q11EdgeS005G019082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH1 = N3.frac (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7927df0233611ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F02AtanH2 = N3.frac (1219834206996814093509368040699880399294112686706080253158320313843883699893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4faea6a93a75ca58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6371783224980680619025 : Int) * (1219834206996814093509368040699880399294112686706080253158320313843883699893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1554503827479982245539052839999771686363751752668516915701776612533500678138984027810634913252865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH2) = N3.frac (-1554503827479982245539052839999771686363751752668516915701776612533500678138984027810634913252865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1554503827479982245539052839999771686363751752668516915701776612533500678138984027810634913252865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH2)) = N3.frac (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH2)) = q11EdgeS005G019082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F02AtanDown ^ 2) 1 4 q11EdgeS005G019082F02AtanH2 q11EdgeS005G019082F02AtanH1 q11EdgeS005G019082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5401b0cf1daf1082 : q11EdgeS005G019082F02AtanH0 = N3.frac (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanH0_exact : hsum (-q11EdgeS005G019082F02AtanDown ^ 2) 0 6 = q11EdgeS005G019082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge8 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (-6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082F02AtanH0 = N3.frac (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5401b0cf1daf1082
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082F02AtanH1 = N3.frac (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7927df0233611ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6371783224980680619025 : Int) * (491858501470250246787710961285166766786860992911718272942064834794399255977188983027493607169096191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3134015748732275957258350477119170487930756412657766053311791851348512718541390309686913620082105890328919214439649633775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH1) = N3.frac (-3134015748732275957258350477119170487930756412657766053311791851348512718541390309686913620082105890328919214439649633775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3134015748732275957258350477119170487930756412657766053311791851348512718541390309686913620082105890328919214439649633775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH1)) = N3.frac (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082F02AtanDown ^ 2)) * q11EdgeS005G019082F02AtanH1)) = q11EdgeS005G019082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082F02AtanDown ^ 2) 0 5 q11EdgeS005G019082F02AtanH1 q11EdgeS005G019082F02AtanH0 q11EdgeS005G019082F02AtanH1_exact hBridge33
theorem q11EdgeS005G019082F02AtanP0_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2334cd9b7b1626f : q11EdgeS005G019082F02AtanP1 = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanP1_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP1 = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2334cd9b7b1626f
  have hBridge2 : q11EdgeS005G019082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge10 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6371783224980680619025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F02AtanP0 * (q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6371783224980680619025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6371783224980680619025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F02AtanP0 * (q11EdgeS005G019082F02AtanDown ^ 2)) = q11EdgeS005G019082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02AtanDown ^ 2) 0 q11EdgeS005G019082F02AtanP0 q11EdgeS005G019082F02AtanP1 q11EdgeS005G019082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_252283af675c1cb5 : q11EdgeS005G019082F02AtanP2 = N3.frac (40599621466145202809772594949731257191950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanP2_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP2 = N3.frac (40599621466145202809772594949731257191950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_252283af675c1cb5
  have hBridge2 : q11EdgeS005G019082F02AtanP1 = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2334cd9b7b1626f
  have hBridge3 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge10 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6371783224980680619025 : Int) * (6371783224980680619025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (40599621466145202809772594949731257191950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F02AtanP1 * (q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (40599621466145202809772594949731257191950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40599621466145202809772594949731257191950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (40599621466145202809772594949731257191950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F02AtanP1 * (q11EdgeS005G019082F02AtanDown ^ 2)) = q11EdgeS005G019082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02AtanDown ^ 2) 1 q11EdgeS005G019082F02AtanP1 q11EdgeS005G019082F02AtanP2 q11EdgeS005G019082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4adefd36e6dfa1d8 : q11EdgeS005G019082F02AtanP3 = N3.frac (258691986998549549122986639327666705618883378271708622172235640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanP3_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP3 = N3.frac (258691986998549549122986639327666705618883378271708622172235640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4adefd36e6dfa1d8
  have hBridge2 : q11EdgeS005G019082F02AtanP2 = N3.frac (40599621466145202809772594949731257191950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_252283af675c1cb5
  have hBridge3 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge10 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40599621466145202809772594949731257191950625 : Int) * (6371783224980680619025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (258691986998549549122986639327666705618883378271708622172235640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F02AtanP2 * (q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (258691986998549549122986639327666705618883378271708622172235640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258691986998549549122986639327666705618883378271708622172235640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (258691986998549549122986639327666705618883378271708622172235640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F02AtanP2 * (q11EdgeS005G019082F02AtanDown ^ 2)) = q11EdgeS005G019082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02AtanDown ^ 2) 2 q11EdgeS005G019082F02AtanP2 q11EdgeS005G019082F02AtanP3 q11EdgeS005G019082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afde7fcfd15298de : q11EdgeS005G019082F02AtanP4 = N3.frac (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanP4_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP4 = N3.frac (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afde7fcfd15298de
  have hBridge2 : q11EdgeS005G019082F02AtanP3 = N3.frac (258691986998549549122986639327666705618883378271708622172235640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4adefd36e6dfa1d8
  have hBridge3 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge10 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258691986998549549122986639327666705618883378271708622172235640625 : Int) * (6371783224980680619025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F02AtanP3 * (q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F02AtanP3 * (q11EdgeS005G019082F02AtanDown ^ 2)) = q11EdgeS005G019082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02AtanDown ^ 2) 3 q11EdgeS005G019082F02AtanP3 q11EdgeS005G019082F02AtanP4 q11EdgeS005G019082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a4d9e563a282aa6 : q11EdgeS005G019082F02AtanP5 = N3.frac (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanP5_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP5 = N3.frac (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a4d9e563a282aa6
  have hBridge2 : q11EdgeS005G019082F02AtanP4 = N3.frac (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afde7fcfd15298de
  have hBridge3 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge10 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1648329263194278347381155004855230537238408241959328109705987939745565763216292437890625 : Int) * (6371783224980680619025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F02AtanP4 * (q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F02AtanP4 * (q11EdgeS005G019082F02AtanDown ^ 2)) = q11EdgeS005G019082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02AtanDown ^ 2) 4 q11EdgeS005G019082F02AtanP4 q11EdgeS005G019082F02AtanP5 q11EdgeS005G019082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f6582d4e7891fbe : q11EdgeS005G019082F02AtanP6 = N3.frac (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanP6_exact : (q11EdgeS005G019082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G019082F02AtanP6 = N3.frac (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f6582d4e7891fbe
  have hBridge2 : q11EdgeS005G019082F02AtanP5 = N3.frac (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a4d9e563a282aa6
  have hBridge3 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79823450345 : Int) * (79823450345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6371783224980680619025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082F02AtanDown ^ 2) = (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanDown) := pow_two q11EdgeS005G019082F02AtanDown
  have hBridge10 : (q11EdgeS005G019082F02AtanDown ^ 2) = N3.frac (6371783224980680619025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10502796748466067988816074832228101563609101288347825248466581396316670121949194272899346564831004490244140625 : Int) * (6371783224980680619025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082F02AtanP5 * (q11EdgeS005G019082F02AtanDown ^ 2)) = N3.frac (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082F02AtanP5 * (q11EdgeS005G019082F02AtanDown ^ 2)) = q11EdgeS005G019082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082F02AtanDown ^ 2) 5 q11EdgeS005G019082F02AtanP5 q11EdgeS005G019082F02AtanP6 q11EdgeS005G019082F02AtanP5_exact hBridge19
def q11EdgeS005G019082F02AtanSeries : QI := ⟨((2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355 : Rat) / (9009 * 2 ^ 520)), ((2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G019082F02AtanShifted : QI := ⟨((4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G019082F02AtanPositive : QI := ⟨((18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G019082F02AtanValue : QI := ⟨((689034142457 : Rat) / 549755813888), ((344517071229 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_18115096ae3030e8 : q11EdgeS005G019082F02AtanSeries.lo = N3.frac (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_447fe90194533bff : q11EdgeS005G019082F02AtanSeries.hi = N3.frac (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanSeries_exact : atser q11EdgeS005G019082F02AtanRatio = q11EdgeS005G019082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082F02AtanRatio q11EdgeS005G019082F02AtanDown q11EdgeS005G019082F02AtanUp q11EdgeS005G019082F02AtanH0 q11EdgeS005G019082F02AtanP6 q11EdgeS005G019082F02AtanSeries
    q11EdgeS005G019082F02AtanDown_exact q11EdgeS005G019082F02AtanUp_exact q11EdgeS005G019082F02AtanH0_exact q11EdgeS005G019082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F02AtanDown = N3.frac (79823450345) (1099511627776) := by simp only [q11EdgeS005G019082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082F02AtanUp = N3.frac (39911725173) (549755813888) := by simp only [q11EdgeS005G019082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082F02AtanH0 = N3.frac (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5401b0cf1daf1082
  have hBridge7 : q11EdgeS005G019082F02AtanP6 = N3.frac (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3f6582d4e7891fbe
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79823450345 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G019082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (79823450345 : Int) * (1786365149765495376674293635720968058422555358017994128338335142231320289339129557568657316203053411294751978962674363275793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (142593829830344508594287549268922212086823906648763051919916652585870307619853041104103536208255397913869496751817521645349754075998585 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanH0) = N3.frac (142593829830344508594287549268922212086823906648763051919916652585870307619853041104103536208255397913869496751817521645349754075998585) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79823450345 : Int) * (66921544137257728961161146011999517127712818144212203459643865349859785550343291158496792361499138776722763676677053401504150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) = N3.frac (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) / (13 : Rat)) = N3.frac (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((142593829830344508594287549268922212086823906648763051919916652585870307619853041104103536208255397913869496751817521645349754075998585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanH0) - ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) / (13 : Rat))) = N3.frac (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((142593829830344508594287549268922212086823906648763051919916652585870307619853041104103536208255397913869496751817521645349754075998585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5341908555451118192198715172232138229607961162554537872003919297138398644590176199494146229909901793903993568176400406795879897017467041015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2241009713795300224609778008254768344083613509985755029651902475326304764432406448703652617136290391861456612040628703209723469942218314431716597059844591720605 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanH0) + ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) / (13 : Rat))) = N3.frac (2241009713795300224609778008254768344083613509985755029651902475326304764432406448703652617136290391861456612040628703209723469942218314431716597059844591720605) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((39911725173 : Int) * 1099511627776 - (79823450345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G019082F02AtanUp - q11EdgeS005G019082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2241009713795300224609778008254768344083613509985755029651902475326304764432406448703652617136290391861456612040628703209723469942218314431716597059844591720605 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanH0) + ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F02AtanUp - q11EdgeS005G019082F02AtanDown)) = N3.frac (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G019082F02AtanSeries.lo = N3.frac (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18115096ae3030e8
  have hBridge52 : q11EdgeS005G019082F02AtanSeries.hi = N3.frac (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_447fe90194533bff
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanH0) - ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) / (13 : Rat))) = q11EdgeS005G019082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanH0) + ((q11EdgeS005G019082F02AtanDown * q11EdgeS005G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G019082F02AtanUp - q11EdgeS005G019082F02AtanDown)) = q11EdgeS005G019082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a37e75f8e0c51f2b : q11EdgeS005G019082F02AtanShifted.lo = N3.frac (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbac877cdd9ec2b4 : q11EdgeS005G019082F02AtanShifted.hi = N3.frac (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanShifted_exact : atanS q11EdgeS005G019082F02AtanReduced = q11EdgeS005G019082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082F02AtanReduced q11EdgeS005G019082F02AtanRatio q11EdgeS005G019082F02AtanIndex q11EdgeS005G019082F02AtanSeries q11EdgeS005G019082F02AtanShifted
    q11EdgeS005G019082F02AtanIndex_exact q11EdgeS005G019082F02AtanRatio_exact q11EdgeS005G019082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082F02AtanSeries.lo = N3.frac (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18115096ae3030e8
  have hBridge9 : q11EdgeS005G019082F02AtanSeries.hi = N3.frac (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_447fe90194533bff
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2241009713795292820724520153004953956664384796242168793017731174736814167000260614883131215152077892974781956916742352274637977451254495342179330850525744064355 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G019082F02AtanSeries.lo) = N3.frac (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2241009713823424057299574782267285153526820145234244150319171200424394909481671422698679885607954229543955611208807584032196222207883405244611305222168959916189 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G019082F02AtanSeries.hi) = N3.frac (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082F02AtanShifted.lo = N3.frac (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a37e75f8e0c51f2b
  have hBridge21 : q11EdgeS005G019082F02AtanShifted.hi = N3.frac (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbac877cdd9ec2b4
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G019082F02AtanSeries.lo) = q11EdgeS005G019082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G019082F02AtanSeries.hi) = q11EdgeS005G019082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dd8b89eaa037fceb : q11EdgeS005G019082F02AtanPositive.lo = N3.frac (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74110e3423094df2 : q11EdgeS005G019082F02AtanPositive.hi = N3.frac (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082F02AtanPositive_exact : atanP q11EdgeS005G019082F02AtanMagnitude = q11EdgeS005G019082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082F02AtanMagnitude q11EdgeS005G019082F02AtanReduced q11EdgeS005G019082F02AtanShifted q11EdgeS005G019082F02AtanPositive
    q11EdgeS005G019082F02AtanReduced_exact q11EdgeS005G019082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F02AtanMagnitude = N3.frac (989313666925840001629) (325051203243750000000) := by simp only [q11EdgeS005G019082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 325051203243750000000 < (989313666925840001629 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G019082F02AtanShifted.lo = N3.frac (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a37e75f8e0c51f2b
  have hBridge24 : q11EdgeS005G019082F02AtanShifted.hi = N3.frac (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbac877cdd9ec2b4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4680804149857659914639156730921985625240663948050625912095170314586211804127346232274117832185346895433937733080474086525840459181650184041354177394465448690525258904315348033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F02AtanShifted.hi) = N3.frac (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4680804149844245895704477894393947667198181908937104513171382068285241831080735624593152776245145221953548236231993730384106952394371645836928171858608885553498720331586878399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F02AtanShifted.lo) = N3.frac (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G019082F02AtanPositive.lo = N3.frac (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8b89eaa037fceb
  have hBridge46 : q11EdgeS005G019082F02AtanPositive.hi = N3.frac (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74110e3423094df2
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G019082F02AtanShifted.hi) = q11EdgeS005G019082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G019082F02AtanShifted.lo) = q11EdgeS005G019082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G019082F02AtanValue_exact : atanI q11EdgeS005G019082F02AtanArgument = q11EdgeS005G019082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082F02AtanArgument q11EdgeS005G019082F02AtanMagnitude q11EdgeS005G019082F02AtanPositive q11EdgeS005G019082F02AtanValue
    q11EdgeS005G019082F02AtanMagnitude_exact q11EdgeS005G019082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F02AtanArgument = N3.frac (989313666925840001629) (325051203243750000000) := by simp only [q11EdgeS005G019082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (325051203243750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 325051203243750000000 ≤ (989313666925840001629 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G019082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082F02AtanPositive.lo = N3.frac (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd8b89eaa037fceb
  have hBridge10 : q11EdgeS005G019082F02AtanPositive.hi = N3.frac (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74110e3423094df2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1378068284914 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2919813214240101789096991214316697361946068516253341510511311204355621287258550357652557937052721825099702809637558921841073803024506680375505882127667625672957197164899991552 rfl
  have hInt13 : (18480568828602837015333811896943412831688768865881300645792612012086405350057355420334488115514540456052739092917379007884388756278081911365749594584149495452959660827830664127 : Int) * 1099511627776 < ((1378068284914 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11825174779028069264377421775043223019213795580147643833716174763233413398646306174819132193829313450786466259015035418019945329086434072633212470398676566327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G019082F02AtanPositive.lo) = N3.frac (1378068284914) 1099511627776 := root129_rdn_cert (1378068284914 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1378068284916 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2923695095920172452422714161241677197223838935069628102563665004153675679600200501105776379721468525799697618469846563856203869501774059629920690642845222813317128443444330495 rfl
  have hInt17 : (18480568828616251034342215673437791644998622969941621646622199578869380249825103457853398344884266412195487040420269540405553108408623421269480695780560762355029791163190854721 : Int) * 1099511627776 ≤ (1378068284916 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11821292897347998601051698828118243183936025161331357241663820963435359006304656031365913751160566750086471450182747776004815262609166693378797661883498969186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G019082F02AtanPositive.hi) = N3.frac (1378068284916) 1099511627776 := root129_rup_cert (1378068284916 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G019082F02AtanValue.lo = N3.frac (689034142457) (549755813888) := by simp only [q11EdgeS005G019082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G019082F02AtanValue.hi = N3.frac (344517071229) (274877906944) := by simp only [q11EdgeS005G019082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1378068284914 : Int) * 549755813888 = (689034142457 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G019082F02AtanPositive.lo) = q11EdgeS005G019082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1378068284916 : Int) * 274877906944 = (344517071229 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G019082F02AtanPositive.hi) = q11EdgeS005G019082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G019082F02 : EV := ⟨⟨((219684527033 : Rat) / 137438953472), ((878738108135 : Rat) / 549755813888)⟩, ⟨((2487312059767 : Rat) / 2199023255552), ((2487312059769 : Rat) / 2199023255552)⟩, ⟨((689034142457 : Rat) / 549755813888), ((344517071229 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G019082F02AtU_exact : edge q11EdgeS005G019082F02U q11EdgeS005G019082Y = q11EdgeS005G019082F02 := by
  refine q11Edge082_exact q11EdgeS005G019082F02U q11EdgeS005G019082Y q11EdgeS005G019082F02LogArgument q11EdgeS005G019082F02AtanArgument q11EdgeS005G019082F02LogValue q11EdgeS005G019082F02AtanValue q11EdgeS005G019082F02
    q11EdgeS005G019082F02LogArgument_exact q11EdgeS005G019082F02AtanArgument_exact q11EdgeS005G019082F02LogValue_exact q11EdgeS005G019082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082F02U = N3.frac (989313666925840001629) (336019785482100605000) := by simp only [q11EdgeS005G019082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (336019785482100605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 336019785482100605000 ≤ (989313666925840001629 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G019082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082F02LogValue.lo = N3.frac (2487312059767) (1099511627776) := by simp only [q11EdgeS005G019082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082F02LogValue.hi = N3.frac (2487312059769) (1099511627776) := by simp only [q11EdgeS005G019082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2487312059767 : Int) * (2199023255552 : Int) = (2487312059767 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) = N3.frac (2487312059767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2487312059769 : Int) * (2199023255552 : Int) = (2487312059769 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) = N3.frac (2487312059769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082F02AtanValue.lo = N3.frac (689034142457) (549755813888) := by simp only [q11EdgeS005G019082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082F02AtanValue.hi = N3.frac (344517071229) (274877906944) := by simp only [q11EdgeS005G019082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2487312059767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (288288804215 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) - (1 : Rat)) = N3.frac (288288804215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (147783064520146707646137761792000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (989313666925840001629 : Int) * (288288804215 : Int) * (147783064520146707646137761792000 : Int) = (57041610806321441830807612413247 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) - (1 : Rat))) = N3.frac (57041610806321441830807612413247) (147783064520146707646137761792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (689034142457 : Int) * (2309110383127292306970902528 : Int) = (2799642213520916224936171875 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.lo) = N3.frac (2799642213520916224936171875) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (147783064520146707646137761792000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (147783064520146707646137761792000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((57041610806321441830807612413247 : Int) * 2309110383127292306970902528 + (2799642213520916224936171875 : Int) * 147783064520146707646137761792000) * (147783064520146707646137761792000 : Int) = (236218712471660080226722612413247 : Int) * 147783064520146707646137761792000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.lo)) = N3.frac (236218712471660080226722612413247) (147783064520146707646137761792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2487312059769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (288288804217 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) - (1 : Rat)) = N3.frac (288288804217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (989313666925840001629 : Int) * (288288804217 : Int) * (738915322600733538230688808960000 : Int) = (285208054033585836487889742069493 : Int) * 336019785482100605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) - (1 : Rat))) = N3.frac (285208054033585836487889742069493) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (344517071229 : Int) * (1154555191563646153485451264 : Int) = (1399821106762489682488359375 : Int) * 67203957096420121 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.hi) = N3.frac (1399821106762489682488359375) (1154555191563646153485451264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1154555191563646153485451264 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (738915322600733538230688808960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((285208054033585836487889742069493 : Int) * 1154555191563646153485451264 + (1399821106762489682488359375 : Int) * 738915322600733538230688808960000) * (738915322600733538230688808960000 : Int) = (1181093562361579233280439742069493 : Int) * 738915322600733538230688808960000 * 1154555191563646153485451264 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.hi)) = N3.frac (1181093562361579233280439742069493) (738915322600733538230688808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (147783064520146707646137761792000 : Nat) := by decide +kernel
  have hInt79 : (1757476216264 : Int) * 147783064520146707646137761792000 ≤ (236218712471660080226722612413247 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (236218712471660080226722612413247 : Int) * 1099511627776 < ((1757476216264 : Int)+1) * 147783064520146707646137761792000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.lo))) = N3.frac (1757476216264) 1099511627776 := root129_rdn_cert (1757476216264 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (738915322600733538230688808960000 : Nat) := by decide +kernel
  have hInt83 : ((1757476216270 : Int)-1) * 738915322600733538230688808960000 < (1181093562361579233280439742069493 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1181093562361579233280439742069493 : Int) * 1099511627776 ≤ (1757476216270 : Int) * 738915322600733538230688808960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.hi))) = N3.frac (1757476216270) 1099511627776 := root129_rup_cert (1757476216270 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082F02.g.lo = N3.frac (219684527033) (137438953472) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1757476216264 : Int) * 137438953472 = (219684527033 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.lo))) = q11EdgeS005G019082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082F02.g.hi = N3.frac (878738108135) (549755813888) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1757476216270 : Int) * 549755813888 = (878738108135 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082F02AtanValue.hi))) = q11EdgeS005G019082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082F02.l.lo = N3.frac (2487312059767) (2199023255552) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2487312059767 : Int) * 2199023255552 = (2487312059767 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.lo) = q11EdgeS005G019082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082F02.l.hi = N3.frac (2487312059769) (2199023255552) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2487312059769 : Int) * 2199023255552 = (2487312059769 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082F02LogValue.hi) = q11EdgeS005G019082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082F02.a.lo = N3.frac (689034142457) (549755813888) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (689034142457 : Int) * 549755813888 = (689034142457 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082F02AtanValue.lo = q11EdgeS005G019082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082F02.a.hi = N3.frac (344517071229) (274877906944) := by simp only [q11EdgeS005G019082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (344517071229 : Int) * 274877906944 = (344517071229 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082F02AtanValue.hi = q11EdgeS005G019082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082F02_exact : edge (q11EdgeS005G019082X + frequencyEdge 2) q11EdgeS005G019082Y = q11EdgeS005G019082F02 := by
  rw [q11EdgeS005G019082F02U_exact]
  exact q11EdgeS005G019082F02AtU_exact

end Li2Lean.P0.Q11Data
end
