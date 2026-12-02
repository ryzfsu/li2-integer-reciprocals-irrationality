/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G038.Coordinates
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

def q11EdgeS005G038082F00U : Rat := ((325943865205107279834861 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082F00LogArgument : Rat := ((112279391859120812647053839021785977803430889321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082F00AtanArgument : Rat := ((325943865205107279834861 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082F00U_exact : q11EdgeS005G038082X + frequencyEdge 0 = q11EdgeS005G038082F00U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 2 + (1 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (325943865205107279834861 : Int) * 922664708991158604445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X + frequencyEdge 0) = N3.frac (325943865205107279834861) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082F00U = N3.frac (325943865205107279834861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (325943865205107279834861 : Int) * 922664708991158604445000 = (325943865205107279834861 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X + frequencyEdge 0) = q11EdgeS005G038082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082F00LogArgument_exact : q11EdgeS005G038082F00U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082F00LogArgument := by
  have hBridge1 : q11EdgeS005G038082F00U = N3.frac (325943865205107279834861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (325943865205107279834861 : Int) * (325943865205107279834861 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (106239403264845144100091308396785977803430889321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00U * q11EdgeS005G038082F00U) = N3.frac (106239403264845144100091308396785977803430889321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00U ^ 2) = (q11EdgeS005G038082F00U * q11EdgeS005G038082F00U) := pow_two q11EdgeS005G038082F00U
  have hBridge8 : (q11EdgeS005G038082F00U ^ 2) = N3.frac (106239403264845144100091308396785977803430889321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((106239403264845144100091308396785977803430889321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (112279391859120812647053839021785977803430889321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082F00U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (112279391859120812647053839021785977803430889321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082F00LogArgument = N3.frac (112279391859120812647053839021785977803430889321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (112279391859120812647053839021785977803430889321 : Int) * 851310165217739393686262233285359973758025000000 = (112279391859120812647053839021785977803430889321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082F00U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082F00AtanArgument_exact : q11EdgeS005G038082F00U / q11EdgeS005G038082Y = q11EdgeS005G038082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G038082F00U = N3.frac (325943865205107279834861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (325943865205107279834861 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (325943865205107279834861 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00U / q11EdgeS005G038082Y) = N3.frac (325943865205107279834861) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082F00AtanArgument = N3.frac (325943865205107279834861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (325943865205107279834861 : Int) * 77717363531425000000000 = (325943865205107279834861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F00U / q11EdgeS005G038082Y) = q11EdgeS005G038082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082F00LogK : Int := -3
def q11EdgeS005G038082F00LogDown : Rat := ((1160117681687 : Rat) / 1099511627776)
def q11EdgeS005G038082F00LogUp : Rat := ((145014710211 : Rat) / 137438953472)
def q11EdgeS005G038082F00LogY : Rat := ((60606053911 : Rat) / 2259629309463)
theorem q11EdgeS005G038082F00LogK_exact : logRed q11EdgeS005G038082F00LogArgument = q11EdgeS005G038082F00LogK := by
  have hBridge1 : q11EdgeS005G038082F00LogArgument = N3.frac (112279391859120812647053839021785977803430889321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-107521453140617114494491623892166110105739834919 : Int) * 112279391859120812647053839021785977803430889321 + (14181016348312579208121323774121146740824258396 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082F00LogArgument.num = (112279391859120812647053839021785977803430889321 : Int) ∧ q11EdgeS005G038082F00LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (-107521453140617114494491623892166110105739834919) (14181016348312579208121323774121146740824258396) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 112279391859120812647053839021785977803430889321 := by decide +kernel
  have hInt6 : (112279391859120812647053839021785977803430889321 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 112279391859120812647053839021785977803430889321 = 156 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106413770652217424210782779160669996719753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112279391859120812647053839021785977803430889321 : Int) * 8 * (106413770652217424210782779160669996719753125000 : Int) = (112279391859120812647053839021785977803430889321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082F00LogArgument / pow2z (-3 : Int)) = N3.frac (112279391859120812647053839021785977803430889321) (106413770652217424210782779160669996719753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (106413770652217424210782779160669996719753125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (112279391859120812647053839021785977803430889321 : Int) * 3 ≤ (4 : Int) * 106413770652217424210782779160669996719753125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082F00LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (106413770652217424210782779160669996719753125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 106413770652217424210782779160669996719753125000 ≤ (112279391859120812647053839021785977803430889321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082F00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (156 : Int) - 159 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082F00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 112279391859120812647053839021785977803430889321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G038082F00LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS005G038082F00LogDown_exact : rdn (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK) = q11EdgeS005G038082F00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G038082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G038082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G038082F00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082F00LogArgument = N3.frac (112279391859120812647053839021785977803430889321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106413770652217424210782779160669996719753125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (112279391859120812647053839021785977803430889321 : Int) * 8 * (106413770652217424210782779160669996719753125000 : Int) = (112279391859120812647053839021785977803430889321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK) = N3.frac (112279391859120812647053839021785977803430889321) (106413770652217424210782779160669996719753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (106413770652217424210782779160669996719753125000 : Nat) := by decide +kernel
  have hInt18 : (1160117681687 : Int) * 106413770652217424210782779160669996719753125000 ≤ (112279391859120812647053839021785977803430889321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (112279391859120812647053839021785977803430889321 : Int) * 1099511627776 < ((1160117681687 : Int)+1) * 106413770652217424210782779160669996719753125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK)) = N3.frac (1160117681687) 1099511627776 := root129_rdn_cert (1160117681687 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082F00LogDown = N3.frac (1160117681687) (1099511627776) := by simp only [q11EdgeS005G038082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1160117681687 : Int) * 1099511627776 = (1160117681687 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK)) = q11EdgeS005G038082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G038082F00LogUp_exact : rup (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK) = q11EdgeS005G038082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G038082F00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G038082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G038082F00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G038082F00LogArgument = N3.frac (112279391859120812647053839021785977803430889321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106413770652217424210782779160669996719753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112279391859120812647053839021785977803430889321 : Int) * 8 * (106413770652217424210782779160669996719753125000 : Int) = (112279391859120812647053839021785977803430889321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK) = N3.frac (112279391859120812647053839021785977803430889321) (106413770652217424210782779160669996719753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (106413770652217424210782779160669996719753125000 : Nat) := by decide +kernel
  have hInt25 : ((1160117681688 : Int)-1) * 106413770652217424210782779160669996719753125000 < (112279391859120812647053839021785977803430889321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (112279391859120812647053839021785977803430889321 : Int) * 1099511627776 ≤ (1160117681688 : Int) * 106413770652217424210782779160669996719753125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK)) = N3.frac (1160117681688) 1099511627776 := root129_rup_cert (1160117681688 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G038082F00LogUp = N3.frac (145014710211) (137438953472) := by simp only [q11EdgeS005G038082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1160117681688 : Int) * 137438953472 = (145014710211 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G038082F00LogArgument / pow2z q11EdgeS005G038082F00LogK)) = q11EdgeS005G038082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G038082F00LogY_exact : logCoordinate q11EdgeS005G038082F00LogDown = q11EdgeS005G038082F00LogY := by
  have hBridge1 : q11EdgeS005G038082F00LogDown = N3.frac (1160117681687) (1099511627776) := by simp only [q11EdgeS005G038082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1160117681687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60606053911 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082F00LogDown - (1 : Rat)) = N3.frac (60606053911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1160117681687 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259629309463 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F00LogDown + (1 : Rat)) = N3.frac (2259629309463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60606053911 : Int) * 1099511627776 * (2259629309463 : Int) = (60606053911 : Int) * 1099511627776 * (2259629309463 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082F00LogDown - (1 : Rat)) / (q11EdgeS005G038082F00LogDown + (1 : Rat))) = N3.frac (60606053911) (2259629309463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082F00LogDown = ((q11EdgeS005G038082F00LogDown - (1 : Rat)) / (q11EdgeS005G038082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082F00LogDown = N3.frac (60606053911) (2259629309463) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60606053911 : Int) * 2259629309463 = (60606053911 : Int) * 2259629309463 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082F00LogDown = q11EdgeS005G038082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082F00LogH0 : Rat := ((445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516 : Rat) / 445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955)
def q11EdgeS005G038082F00LogH1 : Rat := ((29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841 : Rat) / 87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195)
def q11EdgeS005G038082F00LogH2 : Rat := ((3418345002504913310420354441820452971334707803128445493740877651520314356256 : Rat) / 17082942165429299294550828865327959472906456654916247381630485832317743684155)
def q11EdgeS005G038082F00LogH3 : Rat := ((95645225999028564090765460401849277583082568558685 : Rat) / 669141965444673735060672323785740160810673113310799)
def q11EdgeS005G038082F00LogH4 : Rat := ((2081415874887501621496124 : Rat) / 18721723592675525478277353)
def q11EdgeS005G038082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F00LogP1 : Rat := ((3673093770663038395921 : Rat) / 5105924616184234221348369)
def q11EdgeS005G038082F00LogP2 : Rat := ((13491617848083617303096056938805492749438241 : Rat) / 26070466186156119547818402225418447823792458960161)
def q11EdgeS005G038082F00LogP3 : Rat := ((49555977473962201811438823934015776319427449587270097286495814961 : Rat) / 133113835055293241256240224924633450438232129778568161415302487005073327409)
def q11EdgeS005G038082F00LogP4 : Rat := ((182023752158728416501711766761401917410835058124731579133801341870529692896821073174081 : Rat) / 679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921)
def q11EdgeS005G038082F00LogP5 : Rat := ((668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601 : Rat) / 3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849)
def q11EdgeS005G038082F00LogP6 : Rat := ((2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521 : Rat) / 17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281)
theorem q11EdgeS005G038082F00LogH6_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 6 0 = q11EdgeS005G038082F00LogH6 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082F00LogH5_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 5 1 = q11EdgeS005G038082F00LogH5 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3673093770663038395921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5105924616184234221348369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH6)) = q11EdgeS005G038082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 5 0 q11EdgeS005G038082F00LogH6 q11EdgeS005G038082F00LogH5 q11EdgeS005G038082F00LogH6_exact hBridge32
theorem q11EdgeS005G038082F00LogH4_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 4 2 = q11EdgeS005G038082F00LogH4 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH4 = N3.frac (2081415874887501621496124) (18721723592675525478277353) := by simp only [q11EdgeS005G038082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56165170778026576434832059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3673093770663038395921 : Int) * (1 : Int) * (56165170778026576434832059 : Int) = (3673093770663038395921 : Int) * 5105924616184234221348369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH5) = N3.frac (3673093770663038395921) (56165170778026576434832059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56165170778026576434832059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18721723592675525478277353 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56165170778026576434832059 + (3673093770663038395921 : Int) * 9) * (18721723592675525478277353 : Int) = (2081415874887501621496124 : Int) * 9 * 56165170778026576434832059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH5)) = N3.frac (2081415874887501621496124) (18721723592675525478277353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18721723592675525478277353 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18721723592675525478277353 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2081415874887501621496124 : Int) * 18721723592675525478277353 = (2081415874887501621496124 : Int) * 18721723592675525478277353 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH5)) = q11EdgeS005G038082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 4 1 q11EdgeS005G038082F00LogH5 q11EdgeS005G038082F00LogH4 q11EdgeS005G038082F00LogH5_exact hBridge32
theorem q11EdgeS005G038082F00LogH3_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 3 3 = q11EdgeS005G038082F00LogH3 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH3 = N3.frac (95645225999028564090765460401849277583082568558685) (669141965444673735060672323785740160810673113310799) := by simp only [q11EdgeS005G038082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F00LogH4 = N3.frac (2081415874887501621496124) (18721723592675525478277353) := by simp only [q11EdgeS005G038082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18721723592675525478277353 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (95591709349239105008667474826534308687239016187257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3673093770663038395921 : Int) * (2081415874887501621496124 : Int) * (95591709349239105008667474826534308687239016187257 : Int) = (7645235684208440299712225044995556549078910204 : Int) * 5105924616184234221348369 * 18721723592675525478277353 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH4) = N3.frac (7645235684208440299712225044995556549078910204) (95591709349239105008667474826534308687239016187257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (95591709349239105008667474826534308687239016187257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (669141965444673735060672323785740160810673113310799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 95591709349239105008667474826534308687239016187257 + (7645235684208440299712225044995556549078910204 : Int) * 7) * (669141965444673735060672323785740160810673113310799 : Int) = (95645225999028564090765460401849277583082568558685 : Int) * 7 * 95591709349239105008667474826534308687239016187257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH4)) = N3.frac (95645225999028564090765460401849277583082568558685) (669141965444673735060672323785740160810673113310799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (669141965444673735060672323785740160810673113310799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (669141965444673735060672323785740160810673113310799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (95645225999028564090765460401849277583082568558685 : Int) * 669141965444673735060672323785740160810673113310799 = (95645225999028564090765460401849277583082568558685 : Int) * 669141965444673735060672323785740160810673113310799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH4)) = q11EdgeS005G038082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 3 2 q11EdgeS005G038082F00LogH4 q11EdgeS005G038082F00LogH3 q11EdgeS005G038082F00LogH4_exact hBridge32
theorem q11EdgeS005G038082F00LogH2_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 2 4 = q11EdgeS005G038082F00LogH2 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH2 = N3.frac (3418345002504913310420354441820452971334707803128445493740877651520314356256) (17082942165429299294550828865327959472906456654916247381630485832317743684155) := by simp only [q11EdgeS005G038082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F00LogH3 = N3.frac (95645225999028564090765460401849277583082568558685) (669141965444673735060672323785740160810673113310799) := by simp only [q11EdgeS005G038082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (669141965444673735060672323785740160810673113310799 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3416588433085859858910165773065591894581291330983249476326097166463548736831 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3673093770663038395921 : Int) * (95645225999028564090765460401849277583082568558685 : Int) * (3416588433085859858910165773065591894581291330983249476326097166463548736831 : Int) = (351313883810690302037733750972215350683294429039203482956097011353123885 : Int) * 5105924616184234221348369 * 669141965444673735060672323785740160810673113310799 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH3) = N3.frac (351313883810690302037733750972215350683294429039203482956097011353123885) (3416588433085859858910165773065591894581291330983249476326097166463548736831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3416588433085859858910165773065591894581291330983249476326097166463548736831 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17082942165429299294550828865327959472906456654916247381630485832317743684155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3416588433085859858910165773065591894581291330983249476326097166463548736831 + (351313883810690302037733750972215350683294429039203482956097011353123885 : Int) * 5) * (17082942165429299294550828865327959472906456654916247381630485832317743684155 : Int) = (3418345002504913310420354441820452971334707803128445493740877651520314356256 : Int) * 5 * 3416588433085859858910165773065591894581291330983249476326097166463548736831 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH3)) = N3.frac (3418345002504913310420354441820452971334707803128445493740877651520314356256) (17082942165429299294550828865327959472906456654916247381630485832317743684155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17082942165429299294550828865327959472906456654916247381630485832317743684155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17082942165429299294550828865327959472906456654916247381630485832317743684155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3418345002504913310420354441820452971334707803128445493740877651520314356256 : Int) * 17082942165429299294550828865327959472906456654916247381630485832317743684155 = (3418345002504913310420354441820452971334707803128445493740877651520314356256 : Int) * 17082942165429299294550828865327959472906456654916247381630485832317743684155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH3)) = q11EdgeS005G038082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 2 3 q11EdgeS005G038082F00LogH3 q11EdgeS005G038082F00LogH2 q11EdgeS005G038082F00LogH3_exact hBridge32
theorem q11EdgeS005G038082F00LogH1_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 1 5 = q11EdgeS005G038082F00LogH1 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH1 = N3.frac (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841) (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195) := by simp only [q11EdgeS005G038082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F00LogH2 = N3.frac (3418345002504913310420354441820452971334707803128445493740877651520314356256) (17082942165429299294550828865327959472906456654916247381630485832317743684155) := by simp only [q11EdgeS005G038082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17082942165429299294550828865327959472906456654916247381630485832317743684155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3673093770663038395921 : Int) * (3418345002504913310420354441820452971334707803128445493740877651520314356256 : Int) * (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) = (12555901734677925462060504429704807010920404273644862509023718061827730054096220982837645971231776 : Int) * 5105924616184234221348369 * 17082942165429299294550828865327959472906456654916247381630485832317743684155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH2) = N3.frac (12555901734677925462060504429704807010920404273644862509023718061827730054096220982837645971231776) (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 + (12555901734677925462060504429704807010920404273644862509023718061827730054096220982837645971231776 : Int) * 3) * (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) = (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841 : Int) * 3 * 87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH2)) = N3.frac (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841) (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841 : Int) * 87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 = (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841 : Int) * 87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH2)) = q11EdgeS005G038082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 1 4 q11EdgeS005G038082F00LogH2 q11EdgeS005G038082F00LogH1 q11EdgeS005G038082F00LogH2_exact hBridge32
theorem q11EdgeS005G038082F00LogH0_exact : hsum (q11EdgeS005G038082F00LogY ^ 2) 0 6 = q11EdgeS005G038082F00LogH0 := by
  have hBridge1 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge8 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F00LogH0 = N3.frac (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516) (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955) := by simp only [q11EdgeS005G038082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F00LogH1 = N3.frac (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841) (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195) := by simp only [q11EdgeS005G038082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3673093770663038395921 : Int) * (29087294208173699933417260281768784224549203845496915691015141678823466483975886391158393151891362841 : Int) * (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) = (106840359161485893196754037402225930676864480876210237565938881575077470482945295325659754532660623120552521095351225371561 : Int) * 5105924616184234221348369 * 87224214919317066023865599332017238252614850323669812485518353882284916261765370510526666517760393195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH1) = N3.frac (106840359161485893196754037402225930676864480876210237565938881575077470482945295325659754532660623120552521095351225371561) (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 + (106840359161485893196754037402225930676864480876210237565938881575077470482945295325659754532660623120552521095351225371561 : Int) * 1) * (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) = (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516 : Int) * 1 * 445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH1)) = N3.frac (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516) (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516 : Int) * 445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 = (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516 : Int) * 445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F00LogY ^ 2) * q11EdgeS005G038082F00LogH1)) = q11EdgeS005G038082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 0 5 q11EdgeS005G038082F00LogH1 q11EdgeS005G038082F00LogH0 q11EdgeS005G038082F00LogH1_exact hBridge32
theorem q11EdgeS005G038082F00LogP0_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F00LogP0 := by
  have hBridge1 : q11EdgeS005G038082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082F00LogP1_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F00LogP1 := by
  have hBridge1 : q11EdgeS005G038082F00LogP1 = N3.frac (3673093770663038395921) (5105924616184234221348369) := by simp only [q11EdgeS005G038082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge10 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3673093770663038395921 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 1 * 5105924616184234221348369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F00LogP0 * (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3673093770663038395921 : Int) * 5105924616184234221348369 = (3673093770663038395921 : Int) * 5105924616184234221348369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F00LogP0 * (q11EdgeS005G038082F00LogY ^ 2)) = q11EdgeS005G038082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 0 q11EdgeS005G038082F00LogP0 q11EdgeS005G038082F00LogP1 q11EdgeS005G038082F00LogP0_exact hBridge19
theorem q11EdgeS005G038082F00LogP2_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F00LogP2 := by
  have hBridge1 : q11EdgeS005G038082F00LogP2 = N3.frac (13491617848083617303096056938805492749438241) (26070466186156119547818402225418447823792458960161) := by simp only [q11EdgeS005G038082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F00LogP1 = N3.frac (3673093770663038395921) (5105924616184234221348369) := by simp only [q11EdgeS005G038082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge10 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge9.trans hBridge8
  have hInt11 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26070466186156119547818402225418447823792458960161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3673093770663038395921 : Int) * (3673093770663038395921 : Int) * (26070466186156119547818402225418447823792458960161 : Int) = (13491617848083617303096056938805492749438241 : Int) * 5105924616184234221348369 * 5105924616184234221348369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F00LogP1 * (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (13491617848083617303096056938805492749438241) (26070466186156119547818402225418447823792458960161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26070466186156119547818402225418447823792458960161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26070466186156119547818402225418447823792458960161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13491617848083617303096056938805492749438241 : Int) * 26070466186156119547818402225418447823792458960161 = (13491617848083617303096056938805492749438241 : Int) * 26070466186156119547818402225418447823792458960161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F00LogP1 * (q11EdgeS005G038082F00LogY ^ 2)) = q11EdgeS005G038082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 1 q11EdgeS005G038082F00LogP1 q11EdgeS005G038082F00LogP2 q11EdgeS005G038082F00LogP1_exact hBridge19
theorem q11EdgeS005G038082F00LogP3_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F00LogP3 := by
  have hBridge1 : q11EdgeS005G038082F00LogP3 = N3.frac (49555977473962201811438823934015776319427449587270097286495814961) (133113835055293241256240224924633450438232129778568161415302487005073327409) := by simp only [q11EdgeS005G038082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F00LogP2 = N3.frac (13491617848083617303096056938805492749438241) (26070466186156119547818402225418447823792458960161) := by simp only [q11EdgeS005G038082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge10 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge9.trans hBridge8
  have hInt11 : (26070466186156119547818402225418447823792458960161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (133113835055293241256240224924633450438232129778568161415302487005073327409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13491617848083617303096056938805492749438241 : Int) * (3673093770663038395921 : Int) * (133113835055293241256240224924633450438232129778568161415302487005073327409 : Int) = (49555977473962201811438823934015776319427449587270097286495814961 : Int) * 26070466186156119547818402225418447823792458960161 * 5105924616184234221348369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F00LogP2 * (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (49555977473962201811438823934015776319427449587270097286495814961) (133113835055293241256240224924633450438232129778568161415302487005073327409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133113835055293241256240224924633450438232129778568161415302487005073327409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (133113835055293241256240224924633450438232129778568161415302487005073327409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (49555977473962201811438823934015776319427449587270097286495814961 : Int) * 133113835055293241256240224924633450438232129778568161415302487005073327409 = (49555977473962201811438823934015776319427449587270097286495814961 : Int) * 133113835055293241256240224924633450438232129778568161415302487005073327409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F00LogP2 * (q11EdgeS005G038082F00LogY ^ 2)) = q11EdgeS005G038082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 2 q11EdgeS005G038082F00LogP2 q11EdgeS005G038082F00LogP3 q11EdgeS005G038082F00LogP2_exact hBridge19
theorem q11EdgeS005G038082F00LogP4_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F00LogP4 := by
  have hBridge1 : q11EdgeS005G038082F00LogP4 = N3.frac (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081) (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921) := by simp only [q11EdgeS005G038082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F00LogP3 = N3.frac (49555977473962201811438823934015776319427449587270097286495814961) (133113835055293241256240224924633450438232129778568161415302487005073327409) := by simp only [q11EdgeS005G038082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge10 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge9.trans hBridge8
  have hInt11 : (133113835055293241256240224924633450438232129778568161415302487005073327409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49555977473962201811438823934015776319427449587270097286495814961 : Int) * (3673093770663038395921 : Int) * (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 : Int) = (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081 : Int) * 133113835055293241256240224924633450438232129778568161415302487005073327409 * 5105924616184234221348369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F00LogP3 * (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081) (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081 : Int) * 679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 = (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081 : Int) * 679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F00LogP3 * (q11EdgeS005G038082F00LogY ^ 2)) = q11EdgeS005G038082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 3 q11EdgeS005G038082F00LogP3 q11EdgeS005G038082F00LogP4 q11EdgeS005G038082F00LogP3_exact hBridge19
theorem q11EdgeS005G038082F00LogP5_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F00LogP5 := by
  have hBridge1 : q11EdgeS005G038082F00LogP5 = N3.frac (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601) (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849) := by simp only [q11EdgeS005G038082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F00LogP4 = N3.frac (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081) (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921) := by simp only [q11EdgeS005G038082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge10 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge9.trans hBridge8
  have hInt11 : (679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (182023752158728416501711766761401917410835058124731579133801341870529692896821073174081 : Int) * (3673093770663038395921 : Int) * (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 : Int) = (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601 : Int) * 679669207163509605380770903885848609760635197327297240146896264017804542299470419562545453385145921 * 5105924616184234221348369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F00LogP4 * (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601) (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601 : Int) * 3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 = (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601 : Int) * 3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F00LogP4 * (q11EdgeS005G038082F00LogY ^ 2)) = q11EdgeS005G038082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 4 q11EdgeS005G038082F00LogP4 q11EdgeS005G038082F00LogP5 q11EdgeS005G038082F00LogP4_exact hBridge19
theorem q11EdgeS005G038082F00LogP6_exact : (q11EdgeS005G038082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F00LogP6 := by
  have hBridge1 : q11EdgeS005G038082F00LogP6 = N3.frac (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521) (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281) := by simp only [q11EdgeS005G038082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F00LogP5 = N3.frac (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601) (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849) := by simp only [q11EdgeS005G038082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge10 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge9.trans hBridge8
  have hInt11 : (3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (668590310166938134425247635083373815491963594952793244722760529809851677924240077921340038692862430233323601 : Int) * (3673093770663038395921 : Int) * (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 : Int) = (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521 : Int) * 3470339735718585558222356705011012884199974092388457203593379702578569845825343913588671814115070019759979904777092440352849 * 5105924616184234221348369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F00LogP5 * (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521) (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521 : Int) * 17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 = (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521 : Int) * 17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F00LogP5 * (q11EdgeS005G038082F00LogY ^ 2)) = q11EdgeS005G038082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00LogY ^ 2) 5 q11EdgeS005G038082F00LogP5 q11EdgeS005G038082F00LogP6 q11EdgeS005G038082F00LogP5_exact hBridge19
def q11EdgeS005G038082F00LogPositive : QI := ⟨((-556843870145 : Rat) / 274877906944), ((-1113687740289 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082F00LogPositive_exact : logPos q11EdgeS005G038082F00LogArgument q11EdgeS005G038082F00LogK = q11EdgeS005G038082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082F00LogArgument q11EdgeS005G038082F00LogK q11EdgeS005G038082F00LogDown q11EdgeS005G038082F00LogUp q11EdgeS005G038082F00LogY q11EdgeS005G038082F00LogH0 q11EdgeS005G038082F00LogP6 q11EdgeS005G038082F00LogPositive
    q11EdgeS005G038082F00LogDown_exact q11EdgeS005G038082F00LogUp_exact q11EdgeS005G038082F00LogY_exact q11EdgeS005G038082F00LogH0_exact q11EdgeS005G038082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F00LogDown = N3.frac (1160117681687) (1099511627776) := by simp only [q11EdgeS005G038082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F00LogUp = N3.frac (145014710211) (137438953472) := by simp only [q11EdgeS005G038082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F00LogY = N3.frac (60606053911) (2259629309463) := by simp only [q11EdgeS005G038082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082F00LogH0 = N3.frac (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516) (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955) := by simp only [q11EdgeS005G038082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082F00LogP6 = N3.frac (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521) (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281) := by simp only [q11EdgeS005G038082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1160117681687 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2259629309463 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2259629309463 ≤ (60606053911 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60606053911 : Int) * (445467106443046632531732531180482212736340206337394884698716334045824874351402080872538542565966646492317973634155547737320516 : Int) * (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) = (26998003468664459662305188202956793456075205374121018237346031133677547079405875671798652830178342851141302157425907717127781259382338076 : Int) * 2259629309463 * 445360266083885146638535777143079986805663341856518674461150395164249796880919135577212882811433985869197421113060196511948955 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0) = N3.frac (26998003468664459662305188202956793456075205374121018237346031133677547079405875671798652830178342851141302157425907717127781259382338076) (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (26998003468664459662305188202956793456075205374121018237346031133677547079405875671798652830178342851141302157425907717127781259382338076 : Int) * (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) = (53996006937328919324610376405913586912150410748242036474692062267355094158811751343597305660356685702282604314851815434255562518764676152 : Int) * 1 * 1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) = N3.frac (53996006937328919324610376405913586912150410748242036474692062267355094158811751343597305660356685702282604314851815434255562518764676152) (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40039033993600618648491524488572203802977642691028727809098922664585502982211614888899577083341325553685532234478464048537223174035622319241559414096580245298103 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60606053911 : Int) * (2455794903399849168314210137509334253513539903408513272753285683945809422851708921871007114402177283226788144560894424167551431521 : Int) * (40039033993600618648491524488572203802977642691028727809098922664585502982211614888899577083341325553685532234478464048537223174035622319241559414096580245298103 : Int) = (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * 2259629309463 * 17719293083127815789454050570581875201194000122998008852677191294917817607695344925505492451032941770387206548129079616551149678671671016998910653281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) = N3.frac (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631) (40039033993600618648491524488572203802977642691028727809098922664585502982211614888899577083341325553685532234478464048537223174035622319241559414096580245298103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2259629309463 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (60606053911 : Int) * (60606053911 : Int) * (5105924616184234221348369 : Int) = (3673093770663038395921 : Int) * 2259629309463 * 2259629309463 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) = N3.frac (3673093770663038395921) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082F00LogY ^ 2) = (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogY) := pow_two q11EdgeS005G038082F00LogY
  have hBridge38 : (q11EdgeS005G038082F00LogY ^ 2) = N3.frac (3673093770663038395921) (5105924616184234221348369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5105924616184234221348369 - (3673093770663038395921 : Int) * 1) * (5105924616184234221348369 : Int) = (5102251522413571182952448 : Int) * 1 * 5105924616184234221348369 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2)) = N3.frac (5102251522413571182952448) (5105924616184234221348369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40039033993600618648491524488572203802977642691028727809098922664585502982211614888899577083341325553685532234478464048537223174035622319241559414096580245298103 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5105924616184234221348369 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (40010230762569925043700159435816940925649921196363239715540770587907782521851962385833427218373314683387424837136956236710995214479564426270244490464223586942976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5102251522413571182952448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * 5105924616184234221348369 * (40010230762569925043700159435816940925649921196363239715540770587907782521851962385833427218373314683387424837136956236710995214479564426270244490464223586942976 : Int) = (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * 40039033993600618648491524488572203802977642691028727809098922664585502982211614888899577083341325553685532234478464048537223174035622319241559414096580245298103 * (5102251522413571182952448 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))) = N3.frac (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631) (40010230762569925043700159435816940925649921196363239715540770587907782521851962385833427218373314683387424837136956236710995214479564426270244490464223586942976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (40010230762569925043700159435816940925649921196363239715540770587907782521851962385833427218373314683387424837136956236710995214479564426270244490464223586942976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * (20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 : Int) = (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * 1 * 40010230762569925043700159435816940925649921196363239715540770587907782521851962385833427218373314683387424837136956236710995214479564426270244490464223586942976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2)))) = N3.frac (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631) (20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS005G038082F00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G038082F00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G038082F00LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G038082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((145014710211 : Int) * 1099511627776 - (1160117681687 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082F00LogUp - q11EdgeS005G038082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1160117681687 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1160117681687 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1160117681687 : Int) = (1 : Int) * 1099511627776 * (1160117681687 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082F00LogUp - q11EdgeS005G038082F00LogDown) / q11EdgeS005G038082F00LogDown) = N3.frac (1) (1160117681687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((53996006937328919324610376405913586912150410748242036474692062267355094158811751343597305660356685702282604314851815434255562518764676152 : Int) * 20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 - (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * 1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165) * (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) = (413251812900360344496280447716781483437929696830190400996273522458843616875673377815643061563736763680737274050121728907525581508670387842109023982936968872907209 : Int) * 1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 * 20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) = N3.frac (413251812900360344496280447716781483437929696830190400996273522458843616875673377815643061563736763680737274050121728907525581508670387842109023982936968872907209) (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082F00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((413251812900360344496280447716781483437929696830190400996273522458843616875673377815643061563736763680737274050121728907525581508670387842109023982936968872907209 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880) * (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 : Int) = (-1487974486878145897100474644529829280064580017788834698647573189712642723625023610239764468784528666813137670211346198526613136100473267028959232272045171858780975040270151701127 : Int) * 7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogK : Rat) * L2.hi)) = N3.frac (-1487974486878145897100474644529829280064580017788834698647573189712642723625023610239764468784528666813137670211346198526613136100473267028959232272045171858780975040270151701127) (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((53996006937328919324610376405913586912150410748242036474692062267355094158811751343597305660356685702282604314851815434255562518764676152 : Int) * 20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 + (148836038309810295884119532581273435034160540554426088064844679563604233083882466277393944163322900963022238328633228893477923355626950728631 : Int) * 1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165) * (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) = (413251812900360344610884197215335411268701736917770945972577138685751704685603781079618321038326262714330611055880362649052705021717974090087024966769720933953079 : Int) * 1006349110513387333131037093771237889534656208336898196797813361045583342990469317565080422305348119530424268511724628695046298414954461165 * 20005115381284962521850079717908470462824960598181619857770385293953891260925981192916713609186657341693712418568478118355497607239782213135122245232111793471488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) = N3.frac (413251812900360344610884197215335411268701736917770945972577138685751704685603781079618321038326262714330611055880362649052705021717974090087024966769720933953079) (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1160117681687 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((413251812900360344610884197215335411268701736917770945972577138685751704685603781079618321038326262714330611055880362649052705021717974090087024966769720933953079 : Int) * 1160117681687 + (1 : Int) * 7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880) * (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) = (413251812906999299902553222545478328286778437652727606309335421394735482441767806664339856872387255378002427912371787074416027706343331415754485136548373697867319 : Int) * 7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 * 1160117681687 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogUp - q11EdgeS005G038082F00LogDown) / q11EdgeS005G038082F00LogDown)) = N3.frac (413251812906999299902553222545478328286778437652727606309335421394735482441767806664339856872387255378002427912371787074416027706343331415754485136548373697867319) (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082F00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((413251812906999299902553222545478328286778437652727606309335421394735482441767806664339856872387255378002427912371787074416027706343331415754485136548373697867319 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880) * (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 : Int) = (-1487974486877512756972398216775037927166784761851571067904772979863591092031145891899537957810119563421959161635824667669856288333490279071925496911902144240264894546987538984313 : Int) * 7701969421794710570912280691394761128187609830299923645241598338172248135456502759272934739536863076552079281148864075566866578787316152057022064414363040486522880 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogUp - q11EdgeS005G038082F00LogDown) / q11EdgeS005G038082F00LogDown)) + ((q11EdgeS005G038082F00LogK : Rat) * L2.lo)) = N3.frac (-1487974486877512756972398216775037927166784761851571067904772979863591092031145891899537957810119563421959161635824667669856288333490279071925496911902144240264894546987538984313) (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-2227375480580 : Int) * 734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 ≤ (-1487974486878145897100474644529829280064580017788834698647573189712642723625023610239764468784528666813137670211346198526613136100473267028959232272045171858780975040270151701127 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-1487974486878145897100474644529829280064580017788834698647573189712642723625023610239764468784528666813137670211346198526613136100473267028959232272045171858780975040270151701127 : Int) * 1099511627776 < ((-2227375480580 : Int)+1) * 734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogK : Rat) * L2.hi))) = N3.frac (-2227375480580) 1099511627776 := root129_rdn_cert (-2227375480580 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-2227375480578 : Int)-1) * 734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 < (-1487974486877512756972398216775037927166784761851571067904772979863591092031145891899537957810119563421959161635824667669856288333490279071925496911902144240264894546987538984313 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-1487974486877512756972398216775037927166784761851571067904772979863591092031145891899537957810119563421959161635824667669856288333490279071925496911902144240264894546987538984313 : Int) * 1099511627776 ≤ (-2227375480578 : Int) * 734517042331191117373683995379901993578682883291237225078735193078255475564623142173093294099508578925331047167669684940992982748729338842107969705044082688000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogUp - q11EdgeS005G038082F00LogDown) / q11EdgeS005G038082F00LogDown)) + ((q11EdgeS005G038082F00LogK : Rat) * L2.lo))) = N3.frac (-2227375480578) 1099511627776 := root129_rup_cert (-2227375480578 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082F00LogPositive.lo = N3.frac (-556843870145) (274877906944) := by simp only [q11EdgeS005G038082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082F00LogPositive.hi = N3.frac (-1113687740289) (549755813888) := by simp only [q11EdgeS005G038082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-2227375480580 : Int) * 274877906944 = (-556843870145 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogK : Rat) * L2.hi))) = q11EdgeS005G038082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-2227375480578 : Int) * 549755813888 = (-1113687740289 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F00LogY * q11EdgeS005G038082F00LogP6) / ((1 : Rat) - (q11EdgeS005G038082F00LogY ^ 2))))) + ((q11EdgeS005G038082F00LogUp - q11EdgeS005G038082F00LogDown) / q11EdgeS005G038082F00LogDown)) + ((q11EdgeS005G038082F00LogK : Rat) * L2.lo))) = q11EdgeS005G038082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082F00LogValue : QI := ⟨((-556843870145 : Rat) / 274877906944), ((-1113687740289 : Rat) / 549755813888)⟩
theorem q11EdgeS005G038082F00LogValue_exact : logI q11EdgeS005G038082F00LogArgument = q11EdgeS005G038082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082F00LogArgument q11EdgeS005G038082F00LogK q11EdgeS005G038082F00LogPositive q11EdgeS005G038082F00LogValue q11EdgeS005G038082F00LogK_exact q11EdgeS005G038082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F00LogArgument = N3.frac (112279391859120812647053839021785977803430889321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (112279391859120812647053839021785977803430889321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F00LogPositive.lo = N3.frac (-556843870145) (274877906944) := by simp only [q11EdgeS005G038082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082F00LogPositive.hi = N3.frac (-1113687740289) (549755813888) := by simp only [q11EdgeS005G038082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082F00LogValue.lo = N3.frac (-556843870145) (274877906944) := by simp only [q11EdgeS005G038082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082F00LogValue.hi = N3.frac (-1113687740289) (549755813888) := by simp only [q11EdgeS005G038082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-556843870145 : Int) * 274877906944 = (-556843870145 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F00LogPositive.lo = q11EdgeS005G038082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1113687740289 : Int) * 549755813888 = (-1113687740289 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082F00LogPositive.hi = q11EdgeS005G038082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082F00AtanMagnitude : Rat := ((325943865205107279834861 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082F00AtanReduced : Rat := ((77717363531425000000000 : Rat) / 325943865205107279834861)
def q11EdgeS005G038082F00AtanRatio : Rat := ((-15074411079407279834861 : Rat) / 1381492824351854119339444)
def q11EdgeS005G038082F00AtanDown : Rat := ((-11997521791 : Rat) / 1099511627776)
def q11EdgeS005G038082F00AtanUp : Rat := ((-5998760895 : Rat) / 549755813888)
def q11EdgeS005G038082F00AtanIndex : Nat := 1
theorem q11EdgeS005G038082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082F00AtanArgument = q11EdgeS005G038082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082F00AtanArgument = N3.frac (325943865205107279834861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 77717363531425000000000 ≤ (325943865205107279834861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G038082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G038082F00AtanMagnitude = N3.frac (325943865205107279834861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (325943865205107279834861 : Int) * 77717363531425000000000 = (325943865205107279834861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082F00AtanArgument = q11EdgeS005G038082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G038082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082F00AtanMagnitude = q11EdgeS005G038082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G038082F00AtanMagnitude = N3.frac (325943865205107279834861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (325943865205107279834861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (325943865205107279834861 : Int) = (77717363531425000000000 : Int) * 1 * (325943865205107279834861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082F00AtanMagnitude) = N3.frac (77717363531425000000000) (325943865205107279834861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082F00AtanReduced = N3.frac (77717363531425000000000) (325943865205107279834861) := by simp only [q11EdgeS005G038082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 325943865205107279834861 = (77717363531425000000000 : Int) * 325943865205107279834861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082F00AtanMagnitude) = q11EdgeS005G038082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082F00AtanIndex_exact : atIdx q11EdgeS005G038082F00AtanReduced = q11EdgeS005G038082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G038082F00AtanReduced = N3.frac (77717363531425000000000) (325943865205107279834861) := by simp only [q11EdgeS005G038082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (325943865205107279834861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 325943865205107279834861 ≤ (77717363531425000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G038082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (325943865205107279834861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (77717363531425000000000 : Int) * 8 < (3 : Int) * 325943865205107279834861 := by decide +kernel
  have hBridge25 : q11EdgeS005G038082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G038082F00AtanIndex]
theorem q11EdgeS005G038082F00AtanRatio_exact : (q11EdgeS005G038082F00AtanReduced - (q11EdgeS005G038082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082F00AtanReduced * ((q11EdgeS005G038082F00AtanIndex : Rat) / 4)) = q11EdgeS005G038082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G038082F00AtanReduced = N3.frac (77717363531425000000000) (325943865205107279834861) := by simp only [q11EdgeS005G038082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G038082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G038082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1303775460820429119339444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 4 - (1 : Int) * 325943865205107279834861) * (1303775460820429119339444 : Int) = (-15074411079407279834861 : Int) * 325943865205107279834861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082F00AtanReduced - ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15074411079407279834861) (1303775460820429119339444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (1 : Int) * (325943865205107279834861 : Int) = (19429340882856250000000 : Int) * 325943865205107279834861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F00AtanReduced * ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (19429340882856250000000) (325943865205107279834861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 325943865205107279834861 + (19429340882856250000000 : Int) * 1) * (325943865205107279834861 : Int) = (345373206087963529834861 : Int) * 1 * 325943865205107279834861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082F00AtanReduced * ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (345373206087963529834861) (325943865205107279834861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1303775460820429119339444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (325943865205107279834861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1381492824351854119339444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (345373206087963529834861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-15074411079407279834861 : Int) * 325943865205107279834861 * (1381492824351854119339444 : Int) = (-15074411079407279834861 : Int) * 1303775460820429119339444 * (345373206087963529834861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082F00AtanReduced - ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F00AtanReduced * ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15074411079407279834861) (1381492824351854119339444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082F00AtanRatio = N3.frac (-15074411079407279834861) (1381492824351854119339444) := by simp only [q11EdgeS005G038082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1381492824351854119339444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1381492824351854119339444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-15074411079407279834861 : Int) * 1381492824351854119339444 = (-15074411079407279834861 : Int) * 1381492824351854119339444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082F00AtanReduced - ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F00AtanReduced * ((q11EdgeS005G038082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082F00AtanDown_exact : rdn q11EdgeS005G038082F00AtanRatio = q11EdgeS005G038082F00AtanDown := by
  have hBridge1 : q11EdgeS005G038082F00AtanRatio = N3.frac (-15074411079407279834861) (1381492824351854119339444) := by simp only [q11EdgeS005G038082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1381492824351854119339444 : Nat) := by decide +kernel
  have hInt3 : (-11997521791 : Int) * 1381492824351854119339444 ≤ (-15074411079407279834861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-15074411079407279834861 : Int) * 1099511627776 < ((-11997521791 : Int)+1) * 1381492824351854119339444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082F00AtanRatio) = N3.frac (-11997521791) 1099511627776 := root129_rdn_cert (-11997521791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11997521791 : Int) * 1099511627776 = (-11997521791 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082F00AtanRatio) = q11EdgeS005G038082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082F00AtanUp_exact : rup q11EdgeS005G038082F00AtanRatio = q11EdgeS005G038082F00AtanUp := by
  have hBridge1 : q11EdgeS005G038082F00AtanRatio = N3.frac (-15074411079407279834861) (1381492824351854119339444) := by simp only [q11EdgeS005G038082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1381492824351854119339444 : Nat) := by decide +kernel
  have hInt3 : ((-11997521790 : Int)-1) * 1381492824351854119339444 < (-15074411079407279834861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-15074411079407279834861 : Int) * 1099511627776 ≤ (-11997521790 : Int) * 1381492824351854119339444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082F00AtanRatio) = N3.frac (-11997521790) 1099511627776 := root129_rup_cert (-11997521790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F00AtanUp = N3.frac (-5998760895) (549755813888) := by simp only [q11EdgeS005G038082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11997521790 : Int) * 549755813888 = (-5998760895 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082F00AtanRatio) = q11EdgeS005G038082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082F00AtanH0 : Rat := ((8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G038082F00AtanH1 : Rat := ((2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G038082F00AtanH2 : Rat := ((1224320892720898147285582481236891919255197471097091701251205006486230359493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G038082F00AtanH3 : Rat := ((144675264367543112071756644458871179327100461358655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G038082F00AtanH4 : Rat := ((13296888550998791243138807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F00AtanP1 : Rat := ((143940529125519847681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082F00AtanP2 : Rat := ((20718875924934627566160358659861441077761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082F00AtanP3 : Rat := ((2982285963521084732510436966317098864441385848214717196522241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082F00AtanP4 : Rat := ((429271819592835718933726673009443069047866345495640917673268618095452033248773121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082F00AtanP5 : Rat := ((61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082F00AtanP6 : Rat := ((8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082F00AtanH6_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 6 0 = q11EdgeS005G038082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082F00AtanH5_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 5 1 = q11EdgeS005G038082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-143940529125519847681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH6)) = q11EdgeS005G038082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F00AtanDown ^ 2) 5 0 q11EdgeS005G038082F00AtanH6 q11EdgeS005G038082F00AtanH5 q11EdgeS005G038082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3248c187e23dfe53 : q11EdgeS005G038082F00AtanH4 = N3.frac (13296888550998791243138807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanH4_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 4 2 = q11EdgeS005G038082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH4 = N3.frac (13296888550998791243138807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3248c187e23dfe53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-143940529125519847681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-143940529125519847681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH5) = N3.frac (-143940529125519847681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-143940529125519847681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296888550998791243138807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH5)) = N3.frac (13296888550998791243138807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296888550998791243138807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296888550998791243138807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH5)) = q11EdgeS005G038082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F00AtanDown ^ 2) 4 1 q11EdgeS005G038082F00AtanH5 q11EdgeS005G038082F00AtanH4 q11EdgeS005G038082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96b06bdb1e51ca29 : q11EdgeS005G038082F00AtanH3 = N3.frac (144675264367543112071756644458871179327100461358655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanH3_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 3 3 = q11EdgeS005G038082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH3 = N3.frac (144675264367543112071756644458871179327100461358655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96b06bdb1e51ca29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F00AtanH4 = N3.frac (13296888550998791243138807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3248c187e23dfe53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-143940529125519847681 : Int) * (13296888550998791243138807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1913961173753832915450568577262802690980056567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH4) = N3.frac (-1913961173753832915450568577262802690980056567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1913961173753832915450568577262802690980056567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144675264367543112071756644458871179327100461358655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH4)) = N3.frac (144675264367543112071756644458871179327100461358655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144675264367543112071756644458871179327100461358655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144675264367543112071756644458871179327100461358655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH4)) = q11EdgeS005G038082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F00AtanDown ^ 2) 3 2 q11EdgeS005G038082F00AtanH4 q11EdgeS005G038082F00AtanH3 q11EdgeS005G038082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_152269565a8ea9c7 : q11EdgeS005G038082F00AtanH2 = N3.frac (1224320892720898147285582481236891919255197471097091701251205006486230359493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanH2_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 2 4 = q11EdgeS005G038082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH2 = N3.frac (1224320892720898147285582481236891919255197471097091701251205006486230359493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_152269565a8ea9c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F00AtanH3 = N3.frac (144675264367543112071756644458871179327100461358655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96b06bdb1e51ca29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-143940529125519847681 : Int) * (144675264367543112071756644458871179327100461358655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-20824634104438623128537355590122442649773887542447345413618201911029055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH3) = N3.frac (-20824634104438623128537355590122442649773887542447345413618201911029055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-20824634104438623128537355590122442649773887542447345413618201911029055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224320892720898147285582481236891919255197471097091701251205006486230359493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH3)) = N3.frac (1224320892720898147285582481236891919255197471097091701251205006486230359493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224320892720898147285582481236891919255197471097091701251205006486230359493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224320892720898147285582481236891919255197471097091701251205006486230359493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH3)) = q11EdgeS005G038082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F00AtanDown ^ 2) 2 3 q11EdgeS005G038082F00AtanH3 q11EdgeS005G038082F00AtanH2 q11EdgeS005G038082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23c29b75beca58ea : q11EdgeS005G038082F00AtanH1 = N3.frac (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanH1_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 1 5 = q11EdgeS005G038082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH1 = N3.frac (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23c29b75beca58ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F00AtanH2 = N3.frac (1224320892720898147285582481236891919255197471097091701251205006486230359493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_152269565a8ea9c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-143940529125519847681 : Int) * (1224320892720898147285582481236891919255197471097091701251205006486230359493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-176229397117674900642399733515172213825635124171949727379291760824216838693138843544439232385733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH2) = N3.frac (-176229397117674900642399733515172213825635124171949727379291760824216838693138843544439232385733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-176229397117674900642399733515172213825635124171949727379291760824216838693138843544439232385733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH2)) = N3.frac (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH2)) = q11EdgeS005G038082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F00AtanDown ^ 2) 1 4 q11EdgeS005G038082F00AtanH2 q11EdgeS005G038082F00AtanH1 q11EdgeS005G038082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4cf5274530c83cd4 : q11EdgeS005G038082F00AtanH0 = N3.frac (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanH0_exact : hsum (-q11EdgeS005G038082F00AtanDown ^ 2) 0 6 = q11EdgeS005G038082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge8 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (-143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F00AtanH0 = N3.frac (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cf5274530c83cd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F00AtanH1 = N3.frac (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23c29b75beca58ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-143940529125519847681 : Int) * (2466888797091533470265607670892317520152298088197761999561453765273839566437946696432976771179359547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-355085278747172495188131935657150503349998819863478622785664012972601962470304962791687238562933357420224764070573160507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH1) = N3.frac (-355085278747172495188131935657150503349998819863478622785664012972601962470304962791687238562933357420224764070573160507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-355085278747172495188131935657150503349998819863478622785664012972601962470304962791687238562933357420224764070573160507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH1)) = N3.frac (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F00AtanDown ^ 2)) * q11EdgeS005G038082F00AtanH1)) = q11EdgeS005G038082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F00AtanDown ^ 2) 0 5 q11EdgeS005G038082F00AtanH1 q11EdgeS005G038082F00AtanH0 q11EdgeS005G038082F00AtanH1_exact hBridge33
theorem q11EdgeS005G038082F00AtanP0_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e830d3b2338c231a : q11EdgeS005G038082F00AtanP1 = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanP1_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP1 = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e830d3b2338c231a
  have hBridge2 : q11EdgeS005G038082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge10 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (143940529125519847681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F00AtanP0 * (q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143940529125519847681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (143940529125519847681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F00AtanP0 * (q11EdgeS005G038082F00AtanDown ^ 2)) = q11EdgeS005G038082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00AtanDown ^ 2) 0 q11EdgeS005G038082F00AtanP0 q11EdgeS005G038082F00AtanP1 q11EdgeS005G038082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5097ef17e9e0f94 : q11EdgeS005G038082F00AtanP2 = N3.frac (20718875924934627566160358659861441077761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanP2_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP2 = N3.frac (20718875924934627566160358659861441077761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5097ef17e9e0f94
  have hBridge2 : q11EdgeS005G038082F00AtanP1 = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e830d3b2338c231a
  have hBridge3 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge10 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143940529125519847681 : Int) * (143940529125519847681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20718875924934627566160358659861441077761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F00AtanP1 * (q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (20718875924934627566160358659861441077761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20718875924934627566160358659861441077761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20718875924934627566160358659861441077761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F00AtanP1 * (q11EdgeS005G038082F00AtanDown ^ 2)) = q11EdgeS005G038082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00AtanDown ^ 2) 1 q11EdgeS005G038082F00AtanP1 q11EdgeS005G038082F00AtanP2 q11EdgeS005G038082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c52ea81a7395f5e9 : q11EdgeS005G038082F00AtanP3 = N3.frac (2982285963521084732510436966317098864441385848214717196522241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanP3_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP3 = N3.frac (2982285963521084732510436966317098864441385848214717196522241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c52ea81a7395f5e9
  have hBridge2 : q11EdgeS005G038082F00AtanP2 = N3.frac (20718875924934627566160358659861441077761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5097ef17e9e0f94
  have hBridge3 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge10 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20718875924934627566160358659861441077761 : Int) * (143940529125519847681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2982285963521084732510436966317098864441385848214717196522241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F00AtanP2 * (q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (2982285963521084732510436966317098864441385848214717196522241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2982285963521084732510436966317098864441385848214717196522241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2982285963521084732510436966317098864441385848214717196522241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F00AtanP2 * (q11EdgeS005G038082F00AtanDown ^ 2)) = q11EdgeS005G038082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00AtanDown ^ 2) 2 q11EdgeS005G038082F00AtanP2 q11EdgeS005G038082F00AtanP3 q11EdgeS005G038082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8b3af53218a7b682 : q11EdgeS005G038082F00AtanP4 = N3.frac (429271819592835718933726673009443069047866345495640917673268618095452033248773121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanP4_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP4 = N3.frac (429271819592835718933726673009443069047866345495640917673268618095452033248773121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b3af53218a7b682
  have hBridge2 : q11EdgeS005G038082F00AtanP3 = N3.frac (2982285963521084732510436966317098864441385848214717196522241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c52ea81a7395f5e9
  have hBridge3 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge10 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2982285963521084732510436966317098864441385848214717196522241 : Int) * (143940529125519847681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (429271819592835718933726673009443069047866345495640917673268618095452033248773121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F00AtanP3 * (q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (429271819592835718933726673009443069047866345495640917673268618095452033248773121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429271819592835718933726673009443069047866345495640917673268618095452033248773121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (429271819592835718933726673009443069047866345495640917673268618095452033248773121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F00AtanP3 * (q11EdgeS005G038082F00AtanDown ^ 2)) = q11EdgeS005G038082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00AtanDown ^ 2) 3 q11EdgeS005G038082F00AtanP3 q11EdgeS005G038082F00AtanP4 q11EdgeS005G038082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e602ca0d47a3cec7 : q11EdgeS005G038082F00AtanP5 = N3.frac (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanP5_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP5 = N3.frac (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e602ca0d47a3cec7
  have hBridge2 : q11EdgeS005G038082F00AtanP4 = N3.frac (429271819592835718933726673009443069047866345495640917673268618095452033248773121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8b3af53218a7b682
  have hBridge3 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge10 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429271819592835718933726673009443069047866345495640917673268618095452033248773121 : Int) * (143940529125519847681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F00AtanP4 * (q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F00AtanP4 * (q11EdgeS005G038082F00AtanDown ^ 2)) = q11EdgeS005G038082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00AtanDown ^ 2) 4 q11EdgeS005G038082F00AtanP4 q11EdgeS005G038082F00AtanP5 q11EdgeS005G038082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d843a2348c9193de : q11EdgeS005G038082F00AtanP6 = N3.frac (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanP6_exact : (q11EdgeS005G038082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G038082F00AtanP6 = N3.frac (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d843a2348c9193de
  have hBridge2 : q11EdgeS005G038082F00AtanP5 = N3.frac (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e602ca0d47a3cec7
  have hBridge3 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11997521791 : Int) * (-11997521791 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (143940529125519847681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F00AtanDown ^ 2) = (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanDown) := pow_two q11EdgeS005G038082F00AtanDown
  have hBridge10 : (q11EdgeS005G038082F00AtanDown ^ 2) = N3.frac (143940529125519847681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61789612850867471402454384133806757083965595993468670268594702483578076028692491169948758728046982401 : Int) * (143940529125519847681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F00AtanP5 * (q11EdgeS005G038082F00AtanDown ^ 2)) = N3.frac (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F00AtanP5 * (q11EdgeS005G038082F00AtanDown ^ 2)) = q11EdgeS005G038082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F00AtanDown ^ 2) 5 q11EdgeS005G038082F00AtanP5 q11EdgeS005G038082F00AtanP6 q11EdgeS005G038082F00AtanP5_exact hBridge19
def q11EdgeS005G038082F00AtanSeries : QI := ⟨((-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079 : Rat) / (45045 * 2 ^ 520)), ((-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G038082F00AtanShifted : QI := ⟨((3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G038082F00AtanPositive : QI := ⟨((19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G038082F00AtanValue : QI := ⟨((183718622897 : Rat) / 137438953472), ((734874491589 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_17e49c92feafafa9 : q11EdgeS005G038082F00AtanSeries.lo = N3.frac (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a55a65d41e31aa3 : q11EdgeS005G038082F00AtanSeries.hi = N3.frac (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanSeries_exact : atser q11EdgeS005G038082F00AtanRatio = q11EdgeS005G038082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082F00AtanRatio q11EdgeS005G038082F00AtanDown q11EdgeS005G038082F00AtanUp q11EdgeS005G038082F00AtanH0 q11EdgeS005G038082F00AtanP6 q11EdgeS005G038082F00AtanSeries
    q11EdgeS005G038082F00AtanDown_exact q11EdgeS005G038082F00AtanUp_exact q11EdgeS005G038082F00AtanH0_exact q11EdgeS005G038082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F00AtanDown = N3.frac (-11997521791) (1099511627776) := by simp only [q11EdgeS005G038082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F00AtanUp = N3.frac (-5998760895) (549755813888) := by simp only [q11EdgeS005G038082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F00AtanH0 = N3.frac (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cf5274530c83cd4
  have hBridge7 : q11EdgeS005G038082F00AtanP6 = N3.frac (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d843a2348c9193de
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-11997521791 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-11997521791 : Int) * (8947140742292391090662571799054778994049080573333395993335449006400371408325884434428929461877114652567984266121499491387333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-107343516022796877403718461787261784183792903502082191938074140227057754441883157331408791859672586808389785341737833201514944488873403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanH0) = N3.frac (-107343516022796877403718461787261784183792903502082191938074140227057754441883157331408791859672586808389785341737833201514944488873403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G038082F00AtanDown) = N3.frac (11997521791) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11997521791) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11997521791 : Int) * (8894029568214884735870501129743049144466592576968090279932664925043462490034448864322772111448855463773106662585207662081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) = N3.frac (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) / (13 : Rat)) = N3.frac (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-107343516022796877403718461787261784183792903502082191938074140227057754441883157331408791859672586808389785341737833201514944488873403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanH0) - (((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) / (13 : Rat))) = N3.frac (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-107343516022796877403718461787261784183792903502082191938074140227057754441883157331408791859672586808389785341737833201514944488873403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (106706313554456400589159616658182350341521851513693507845147437450910322846279420590387660864634724008627258264133313320076961907071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1687014525146285326538088507154674619687828343540802710886993361312527552911919220448057964537821570284437951638325730620434575679802216920212768039166213079049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanH0) + (((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) / (13 : Rat))) = N3.frac (-1687014525146285326538088507154674619687828343540802710886993361312527552911919220448057964537821570284437951638325730620434575679802216920212768039166213079049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5998760895 : Int) * 1099511627776 - (-11997521791 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G038082F00AtanUp - q11EdgeS005G038082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1687014525146285326538088507154674619687828343540802710886993361312527552911919220448057964537821570284437951638325730620434575679802216920212768039166213079049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanH0) + (((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F00AtanUp - q11EdgeS005G038082F00AtanDown)) = N3.frac (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G038082F00AtanSeries.lo = N3.frac (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e49c92feafafa9
  have hBridge53 : q11EdgeS005G038082F00AtanSeries.hi = N3.frac (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a55a65d41e31aa3
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanH0) - (((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) / (13 : Rat))) = q11EdgeS005G038082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G038082F00AtanDown * q11EdgeS005G038082F00AtanH0) + (((-q11EdgeS005G038082F00AtanDown) * q11EdgeS005G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F00AtanUp - q11EdgeS005G038082F00AtanDown)) = q11EdgeS005G038082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7007d8931312446d : q11EdgeS005G038082F00AtanShifted.lo = N3.frac (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b977a15d9cec7a88 : q11EdgeS005G038082F00AtanShifted.hi = N3.frac (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanShifted_exact : atanS q11EdgeS005G038082F00AtanReduced = q11EdgeS005G038082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082F00AtanReduced q11EdgeS005G038082F00AtanRatio q11EdgeS005G038082F00AtanIndex q11EdgeS005G038082F00AtanSeries q11EdgeS005G038082F00AtanShifted
    q11EdgeS005G038082F00AtanIndex_exact q11EdgeS005G038082F00AtanRatio_exact q11EdgeS005G038082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082F00AtanSeries.lo = N3.frac (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e49c92feafafa9
  have hBridge9 : q11EdgeS005G038082F00AtanSeries.hi = N3.frac (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a55a65d41e31aa3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1687014525146285326538089246629427552070684426416946152090681228058958542807928587319799499346358895000822643024815522539071955466701987364074076172512229081079 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G038082F00AtanSeries.lo) = N3.frac (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1687014525005666163089104637092090572471795167298357107550649735822076827665594350472921622179502381871942955797431326508070814351476762855739227227544372101129 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G038082F00AtanSeries.hi) = N3.frac (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G038082F00AtanShifted.lo = N3.frac (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7007d8931312446d
  have hBridge21 : q11EdgeS005G038082F00AtanShifted.hi = N3.frac (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b977a15d9cec7a88
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G038082F00AtanSeries.lo) = q11EdgeS005G038082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G038082F00AtanSeries.hi) = q11EdgeS005G038082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G038082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c4b835dcacb53657 : q11EdgeS005G038082F00AtanPositive.lo = N3.frac (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7290b67352dd2e5e : q11EdgeS005G038082F00AtanPositive.hi = N3.frac (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F00AtanPositive_exact : atanP q11EdgeS005G038082F00AtanMagnitude = q11EdgeS005G038082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082F00AtanMagnitude q11EdgeS005G038082F00AtanReduced q11EdgeS005G038082F00AtanShifted q11EdgeS005G038082F00AtanPositive
    q11EdgeS005G038082F00AtanReduced_exact q11EdgeS005G038082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F00AtanMagnitude = N3.frac (325943865205107279834861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (325943865205107279834861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082F00AtanShifted.lo = N3.frac (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7007d8931312446d
  have hBridge24 : q11EdgeS005G038082F00AtanShifted.hi = N3.frac (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b977a15d9cec7a88
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3451321204022280652708025506439590802156224108356643038259939893715998164384118133980210566501288369433750716417736311994566433704155582879512236196270070226582349663592691783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F00AtanShifted.hi) = N3.frac (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3451321204008870164220952617098434768238773300726751604352246678791010666357412597770542343133310852306070854753824548187274119798262783525090905849741531217441629572309534649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F00AtanShifted.lo) = N3.frac (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082F00AtanPositive.lo = N3.frac (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4b835dcacb53657
  have hBridge46 : q11EdgeS005G038082F00AtanPositive.hi = N3.frac (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7290b67352dd2e5e
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F00AtanShifted.hi) = q11EdgeS005G038082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F00AtanShifted.lo) = q11EdgeS005G038082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082F00AtanValue_exact : atanI q11EdgeS005G038082F00AtanArgument = q11EdgeS005G038082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082F00AtanArgument q11EdgeS005G038082F00AtanMagnitude q11EdgeS005G038082F00AtanPositive q11EdgeS005G038082F00AtanValue
    q11EdgeS005G038082F00AtanMagnitude_exact q11EdgeS005G038082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F00AtanArgument = N3.frac (325943865205107279834861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 77717363531425000000000 ≤ (325943865205107279834861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G038082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F00AtanPositive.lo = N3.frac (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4b835dcacb53657
  have hBridge10 : q11EdgeS005G038082F00AtanPositive.hi = N3.frac (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7290b67352dd2e5e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1469748983176 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13577228028261339613714709217143156793955658335889637096184072013014898121316828566565889948609775954111683912875164026836984095181864332321475017989715984072957197164899991552 rfl
  have hInt13 : (19710051774438216277264943121425807654773208705575283519627842432956618989800583518628395381198598982052926109580116782415662781755576512527591535782344873916902570068553320377 : Int) * 1099511627776 < ((1469748983176 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1167759965006831439759703772216763587204205760511348248043413954574136564588027965905800182272259321774485155777430313024035036929076420687243334536628207927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G038082F00AtanPositive.lo) = N3.frac (1469748983176) 1099511627776 := root129_rdn_cert (1469748983176 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1469748983178 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13577228141747417403373599695444122753829586422609341700924141632427869379255279066859989155162420484747543567741059896492496748138048988947673034039354509213317128443444330495 rfl
  have hInt17 : (19710051774451626765825740950733304543958031578151974555441334968363611414548426484676008777996100781842964421898438722602385941004732283581317961789428116691086881922468198471 : Int) * 1099511627776 ≤ (1469748983178 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1167759851520753650100813293915797627330277673791643643303344335161165306649577465611700975719614791138625500911534443368522383972891764061045318486989682786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G038082F00AtanPositive.hi) = N3.frac (1469748983178) 1099511627776 := root129_rup_cert (1469748983178 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G038082F00AtanValue.lo = N3.frac (183718622897) (137438953472) := by simp only [q11EdgeS005G038082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G038082F00AtanValue.hi = N3.frac (734874491589) (549755813888) := by simp only [q11EdgeS005G038082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1469748983176 : Int) * 137438953472 = (183718622897 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G038082F00AtanPositive.lo) = q11EdgeS005G038082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1469748983178 : Int) * 549755813888 = (734874491589 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G038082F00AtanPositive.hi) = q11EdgeS005G038082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G038082F00 : EV := ⟨⟨((-658043744987 : Rat) / 1099511627776), ((-329021872493 : Rat) / 549755813888)⟩, ⟨((-556843870145 : Rat) / 549755813888), ((-1113687740289 : Rat) / 1099511627776)⟩, ⟨((183718622897 : Rat) / 137438953472), ((734874491589 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G038082F00AtU_exact : edge q11EdgeS005G038082F00U q11EdgeS005G038082Y = q11EdgeS005G038082F00 := by
  refine q11Edge082_exact q11EdgeS005G038082F00U q11EdgeS005G038082Y q11EdgeS005G038082F00LogArgument q11EdgeS005G038082F00AtanArgument q11EdgeS005G038082F00LogValue q11EdgeS005G038082F00AtanValue q11EdgeS005G038082F00
    q11EdgeS005G038082F00LogArgument_exact q11EdgeS005G038082F00AtanArgument_exact q11EdgeS005G038082F00LogValue_exact q11EdgeS005G038082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F00U = N3.frac (325943865205107279834861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 922664708991158604445000 ≤ (325943865205107279834861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G038082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082F00LogValue.lo = N3.frac (-556843870145) (274877906944) := by simp only [q11EdgeS005G038082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082F00LogValue.hi = N3.frac (-1113687740289) (549755813888) := by simp only [q11EdgeS005G038082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-556843870145 : Int) * (549755813888 : Int) = (-556843870145 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) = N3.frac (-556843870145) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1113687740289 : Int) * (1099511627776 : Int) = (-1113687740289 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) = N3.frac (-1113687740289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082F00AtanValue.lo = N3.frac (183718622897) (137438953472) := by simp only [q11EdgeS005G038082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082F00AtanValue.hi = N3.frac (734874491589) (549755813888) := by simp only [q11EdgeS005G038082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-556843870145 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1106599684033 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1106599684033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (325943865205107279834861 : Int) * (-1106599684033 : Int) * (507240288037169069982755229532160000 : Int) = (-360689378248466458603125295018474413 : Int) * 922664708991158604445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) - (1 : Rat))) = N3.frac (-360689378248466458603125295018474413) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (396281475029038335924027523072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (183718622897 : Int) * (396281475029038335924027523072 : Int) = (44619146884934155575119453125 : Int) * 184532941798231720889 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.lo) = N3.frac (44619146884934155575119453125) (396281475029038335924027523072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (396281475029038335924027523072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-360689378248466458603125295018474413 : Int) * 396281475029038335924027523072 + (44619146884934155575119453125 : Int) * 507240288037169069982755229532160000) * (507240288037169069982755229532160000 : Int) = (-303576870235750739466972395018474413 : Int) * 507240288037169069982755229532160000 * 396281475029038335924027523072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.lo)) = N3.frac (-303576870235750739466972395018474413) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1113687740289 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2213199368065 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) - (1 : Rat)) = N3.frac (-2213199368065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (202896115214867627993102091812864000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (325943865205107279834861 : Int) * (-2213199368065 : Int) * (202896115214867627993102091812864000 : Int) = (-144275751299321394668209096551422793 : Int) * 922664708991158604445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) - (1 : Rat))) = N3.frac (-144275751299321394668209096551422793) (202896115214867627993102091812864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (734874491589 : Int) * (1585125900116153343696110092288 : Int) = (178476587539979489061513515625 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.hi) = N3.frac (178476587539979489061513515625) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (202896115214867627993102091812864000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (202896115214867627993102091812864000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-144275751299321394668209096551422793 : Int) * 1585125900116153343696110092288 + (178476587539979489061513515625 : Int) * 202896115214867627993102091812864000) * (202896115214867627993102091812864000 : Int) = (-121430748094204020068335366551422793 : Int) * 202896115214867627993102091812864000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.hi)) = N3.frac (-121430748094204020068335366551422793) (202896115214867627993102091812864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (507240288037169069982755229532160000 : Nat) := by decide +kernel
  have hInt79 : (-658043744987 : Int) * 507240288037169069982755229532160000 ≤ (-303576870235750739466972395018474413 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-303576870235750739466972395018474413 : Int) * 1099511627776 < ((-658043744987 : Int)+1) * 507240288037169069982755229532160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.lo))) = N3.frac (-658043744987) 1099511627776 := root129_rdn_cert (-658043744987 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (202896115214867627993102091812864000 : Nat) := by decide +kernel
  have hInt83 : ((-658043744986 : Int)-1) * 202896115214867627993102091812864000 < (-121430748094204020068335366551422793 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-121430748094204020068335366551422793 : Int) * 1099511627776 ≤ (-658043744986 : Int) * 202896115214867627993102091812864000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.hi))) = N3.frac (-658043744986) 1099511627776 := root129_rup_cert (-658043744986 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082F00.g.lo = N3.frac (-658043744987) (1099511627776) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-658043744987 : Int) * 1099511627776 = (-658043744987 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.lo))) = q11EdgeS005G038082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082F00.g.hi = N3.frac (-329021872493) (549755813888) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-658043744986 : Int) * 549755813888 = (-329021872493 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F00AtanValue.hi))) = q11EdgeS005G038082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082F00.l.lo = N3.frac (-556843870145) (549755813888) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-556843870145 : Int) * 549755813888 = (-556843870145 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.lo) = q11EdgeS005G038082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082F00.l.hi = N3.frac (-1113687740289) (1099511627776) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1113687740289 : Int) * 1099511627776 = (-1113687740289 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F00LogValue.hi) = q11EdgeS005G038082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082F00.a.lo = N3.frac (183718622897) (137438953472) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (183718622897 : Int) * 137438953472 = (183718622897 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082F00AtanValue.lo = q11EdgeS005G038082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082F00.a.hi = N3.frac (734874491589) (549755813888) := by simp only [q11EdgeS005G038082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (734874491589 : Int) * 549755813888 = (734874491589 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082F00AtanValue.hi = q11EdgeS005G038082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082F00_exact : edge (q11EdgeS005G038082X + frequencyEdge 0) q11EdgeS005G038082Y = q11EdgeS005G038082F00 := by
  rw [q11EdgeS005G038082F00U_exact]
  exact q11EdgeS005G038082F00AtU_exact

end Li2Lean.P0.Q11Data
end
