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

def q11EdgeS005G038082P00U : Rat := ((-366054666538261673498889 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082P00LogArgument : Rat := ((140036007488713619063161888314972584811484234321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082P00AtanArgument : Rat := ((-366054666538261673498889 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082P00U_exact : q11EdgeS005G038082X - pinnedEdge 0 = q11EdgeS005G038082P00U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (8 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (-366054666538261673498889 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 0) = N3.frac (-366054666538261673498889) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P00U = N3.frac (-366054666538261673498889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-366054666538261673498889 : Int) * 922664708991158604445000 = (-366054666538261673498889 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 0) = q11EdgeS005G038082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P00LogArgument_exact : q11EdgeS005G038082P00U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P00LogArgument := by
  have hBridge1 : q11EdgeS005G038082P00U = N3.frac (-366054666538261673498889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-366054666538261673498889 : Int) * (-366054666538261673498889 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (133996018894437950516199357689972584811484234321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00U * q11EdgeS005G038082P00U) = N3.frac (133996018894437950516199357689972584811484234321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00U ^ 2) = (q11EdgeS005G038082P00U * q11EdgeS005G038082P00U) := pow_two q11EdgeS005G038082P00U
  have hBridge8 : (q11EdgeS005G038082P00U ^ 2) = N3.frac (133996018894437950516199357689972584811484234321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((133996018894437950516199357689972584811484234321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (140036007488713619063161888314972584811484234321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P00U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (140036007488713619063161888314972584811484234321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P00LogArgument = N3.frac (140036007488713619063161888314972584811484234321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (140036007488713619063161888314972584811484234321 : Int) * 851310165217739393686262233285359973758025000000 = (140036007488713619063161888314972584811484234321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P00U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P00AtanArgument_exact : q11EdgeS005G038082P00U / q11EdgeS005G038082Y = q11EdgeS005G038082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P00U = N3.frac (-366054666538261673498889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-366054666538261673498889 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-366054666538261673498889 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00U / q11EdgeS005G038082Y) = N3.frac (-366054666538261673498889) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P00AtanArgument = N3.frac (-366054666538261673498889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-366054666538261673498889 : Int) * 77717363531425000000000 = (-366054666538261673498889 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P00U / q11EdgeS005G038082Y) = q11EdgeS005G038082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P00LogK : Int := -3
def q11EdgeS005G038082P00LogDown : Rat := ((723455327245 : Rat) / 549755813888)
def q11EdgeS005G038082P00LogUp : Rat := ((1446910654491 : Rat) / 1099511627776)
def q11EdgeS005G038082P00LogY : Rat := ((173699513357 : Rat) / 1273211141133)
theorem q11EdgeS005G038082P00LogK_exact : logRed q11EdgeS005G038082P00LogArgument = q11EdgeS005G038082P00LogK := by
  have hBridge1 : q11EdgeS005G038082P00LogArgument = N3.frac (140036007488713619063161888314972584811484234321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (173233436742555418015347656057966642590288620081 : Int) * 140036007488713619063161888314972584811484234321 + (-28495981648206197281473149285131208974284801038 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P00LogArgument.num = (140036007488713619063161888314972584811484234321 : Int) ∧ q11EdgeS005G038082P00LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (173233436742555418015347656057966642590288620081) (-28495981648206197281473149285131208974284801038) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 156 ≤ 140036007488713619063161888314972584811484234321 := by decide +kernel
  have hInt6 : (140036007488713619063161888314972584811484234321 : Nat) < 2 ^ (156 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 140036007488713619063161888314972584811484234321 = 156 := N3.log2 hInt5 hInt6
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
  have hInt22 : (140036007488713619063161888314972584811484234321 : Int) * 8 * (106413770652217424210782779160669996719753125000 : Int) = (140036007488713619063161888314972584811484234321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P00LogArgument / pow2z (-3 : Int)) = N3.frac (140036007488713619063161888314972584811484234321) (106413770652217424210782779160669996719753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (140036007488713619063161888314972584811484234321 : Int) * 3 ≤ (4 : Int) * 106413770652217424210782779160669996719753125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P00LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (106413770652217424210782779160669996719753125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 106413770652217424210782779160669996719753125000 ≤ (140036007488713619063161888314972584811484234321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082P00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (156 : Int) - 159 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 140036007488713619063161888314972584811484234321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G038082P00LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS005G038082P00LogDown_exact : rdn (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK) = q11EdgeS005G038082P00LogDown := by
  have hInt1 : (-3 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G038082P00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G038082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G038082P00LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082P00LogArgument = N3.frac (140036007488713619063161888314972584811484234321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (106413770652217424210782779160669996719753125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (140036007488713619063161888314972584811484234321 : Int) * 8 * (106413770652217424210782779160669996719753125000 : Int) = (140036007488713619063161888314972584811484234321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK) = N3.frac (140036007488713619063161888314972584811484234321) (106413770652217424210782779160669996719753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (106413770652217424210782779160669996719753125000 : Nat) := by decide +kernel
  have hInt18 : (1446910654490 : Int) * 106413770652217424210782779160669996719753125000 ≤ (140036007488713619063161888314972584811484234321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (140036007488713619063161888314972584811484234321 : Int) * 1099511627776 < ((1446910654490 : Int)+1) * 106413770652217424210782779160669996719753125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK)) = N3.frac (1446910654490) 1099511627776 := root129_rdn_cert (1446910654490 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P00LogDown = N3.frac (723455327245) (549755813888) := by simp only [q11EdgeS005G038082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1446910654490 : Int) * 549755813888 = (723455327245 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK)) = q11EdgeS005G038082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G038082P00LogUp_exact : rup (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK) = q11EdgeS005G038082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G038082P00LogK = pow2z (-3 : Int) := by simp only [q11EdgeS005G038082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G038082P00LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G038082P00LogArgument = N3.frac (140036007488713619063161888314972584811484234321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106413770652217424210782779160669996719753125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (140036007488713619063161888314972584811484234321 : Int) * 8 * (106413770652217424210782779160669996719753125000 : Int) = (140036007488713619063161888314972584811484234321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK) = N3.frac (140036007488713619063161888314972584811484234321) (106413770652217424210782779160669996719753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (106413770652217424210782779160669996719753125000 : Nat) := by decide +kernel
  have hInt25 : ((1446910654491 : Int)-1) * 106413770652217424210782779160669996719753125000 < (140036007488713619063161888314972584811484234321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (140036007488713619063161888314972584811484234321 : Int) * 1099511627776 ≤ (1446910654491 : Int) * 106413770652217424210782779160669996719753125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK)) = N3.frac (1446910654491) 1099511627776 := root129_rup_cert (1446910654491 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G038082P00LogUp = N3.frac (1446910654491) (1099511627776) := by simp only [q11EdgeS005G038082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1446910654491 : Int) * 1099511627776 = (1446910654491 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G038082P00LogArgument / pow2z q11EdgeS005G038082P00LogK)) = q11EdgeS005G038082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G038082P00LogY_exact : logCoordinate q11EdgeS005G038082P00LogDown = q11EdgeS005G038082P00LogY := by
  have hBridge1 : q11EdgeS005G038082P00LogDown = N3.frac (723455327245) (549755813888) := by simp only [q11EdgeS005G038082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((723455327245 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (173699513357 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P00LogDown - (1 : Rat)) = N3.frac (173699513357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((723455327245 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1273211141133 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P00LogDown + (1 : Rat)) = N3.frac (1273211141133) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173699513357 : Int) * 549755813888 * (1273211141133 : Int) = (173699513357 : Int) * 549755813888 * (1273211141133 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P00LogDown - (1 : Rat)) / (q11EdgeS005G038082P00LogDown + (1 : Rat))) = N3.frac (173699513357) (1273211141133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P00LogDown = ((q11EdgeS005G038082P00LogDown - (1 : Rat)) / (q11EdgeS005G038082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P00LogDown = N3.frac (173699513357) (1273211141133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173699513357 : Int) * 1273211141133 = (173699513357 : Int) * 1273211141133 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P00LogDown = q11EdgeS005G038082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P00LogH0 : Rat := ((160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164 : Rat) / 159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995)
def q11EdgeS005G038082P00LogH1 : Rat := ((33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281 : Rat) / 98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955)
def q11EdgeS005G038082P00LogH2 : Rat := ((12312575625823047202931008884331287876889523147134161513447008440367657504 : Rat) / 60743462884528043601675695418459991142736068928447517353932608187964545595)
def q11EdgeS005G038082P00LogH3 : Rat := ((1086342642393468830059414183254091932341499635173 : Rat) / 7494258719952349206890059295716116503718886184871)
def q11EdgeS005G038082P00LogH4 : Rat := ((223497239474336840524020 : Rat) / 1981303634328572943306731)
def q11EdgeS005G038082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P00LogP1 : Rat := ((30171520940458621409449 : Rat) / 1621066609905196044523689)
def q11EdgeS005G038082P00LogP2 : Rat := ((910320675860533094517655968321324987306483601 : Rat) / 2627856953749525046571838973822534358446882168721)
def q11EdgeS005G038082P00LogP3 : Rat := ((27465759334258519332216180206683030418070017125539786483226624945849 : Rat) / 4259931163330538122714918899476414963256815223553462255990079015779331769)
def q11EdgeS005G038082P00LogP4 : Rat := ((828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201 : Rat) / 6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841)
def q11EdgeS005G038082P00LogP5 : Rat := ((25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249 : Rat) / 11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449)
def q11EdgeS005G038082P00LogP6 : Rat := ((754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801 : Rat) / 18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361)
theorem q11EdgeS005G038082P00LogH6_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 6 0 = q11EdgeS005G038082P00LogH6 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P00LogH5_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 5 1 = q11EdgeS005G038082P00LogH5 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30171520940458621409449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1621066609905196044523689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH6)) = q11EdgeS005G038082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 5 0 q11EdgeS005G038082P00LogH6 q11EdgeS005G038082P00LogH5 q11EdgeS005G038082P00LogH6_exact hBridge32
theorem q11EdgeS005G038082P00LogH4_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 4 2 = q11EdgeS005G038082P00LogH4 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH4 = N3.frac (223497239474336840524020) (1981303634328572943306731) := by simp only [q11EdgeS005G038082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17831732708957156489760579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30171520940458621409449 : Int) * (1 : Int) * (17831732708957156489760579 : Int) = (30171520940458621409449 : Int) * 1621066609905196044523689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH5) = N3.frac (30171520940458621409449) (17831732708957156489760579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17831732708957156489760579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1981303634328572943306731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17831732708957156489760579 + (30171520940458621409449 : Int) * 9) * (1981303634328572943306731 : Int) = (223497239474336840524020 : Int) * 9 * 17831732708957156489760579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH5)) = N3.frac (223497239474336840524020) (1981303634328572943306731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1981303634328572943306731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1981303634328572943306731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (223497239474336840524020 : Int) * 1981303634328572943306731 = (223497239474336840524020 : Int) * 1981303634328572943306731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH5)) = q11EdgeS005G038082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 4 1 q11EdgeS005G038082P00LogH5 q11EdgeS005G038082P00LogH4 q11EdgeS005G038082P00LogH5_exact hBridge32
theorem q11EdgeS005G038082P00LogH3_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 3 3 = q11EdgeS005G038082P00LogH3 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH3 = N3.frac (1086342642393468830059414183254091932341499635173) (7494258719952349206890059295716116503718886184871) := by simp only [q11EdgeS005G038082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P00LogH4 = N3.frac (223497239474336840524020) (1981303634328572943306731) := by simp only [q11EdgeS005G038082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1981303634328572943306731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1070608388564621315270008470816588071959840883553 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30171520940458621409449 : Int) * (223497239474336840524020 : Int) * (1070608388564621315270008470816588071959840883553 : Int) = (2247750546978216398486530348214837197379821660 : Int) * 1621066609905196044523689 * 1981303634328572943306731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH4) = N3.frac (2247750546978216398486530348214837197379821660) (1070608388564621315270008470816588071959840883553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1070608388564621315270008470816588071959840883553 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7494258719952349206890059295716116503718886184871 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1070608388564621315270008470816588071959840883553 + (2247750546978216398486530348214837197379821660 : Int) * 7) * (7494258719952349206890059295716116503718886184871 : Int) = (1086342642393468830059414183254091932341499635173 : Int) * 7 * 1070608388564621315270008470816588071959840883553 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH4)) = N3.frac (1086342642393468830059414183254091932341499635173) (7494258719952349206890059295716116503718886184871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7494258719952349206890059295716116503718886184871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7494258719952349206890059295716116503718886184871 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1086342642393468830059414183254091932341499635173 : Int) * 7494258719952349206890059295716116503718886184871 = (1086342642393468830059414183254091932341499635173 : Int) * 7494258719952349206890059295716116503718886184871 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH4)) = q11EdgeS005G038082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 3 2 q11EdgeS005G038082P00LogH4 q11EdgeS005G038082P00LogH3 q11EdgeS005G038082P00LogH4_exact hBridge32
theorem q11EdgeS005G038082P00LogH2_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 2 4 = q11EdgeS005G038082P00LogH2 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH2 = N3.frac (12312575625823047202931008884331287876889523147134161513447008440367657504) (60743462884528043601675695418459991142736068928447517353932608187964545595) := by simp only [q11EdgeS005G038082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P00LogH3 = N3.frac (1086342642393468830059414183254091932341499635173) (7494258719952349206890059295716116503718886184871) := by simp only [q11EdgeS005G038082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7494258719952349206890059295716116503718886184871 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12148692576905608720335139083691998228547213785689503470786521637592909119 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30171520940458621409449 : Int) * (1086342642393468830059414183254091932341499635173 : Int) * (12148692576905608720335139083691998228547213785689503470786521637592909119 : Int) = (32776609783487696519173960127857929668461872288931608532097360554949677 : Int) * 1621066609905196044523689 * 7494258719952349206890059295716116503718886184871 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH3) = N3.frac (32776609783487696519173960127857929668461872288931608532097360554949677) (12148692576905608720335139083691998228547213785689503470786521637592909119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12148692576905608720335139083691998228547213785689503470786521637592909119 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (60743462884528043601675695418459991142736068928447517353932608187964545595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12148692576905608720335139083691998228547213785689503470786521637592909119 + (32776609783487696519173960127857929668461872288931608532097360554949677 : Int) * 5) * (60743462884528043601675695418459991142736068928447517353932608187964545595 : Int) = (12312575625823047202931008884331287876889523147134161513447008440367657504 : Int) * 5 * 12148692576905608720335139083691998228547213785689503470786521637592909119 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH3)) = N3.frac (12312575625823047202931008884331287876889523147134161513447008440367657504) (60743462884528043601675695418459991142736068928447517353932608187964545595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60743462884528043601675695418459991142736068928447517353932608187964545595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60743462884528043601675695418459991142736068928447517353932608187964545595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12312575625823047202931008884331287876889523147134161513447008440367657504 : Int) * 60743462884528043601675695418459991142736068928447517353932608187964545595 = (12312575625823047202931008884331287876889523147134161513447008440367657504 : Int) * 60743462884528043601675695418459991142736068928447517353932608187964545595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH3)) = q11EdgeS005G038082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 2 3 q11EdgeS005G038082P00LogH3 q11EdgeS005G038082P00LogH2 q11EdgeS005G038082P00LogH3_exact hBridge32
theorem q11EdgeS005G038082P00LogH1_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 1 5 = q11EdgeS005G038082P00LogH1 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH1 = N3.frac (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281) (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955) := by simp only [q11EdgeS005G038082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P00LogH2 = N3.frac (12312575625823047202931008884331287876889523147134161513447008440367657504) (60743462884528043601675695418459991142736068928447517353932608187964545595) := by simp only [q11EdgeS005G038082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60743462884528043601675695418459991142736068928447517353932608187964545595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30171520940458621409449 : Int) * (12312575625823047202931008884331287876889523147134161513447008440367657504 : Int) * (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) = (371489133325500484205303733077803766493179945958321494992108686097303397657978148112238981355296 : Int) * 1621066609905196044523689 * 60743462884528043601675695418459991142736068928447517353932608187964545595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH2) = N3.frac (371489133325500484205303733077803766493179945958321494992108686097303397657978148112238981355296) (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 + (371489133325500484205303733077803766493179945958321494992108686097303397657978148112238981355296 : Int) * 3) * (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) = (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281 : Int) * 3 * 98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH2)) = N3.frac (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281) (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281 : Int) * 98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 = (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281 : Int) * 98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH2)) = q11EdgeS005G038082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 1 4 q11EdgeS005G038082P00LogH2 q11EdgeS005G038082P00LogH1 q11EdgeS005G038082P00LogH2_exact hBridge32
theorem q11EdgeS005G038082P00LogH0_exact : hsum (q11EdgeS005G038082P00LogY ^ 2) 0 6 = q11EdgeS005G038082P00LogH0 := by
  have hBridge1 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge8 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P00LogH0 = N3.frac (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164) (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995) := by simp only [q11EdgeS005G038082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P00LogH1 = N3.frac (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281) (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955) := by simp only [q11EdgeS005G038082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30171520940458621409449 : Int) * (33194555617366825997711591566261714344287195296793756102691610999850709140932533511178436014055281 : Int) * (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) = (1001530229918601552134561671103318737631683451179666341461871407938809179538835310314568532771634124130785634546421750169 : Int) * 1621066609905196044523689 * 98469199452123976540518863499551731733382046052506303823098506941260217229823666089198591098099955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH1) = N3.frac (1001530229918601552134561671103318737631683451179666341461871407938809179538835310314568532771634124130785634546421750169) (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 + (1001530229918601552134561671103318737631683451179666341461871407938809179538835310314568532771634124130785634546421750169 : Int) * 1) * (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) = (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164 : Int) * 1 * 159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH1)) = N3.frac (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164) (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164 : Int) * 159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 = (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164 : Int) * 159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P00LogY ^ 2) * q11EdgeS005G038082P00LogH1)) = q11EdgeS005G038082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 0 5 q11EdgeS005G038082P00LogH1 q11EdgeS005G038082P00LogH0 q11EdgeS005G038082P00LogH1_exact hBridge32
theorem q11EdgeS005G038082P00LogP0_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P00LogP0 := by
  have hBridge1 : q11EdgeS005G038082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P00LogP1_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P00LogP1 := by
  have hBridge1 : q11EdgeS005G038082P00LogP1 = N3.frac (30171520940458621409449) (1621066609905196044523689) := by simp only [q11EdgeS005G038082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge10 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30171520940458621409449 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1 * 1621066609905196044523689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P00LogP0 * (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30171520940458621409449 : Int) * 1621066609905196044523689 = (30171520940458621409449 : Int) * 1621066609905196044523689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P00LogP0 * (q11EdgeS005G038082P00LogY ^ 2)) = q11EdgeS005G038082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 0 q11EdgeS005G038082P00LogP0 q11EdgeS005G038082P00LogP1 q11EdgeS005G038082P00LogP0_exact hBridge19
theorem q11EdgeS005G038082P00LogP2_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P00LogP2 := by
  have hBridge1 : q11EdgeS005G038082P00LogP2 = N3.frac (910320675860533094517655968321324987306483601) (2627856953749525046571838973822534358446882168721) := by simp only [q11EdgeS005G038082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P00LogP1 = N3.frac (30171520940458621409449) (1621066609905196044523689) := by simp only [q11EdgeS005G038082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge10 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge9.trans hBridge8
  have hInt11 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2627856953749525046571838973822534358446882168721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30171520940458621409449 : Int) * (30171520940458621409449 : Int) * (2627856953749525046571838973822534358446882168721 : Int) = (910320675860533094517655968321324987306483601 : Int) * 1621066609905196044523689 * 1621066609905196044523689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P00LogP1 * (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (910320675860533094517655968321324987306483601) (2627856953749525046571838973822534358446882168721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2627856953749525046571838973822534358446882168721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2627856953749525046571838973822534358446882168721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (910320675860533094517655968321324987306483601 : Int) * 2627856953749525046571838973822534358446882168721 = (910320675860533094517655968321324987306483601 : Int) * 2627856953749525046571838973822534358446882168721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P00LogP1 * (q11EdgeS005G038082P00LogY ^ 2)) = q11EdgeS005G038082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 1 q11EdgeS005G038082P00LogP1 q11EdgeS005G038082P00LogP2 q11EdgeS005G038082P00LogP1_exact hBridge19
theorem q11EdgeS005G038082P00LogP3_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P00LogP3 := by
  have hBridge1 : q11EdgeS005G038082P00LogP3 = N3.frac (27465759334258519332216180206683030418070017125539786483226624945849) (4259931163330538122714918899476414963256815223553462255990079015779331769) := by simp only [q11EdgeS005G038082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P00LogP2 = N3.frac (910320675860533094517655968321324987306483601) (2627856953749525046571838973822534358446882168721) := by simp only [q11EdgeS005G038082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge10 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge9.trans hBridge8
  have hInt11 : (2627856953749525046571838973822534358446882168721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4259931163330538122714918899476414963256815223553462255990079015779331769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (910320675860533094517655968321324987306483601 : Int) * (30171520940458621409449 : Int) * (4259931163330538122714918899476414963256815223553462255990079015779331769 : Int) = (27465759334258519332216180206683030418070017125539786483226624945849 : Int) * 2627856953749525046571838973822534358446882168721 * 1621066609905196044523689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P00LogP2 * (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (27465759334258519332216180206683030418070017125539786483226624945849) (4259931163330538122714918899476414963256815223553462255990079015779331769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4259931163330538122714918899476414963256815223553462255990079015779331769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4259931163330538122714918899476414963256815223553462255990079015779331769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27465759334258519332216180206683030418070017125539786483226624945849 : Int) * 4259931163330538122714918899476414963256815223553462255990079015779331769 = (27465759334258519332216180206683030418070017125539786483226624945849 : Int) * 4259931163330538122714918899476414963256815223553462255990079015779331769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P00LogP2 * (q11EdgeS005G038082P00LogY ^ 2)) = q11EdgeS005G038082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 2 q11EdgeS005G038082P00LogP2 q11EdgeS005G038082P00LogP3 q11EdgeS005G038082P00LogP2_exact hBridge19
theorem q11EdgeS005G038082P00LogP4_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P00LogP4 := by
  have hBridge1 : q11EdgeS005G038082P00LogP4 = N3.frac (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201) (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841) := by simp only [q11EdgeS005G038082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P00LogP3 = N3.frac (27465759334258519332216180206683030418070017125539786483226624945849) (4259931163330538122714918899476414963256815223553462255990079015779331769) := by simp only [q11EdgeS005G038082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge10 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge9.trans hBridge8
  have hInt11 : (4259931163330538122714918899476414963256815223553462255990079015779331769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27465759334258519332216180206683030418070017125539786483226624945849 : Int) * (30171520940458621409449 : Int) * (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 : Int) = (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201 : Int) * 4259931163330538122714918899476414963256815223553462255990079015779331769 * 1621066609905196044523689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P00LogP3 * (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201) (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201 : Int) * 6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 = (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201 : Int) * 6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P00LogP3 * (q11EdgeS005G038082P00LogY ^ 2)) = q11EdgeS005G038082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 3 q11EdgeS005G038082P00LogP3 q11EdgeS005G038082P00LogP4 q11EdgeS005G038082P00LogP3_exact hBridge19
theorem q11EdgeS005G038082P00LogP5_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P00LogP5 := by
  have hBridge1 : q11EdgeS005G038082P00LogP5 = N3.frac (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249) (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449) := by simp only [q11EdgeS005G038082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P00LogP4 = N3.frac (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201) (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841) := by simp only [q11EdgeS005G038082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge10 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge9.trans hBridge8
  have hInt11 : (6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (828683732899177760662819967760227379040608423628908087654283697771073383308008571681927201 : Int) * (30171520940458621409449 : Int) * (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 : Int) = (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249 : Int) * 6905632169369733419724699518150381186496922710175766761619895291984482766766854504956784310775841 * 1621066609905196044523689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P00LogP4 * (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249) (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249 : Int) * 11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 = (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249 : Int) * 11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P00LogP4 * (q11EdgeS005G038082P00LogY ^ 2)) = q11EdgeS005G038082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 4 q11EdgeS005G038082P00LogP4 q11EdgeS005G038082P00LogP5 q11EdgeS005G038082P00LogP4_exact hBridge19
theorem q11EdgeS005G038082P00LogP6_exact : (q11EdgeS005G038082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P00LogP6 := by
  have hBridge1 : q11EdgeS005G038082P00LogP6 = N3.frac (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801) (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361) := by simp only [q11EdgeS005G038082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P00LogP5 = N3.frac (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249) (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449) := by simp only [q11EdgeS005G038082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge10 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge9.trans hBridge8
  have hInt11 : (11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25002648600184960816190260492336203347950170384120314152647767970501454736468500304995085485761227741443231522249 : Int) * (30171520940458621409449 : Int) * (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 : Int) = (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801 : Int) * 11194489730052458346596116631446428279812602499789415646834324582366607728966222781374261198069621546915040262898893397449 * 1621066609905196044523689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P00LogP5 * (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801) (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801 : Int) * 18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 = (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801 : Int) * 18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P00LogP5 * (q11EdgeS005G038082P00LogY ^ 2)) = q11EdgeS005G038082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00LogY ^ 2) 5 q11EdgeS005G038082P00LogP5 q11EdgeS005G038082P00LogP6 q11EdgeS005G038082P00LogP5_exact hBridge19
def q11EdgeS005G038082P00LogPositive : QI := ⟨((-124030199423 : Rat) / 68719476736), ((-1984483190741 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P00LogPositive_exact : logPos q11EdgeS005G038082P00LogArgument q11EdgeS005G038082P00LogK = q11EdgeS005G038082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P00LogArgument q11EdgeS005G038082P00LogK q11EdgeS005G038082P00LogDown q11EdgeS005G038082P00LogUp q11EdgeS005G038082P00LogY q11EdgeS005G038082P00LogH0 q11EdgeS005G038082P00LogP6 q11EdgeS005G038082P00LogPositive
    q11EdgeS005G038082P00LogDown_exact q11EdgeS005G038082P00LogUp_exact q11EdgeS005G038082P00LogY_exact q11EdgeS005G038082P00LogH0_exact q11EdgeS005G038082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P00LogDown = N3.frac (723455327245) (549755813888) := by simp only [q11EdgeS005G038082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P00LogUp = N3.frac (1446910654491) (1099511627776) := by simp only [q11EdgeS005G038082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P00LogY = N3.frac (173699513357) (1273211141133) := by simp only [q11EdgeS005G038082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P00LogH0 = N3.frac (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164) (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995) := by simp only [q11EdgeS005G038082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P00LogP6 = N3.frac (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801) (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361) := by simp only [q11EdgeS005G038082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (723455327245 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1273211141133 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1273211141133 ≤ (173699513357 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (173699513357 : Int) * (160626661565851803901745854378765351616441015392621333898173536749092289759242382378058663394134756181993396790697309084164 : Int) * (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) = (27900772946147993946913848748283729130268797693993271986688951124452886542661236512078102225959077036892100348731528172608702155178548 : Int) * 1273211141133 * 159625131335933202349611292707662032878809331941441667556711665341153480579703547067744094861363122057862611156150887333995 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0) = N3.frac (27900772946147993946913848748283729130268797693993271986688951124452886542661236512078102225959077036892100348731528172608702155178548) (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (27900772946147993946913848748283729130268797693993271986688951124452886542661236512078102225959077036892100348731528172608702155178548 : Int) * (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) = (55801545892295987893827697496567458260537595387986543973377902248905773085322473024156204451918154073784200697463056345217404310357096 : Int) * 1 * 203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) = N3.frac (55801545892295987893827697496567458260537595387986543973377902248905773085322473024156204451918154073784200697463056345217404310357096) (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23104979787262978281938435225798309931681757377262765200708762495148646554885365024044477855419816544467529304934467842626464644206795510619090409265515926013 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (173699513357 : Int) * (754367935807408983079738829080190483518318362063260281642575443970925925363696834029099668801403087121561422782261153184215062182330801 : Int) * (23104979787262978281938435225798309931681757377262765200708762495148646554885365024044477855419816544467529304934467842626464644206795510619090409265515926013 : Int) = (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * 1273211141133 * 18147013516314671868134857820362391756336005289220192660285932002640729012073691919915957466532249109041326063476514518014328476026813076172669361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) = N3.frac (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957) (23104979787262978281938435225798309931681757377262765200708762495148646554885365024044477855419816544467529304934467842626464644206795510619090409265515926013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1273211141133 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (173699513357 : Int) * (173699513357 : Int) * (1621066609905196044523689 : Int) = (30171520940458621409449 : Int) * 1273211141133 * 1273211141133 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) = N3.frac (30171520940458621409449) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082P00LogY ^ 2) = (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogY) := pow_two q11EdgeS005G038082P00LogY
  have hBridge38 : (q11EdgeS005G038082P00LogY ^ 2) = N3.frac (30171520940458621409449) (1621066609905196044523689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1621066609905196044523689 - (30171520940458621409449 : Int) * 1) * (1621066609905196044523689 : Int) = (1590895088964737423114240 : Int) * 1 * 1621066609905196044523689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2)) = N3.frac (1590895088964737423114240) (1621066609905196044523689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (23104979787262978281938435225798309931681757377262765200708762495148646554885365024044477855419816544467529304934467842626464644206795510619090409265515926013 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1621066609905196044523689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22674946636730658714532133706972446533408746860581627458666471908753724409229619517540047210241301972690842636799154528112429751754282577212801623296919470080 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1590895088964737423114240 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * 1621066609905196044523689 * (22674946636730658714532133706972446533408746860581627458666471908753724409229619517540047210241301972690842636799154528112429751754282577212801623296919470080 : Int) = (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * 23104979787262978281938435225798309931681757377262765200708762495148646554885365024044477855419816544467529304934467842626464644206795510619090409265515926013 * (1590895088964737423114240 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))) = N3.frac (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957) (22674946636730658714532133706972446533408746860581627458666471908753724409229619517540047210241301972690842636799154528112429751754282577212801623296919470080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (22674946636730658714532133706972446533408746860581627458666471908753724409229619517540047210241301972690842636799154528112429751754282577212801623296919470080 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * (11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 : Int) = (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * 1 * 22674946636730658714532133706972446533408746860581627458666471908753724409229619517540047210241301972690842636799154528112429751754282577212801623296919470080 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2)))) = N3.frac (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957) (11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS005G038082P00LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS005G038082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G038082P00LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G038082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1446910654491 : Int) * 549755813888 - (723455327245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082P00LogUp - q11EdgeS005G038082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1446910654490 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (723455327245 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1446910654490 : Int) = (1 : Int) * 1099511627776 * (723455327245 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082P00LogUp - q11EdgeS005G038082P00LogDown) / q11EdgeS005G038082P00LogDown) = N3.frac (1) (1446910654490) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((55801545892295987893827697496567458260537595387986543973377902248905773085322473024156204451918154073784200697463056345217404310357096 : Int) * 11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 - (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * 203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335) * (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) = (34241556334997787535420981385578745151398316646273944528642725666264538613542641843023768286415501383858062189865255418840911278485864042764141734041211779617 : Int) * 203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 * 11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) = N3.frac (34241556334997787535420981385578745151398316646273944528642725666264538613542641843023768286415501383858062189865255418840911278485864042764141734041211779617) (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082P00LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((34241556334997787535420981385578745151398316646273944528642725666264538613542641843023768286415501383858062189865255418840911278485864042764141734041211779617 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440) * (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 : Int) = (-21466272985444438554056946669753012928905024158478790110752854424041244269177096124297743624455164464728140043417778126706959715246719555550603267571641445859377699083602351 : Int) * 124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogK : Rat) * L2.hi)) = N3.frac (-21466272985444438554056946669753012928905024158478790110752854424041244269177096124297743624455164464728140043417778126706959715246719555550603267571641445859377699083602351) (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((55801545892295987893827697496567458260537595387986543973377902248905773085322473024156204451918154073784200697463056345217404310357096 : Int) * 11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 + (131033343341871555236020881737886086915994428685385641370142115229908052892369043305336210047653591711812693039263295280183787275100354537692008957 : Int) * 203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335) * (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) = (34241556337880521088942155600771204549631810558425821959721209776407665148600619006655887239132898004906441207525134665704703774649907362816349533870435976671 : Int) * 203236495621728509331011590807305658254127394615492331883035283422062828755379107520970235074458342067174818405057927714446290053716335 * 11337473318365329357266066853486223266704373430290813729333235954376862204614809758770023605120650986345421318399577264056214875877141288606400811648459735040 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) = N3.frac (34241556337880521088942155600771204549631810558425821959721209776407665148600619006655887239132898004906441207525134665704703774649907362816349533870435976671) (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1446910654490 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((34241556337880521088942155600771204549631810558425821959721209776407665148600619006655887239132898004906441207525134665704703774649907362816349533870435976671 : Int) * 1446910654490 + (1 : Int) * 124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440) * (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) = (34241556337966713146561619721944500793819555198726019261320526269683690548433560618496849962145924160549044102192136140500371861046305547952951232746125903327 : Int) * 124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 * 1446910654490 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogUp - q11EdgeS005G038082P00LogDown) / q11EdgeS005G038082P00LogDown)) = N3.frac (34241556337966713146561619721944500793819555198726019261320526269683690548433560618496849962145924160549044102192136140500371861046305547952951232746125903327) (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082P00LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((34241556337966713146561619721944500793819555198726019261320526269683690548433560618496849962145924160549044102192136140500371861046305547952951232746125903327 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440) * (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 : Int) = (-21466272985161299743754710593791727193659222351207107361912613475686642524719954671320799833210399040120825676953557869500151674049169015112650788246455690488855083003852369 : Int) * 124712206502018622929926735388348455933748107733198951022665595498145484250762907346470259656327160849799634502395349904618363634648554174670408928133057085440 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogUp - q11EdgeS005G038082P00LogDown) / q11EdgeS005G038082P00LogDown)) + ((q11EdgeS005G038082P00LogK : Rat) * L2.lo)) = N3.frac (-21466272985161299743754710593791727193659222351207107361912613475686642524719954671320799833210399040120825676953557869500151674049169015112650788246455690488855083003852369) (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1984483190768 : Int) * 11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 ≤ (-21466272985444438554056946669753012928905024158478790110752854424041244269177096124297743624455164464728140043417778126706959715246719555550603267571641445859377699083602351 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-21466272985444438554056946669753012928905024158478790110752854424041244269177096124297743624455164464728140043417778126706959715246719555550603267571641445859377699083602351 : Int) * 1099511627776 < ((-1984483190768 : Int)+1) * 11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogK : Rat) * L2.hi))) = N3.frac (-1984483190768) 1099511627776 := root129_rdn_cert (-1984483190768 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1984483190741 : Int)-1) * 11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 < (-21466272985161299743754710593791727193659222351207107361912613475686642524719954671320799833210399040120825676953557869500151674049169015112650788246455690488855083003852369 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-21466272985161299743754710593791727193659222351207107361912613475686642524719954671320799833210399040120825676953557869500151674049169015112650788246455690488855083003852369 : Int) * 1099511627776 ≤ (-1984483190741 : Int) * 11893482828332769673340486086687894433378992818183798887507018613638447213245669111868883100159374318103755426635298719846569407906394402949372189343744000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogUp - q11EdgeS005G038082P00LogDown) / q11EdgeS005G038082P00LogDown)) + ((q11EdgeS005G038082P00LogK : Rat) * L2.lo))) = N3.frac (-1984483190741) 1099511627776 := root129_rup_cert (-1984483190741 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082P00LogPositive.lo = N3.frac (-124030199423) (68719476736) := by simp only [q11EdgeS005G038082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082P00LogPositive.hi = N3.frac (-1984483190741) (1099511627776) := by simp only [q11EdgeS005G038082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1984483190768 : Int) * 68719476736 = (-124030199423 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogK : Rat) * L2.hi))) = q11EdgeS005G038082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1984483190741 : Int) * 1099511627776 = (-1984483190741 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P00LogY * q11EdgeS005G038082P00LogP6) / ((1 : Rat) - (q11EdgeS005G038082P00LogY ^ 2))))) + ((q11EdgeS005G038082P00LogUp - q11EdgeS005G038082P00LogDown) / q11EdgeS005G038082P00LogDown)) + ((q11EdgeS005G038082P00LogK : Rat) * L2.lo))) = q11EdgeS005G038082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082P00LogValue : QI := ⟨((-124030199423 : Rat) / 68719476736), ((-1984483190741 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P00LogValue_exact : logI q11EdgeS005G038082P00LogArgument = q11EdgeS005G038082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P00LogArgument q11EdgeS005G038082P00LogK q11EdgeS005G038082P00LogPositive q11EdgeS005G038082P00LogValue q11EdgeS005G038082P00LogK_exact q11EdgeS005G038082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P00LogArgument = N3.frac (140036007488713619063161888314972584811484234321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (140036007488713619063161888314972584811484234321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P00LogPositive.lo = N3.frac (-124030199423) (68719476736) := by simp only [q11EdgeS005G038082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P00LogPositive.hi = N3.frac (-1984483190741) (1099511627776) := by simp only [q11EdgeS005G038082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P00LogValue.lo = N3.frac (-124030199423) (68719476736) := by simp only [q11EdgeS005G038082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P00LogValue.hi = N3.frac (-1984483190741) (1099511627776) := by simp only [q11EdgeS005G038082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-124030199423 : Int) * 68719476736 = (-124030199423 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P00LogPositive.lo = q11EdgeS005G038082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1984483190741 : Int) * 1099511627776 = (-1984483190741 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P00LogPositive.hi = q11EdgeS005G038082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P00AtanMagnitude : Rat := ((366054666538261673498889 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082P00AtanReduced : Rat := ((77717363531425000000000 : Rat) / 366054666538261673498889)
def q11EdgeS005G038082P00AtanRatio : Rat := ((-55185212412561673498889 : Rat) / 1541936029684471693995556)
def q11EdgeS005G038082P00AtanDown : Rat := ((-614859963 : Rat) / 17179869184)
def q11EdgeS005G038082P00AtanUp : Rat := ((-39351037631 : Rat) / 1099511627776)
def q11EdgeS005G038082P00AtanIndex : Nat := 1
theorem q11EdgeS005G038082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P00AtanArgument = q11EdgeS005G038082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P00AtanArgument = N3.frac (-366054666538261673498889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-366054666538261673498889 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P00AtanArgument) = N3.frac (366054666538261673498889) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-366054666538261673498889) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082P00AtanMagnitude = N3.frac (366054666538261673498889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (366054666538261673498889 : Int) * 77717363531425000000000 = (366054666538261673498889 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P00AtanArgument) = q11EdgeS005G038082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P00AtanMagnitude = q11EdgeS005G038082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P00AtanMagnitude = N3.frac (366054666538261673498889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (366054666538261673498889 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (366054666538261673498889 : Int) = (77717363531425000000000 : Int) * 1 * (366054666538261673498889 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P00AtanMagnitude) = N3.frac (77717363531425000000000) (366054666538261673498889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P00AtanReduced = N3.frac (77717363531425000000000) (366054666538261673498889) := by simp only [q11EdgeS005G038082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 366054666538261673498889 = (77717363531425000000000 : Int) * 366054666538261673498889 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P00AtanMagnitude) = q11EdgeS005G038082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P00AtanIndex_exact : atIdx q11EdgeS005G038082P00AtanReduced = q11EdgeS005G038082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P00AtanReduced = N3.frac (77717363531425000000000) (366054666538261673498889) := by simp only [q11EdgeS005G038082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (366054666538261673498889 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 366054666538261673498889 ≤ (77717363531425000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G038082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (366054666538261673498889 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (77717363531425000000000 : Int) * 8 < (3 : Int) * 366054666538261673498889 := by decide +kernel
  have hBridge25 : q11EdgeS005G038082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G038082P00AtanIndex]
theorem q11EdgeS005G038082P00AtanRatio_exact : (q11EdgeS005G038082P00AtanReduced - (q11EdgeS005G038082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P00AtanReduced * ((q11EdgeS005G038082P00AtanIndex : Rat) / 4)) = q11EdgeS005G038082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P00AtanReduced = N3.frac (77717363531425000000000) (366054666538261673498889) := by simp only [q11EdgeS005G038082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G038082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G038082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1464218666153046693995556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 4 - (1 : Int) * 366054666538261673498889) * (1464218666153046693995556 : Int) = (-55185212412561673498889 : Int) * 366054666538261673498889 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P00AtanReduced - ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-55185212412561673498889) (1464218666153046693995556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (1 : Int) * (366054666538261673498889 : Int) = (19429340882856250000000 : Int) * 366054666538261673498889 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P00AtanReduced * ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (19429340882856250000000) (366054666538261673498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 366054666538261673498889 + (19429340882856250000000 : Int) * 1) * (366054666538261673498889 : Int) = (385484007421117923498889 : Int) * 1 * 366054666538261673498889 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P00AtanReduced * ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (385484007421117923498889) (366054666538261673498889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1464218666153046693995556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (366054666538261673498889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1541936029684471693995556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (385484007421117923498889 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-55185212412561673498889 : Int) * 366054666538261673498889 * (1541936029684471693995556 : Int) = (-55185212412561673498889 : Int) * 1464218666153046693995556 * (385484007421117923498889 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P00AtanReduced - ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P00AtanReduced * ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-55185212412561673498889) (1541936029684471693995556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P00AtanRatio = N3.frac (-55185212412561673498889) (1541936029684471693995556) := by simp only [q11EdgeS005G038082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1541936029684471693995556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1541936029684471693995556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-55185212412561673498889 : Int) * 1541936029684471693995556 = (-55185212412561673498889 : Int) * 1541936029684471693995556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P00AtanReduced - ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P00AtanReduced * ((q11EdgeS005G038082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P00AtanDown_exact : rdn q11EdgeS005G038082P00AtanRatio = q11EdgeS005G038082P00AtanDown := by
  have hBridge1 : q11EdgeS005G038082P00AtanRatio = N3.frac (-55185212412561673498889) (1541936029684471693995556) := by simp only [q11EdgeS005G038082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1541936029684471693995556 : Nat) := by decide +kernel
  have hInt3 : (-39351037632 : Int) * 1541936029684471693995556 ≤ (-55185212412561673498889 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-55185212412561673498889 : Int) * 1099511627776 < ((-39351037632 : Int)+1) * 1541936029684471693995556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P00AtanRatio) = N3.frac (-39351037632) 1099511627776 := root129_rdn_cert (-39351037632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-39351037632 : Int) * 17179869184 = (-614859963 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P00AtanRatio) = q11EdgeS005G038082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P00AtanUp_exact : rup q11EdgeS005G038082P00AtanRatio = q11EdgeS005G038082P00AtanUp := by
  have hBridge1 : q11EdgeS005G038082P00AtanRatio = N3.frac (-55185212412561673498889) (1541936029684471693995556) := by simp only [q11EdgeS005G038082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1541936029684471693995556 : Nat) := by decide +kernel
  have hInt3 : ((-39351037631 : Int)-1) * 1541936029684471693995556 < (-55185212412561673498889 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-55185212412561673498889 : Int) * 1099511627776 ≤ (-39351037631 : Int) * 1541936029684471693995556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P00AtanRatio) = N3.frac (-39351037631) 1099511627776 := root129_rup_cert (-39351037631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P00AtanUp = N3.frac (-39351037631) (1099511627776) := by simp only [q11EdgeS005G038082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-39351037631 : Int) * 1099511627776 = (-39351037631 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P00AtanRatio) = q11EdgeS005G038082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P00AtanH0 : Rat := ((861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637 : Rat) / (385 * 2 ^ 340))
def q11EdgeS005G038082P00AtanH1 : Rat := ((2919348593678355482913709710846980481456388348485146812425216959862255129067037277001 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS005G038082P00AtanH2 : Rat := ((1977938155885922164397924148977847072787322685110231378987572037 : Rat) / (385 * 2 ^ 204))
def q11EdgeS005G038082P00AtanH3 : Rat := ((957281504128566271760533872585570511863831 : Rat) / (77 * 2 ^ 136))
def q11EdgeS005G038082P00AtanH4 : Rat := ((3243224482005977832095 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G038082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P00AtanP1 : Rat := ((378052774100361369 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G038082P00AtanP2 : Rat := ((142923900004978863915847616387554161 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G038082P00AtanP3 : Rat := ((54032776882124911582073479535261877217334384159606409 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G038082P00AtanP4 : Rat := ((20427241192633197296869215365518833763213030588162450995658579708413921 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G038082P00AtanP5 : Rat := ((7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G038082P00AtanP6 : Rat := ((2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G038082P00AtanH6_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 6 0 = q11EdgeS005G038082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P00AtanH5_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 5 1 = q11EdgeS005G038082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-378052774100361369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH6)) = q11EdgeS005G038082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P00AtanDown ^ 2) 5 0 q11EdgeS005G038082P00AtanH6 q11EdgeS005G038082P00AtanH5 q11EdgeS005G038082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f49eeff15f5fee54 : q11EdgeS005G038082P00AtanH4 = N3.frac (3243224482005977832095) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanH4_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 4 2 = q11EdgeS005G038082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH4 = N3.frac (3243224482005977832095) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f49eeff15f5fee54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-378052774100361369 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-378052774100361369 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH5) = N3.frac (-378052774100361369) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-378052774100361369 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3243224482005977832095 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH5)) = N3.frac (3243224482005977832095) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3243224482005977832095 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3243224482005977832095 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH5)) = q11EdgeS005G038082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P00AtanDown ^ 2) 4 1 q11EdgeS005G038082P00AtanH5 q11EdgeS005G038082P00AtanH4 q11EdgeS005G038082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ab09c44d467453b : q11EdgeS005G038082P00AtanH3 = N3.frac (957281504128566271760533872585570511863831) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanH3_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 3 3 = q11EdgeS005G038082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH3 = N3.frac (957281504128566271760533872585570511863831) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_8ab09c44d467453b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P00AtanH4 = N3.frac (3243224482005977832095) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f49eeff15f5fee54
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-378052774100361369 : Int) * (3243224482005977832095 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-136234445828063050332717420326967370895 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH4) = N3.frac (-136234445828063050332717420326967370895) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-136234445828063050332717420326967370895 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (957281504128566271760533872585570511863831 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH4)) = N3.frac (957281504128566271760533872585570511863831) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (957281504128566271760533872585570511863831 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (957281504128566271760533872585570511863831 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH4)) = q11EdgeS005G038082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P00AtanDown ^ 2) 3 2 q11EdgeS005G038082P00AtanH4 q11EdgeS005G038082P00AtanH3 q11EdgeS005G038082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ee2162adf850c3de : q11EdgeS005G038082P00AtanH2 = N3.frac (1977938155885922164397924148977847072787322685110231378987572037) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanH2_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 2 4 = q11EdgeS005G038082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH2 = N3.frac (1977938155885922164397924148977847072787322685110231378987572037) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_ee2162adf850c3de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P00AtanH3 = N3.frac (957281504128566271760533872585570511863831) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_8ab09c44d467453b
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-378052774100361369 : Int) * (957281504128566271760533872585570511863831 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-361902928230771013954629757293050704006280646033878820744639 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH3) = N3.frac (-361902928230771013954629757293050704006280646033878820744639) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-361902928230771013954629757293050704006280646033878820744639 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1977938155885922164397924148977847072787322685110231378987572037 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH3)) = N3.frac (1977938155885922164397924148977847072787322685110231378987572037) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1977938155885922164397924148977847072787322685110231378987572037 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1977938155885922164397924148977847072787322685110231378987572037 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH3)) = q11EdgeS005G038082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P00AtanDown ^ 2) 2 3 q11EdgeS005G038082P00AtanH3 q11EdgeS005G038082P00AtanH2 q11EdgeS005G038082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_809f2f166cf2497d : q11EdgeS005G038082P00AtanH1 = N3.frac (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanH1_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 1 5 = q11EdgeS005G038082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH1 = N3.frac (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_809f2f166cf2497d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P00AtanH2 = N3.frac (1977938155885922164397924148977847072787322685110231378987572037) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_ee2162adf850c3de
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-378052774100361369 : Int) * (1977938155885922164397924148977847072787322685110231378987572037 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-747765006831625882920765820609083078764603936036629819130515657214631201619438653 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH2) = N3.frac (-747765006831625882920765820609083078764603936036629819130515657214631201619438653) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-747765006831625882920765820609083078764603936036629819130515657214631201619438653 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH2)) = N3.frac (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH2)) = q11EdgeS005G038082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P00AtanDown ^ 2) 1 4 q11EdgeS005G038082P00AtanH2 q11EdgeS005G038082P00AtanH1 q11EdgeS005G038082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80c1874143cb8442 : q11EdgeS005G038082P00AtanH0 = N3.frac (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanH0_exact : hsum (-q11EdgeS005G038082P00AtanDown ^ 2) 0 6 = q11EdgeS005G038082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge8 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (-378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P00AtanH0 = N3.frac (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_80c1874143cb8442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P00AtanH1 = N3.frac (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_809f2f166cf2497d
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-378052774100361369 : Int) * (2919348593678355482913709710846980481456388348485146812425216959862255129067037277001 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-367889278135363658507807353583438291995880095267110232894743116496251064551105150237358001555950858123 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH1) = N3.frac (-367889278135363658507807353583438291995880095267110232894743116496251064551105150237358001555950858123) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-367889278135363658507807353583438291995880095267110232894743116496251064551105150237358001555950858123 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH1)) = N3.frac (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P00AtanDown ^ 2)) * q11EdgeS005G038082P00AtanH1)) = q11EdgeS005G038082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P00AtanDown ^ 2) 0 5 q11EdgeS005G038082P00AtanH1 q11EdgeS005G038082P00AtanH0 q11EdgeS005G038082P00AtanH1_exact hBridge33
theorem q11EdgeS005G038082P00AtanP0_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a0e633884b66ee90 : q11EdgeS005G038082P00AtanP1 = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanP1_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP1 = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_a0e633884b66ee90
  have hBridge2 : q11EdgeS005G038082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge10 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (378052774100361369 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P00AtanP0 * (q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378052774100361369 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (378052774100361369 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P00AtanP0 * (q11EdgeS005G038082P00AtanDown ^ 2)) = q11EdgeS005G038082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00AtanDown ^ 2) 0 q11EdgeS005G038082P00AtanP0 q11EdgeS005G038082P00AtanP1 q11EdgeS005G038082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fea12b1fd0d0684f : q11EdgeS005G038082P00AtanP2 = N3.frac (142923900004978863915847616387554161) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanP2_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP2 = N3.frac (142923900004978863915847616387554161) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_fea12b1fd0d0684f
  have hBridge2 : q11EdgeS005G038082P00AtanP1 = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_a0e633884b66ee90
  have hBridge3 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge10 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (378052774100361369 : Int) * (378052774100361369 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (142923900004978863915847616387554161 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P00AtanP1 * (q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (142923900004978863915847616387554161) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142923900004978863915847616387554161 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (142923900004978863915847616387554161 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P00AtanP1 * (q11EdgeS005G038082P00AtanDown ^ 2)) = q11EdgeS005G038082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00AtanDown ^ 2) 1 q11EdgeS005G038082P00AtanP1 q11EdgeS005G038082P00AtanP2 q11EdgeS005G038082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2eb82e1bce7d82fe : q11EdgeS005G038082P00AtanP3 = N3.frac (54032776882124911582073479535261877217334384159606409) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanP3_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP3 = N3.frac (54032776882124911582073479535261877217334384159606409) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_2eb82e1bce7d82fe
  have hBridge2 : q11EdgeS005G038082P00AtanP2 = N3.frac (142923900004978863915847616387554161) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_fea12b1fd0d0684f
  have hBridge3 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge10 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142923900004978863915847616387554161 : Int) * (378052774100361369 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (54032776882124911582073479535261877217334384159606409 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P00AtanP2 * (q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (54032776882124911582073479535261877217334384159606409) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54032776882124911582073479535261877217334384159606409 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (54032776882124911582073479535261877217334384159606409 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P00AtanP2 * (q11EdgeS005G038082P00AtanDown ^ 2)) = q11EdgeS005G038082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00AtanDown ^ 2) 2 q11EdgeS005G038082P00AtanP2 q11EdgeS005G038082P00AtanP3 q11EdgeS005G038082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7d0160e52587e3e : q11EdgeS005G038082P00AtanP4 = N3.frac (20427241192633197296869215365518833763213030588162450995658579708413921) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanP4_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP4 = N3.frac (20427241192633197296869215365518833763213030588162450995658579708413921) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e7d0160e52587e3e
  have hBridge2 : q11EdgeS005G038082P00AtanP3 = N3.frac (54032776882124911582073479535261877217334384159606409) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_2eb82e1bce7d82fe
  have hBridge3 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge10 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54032776882124911582073479535261877217334384159606409 : Int) * (378052774100361369 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (20427241192633197296869215365518833763213030588162450995658579708413921 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P00AtanP3 * (q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (20427241192633197296869215365518833763213030588162450995658579708413921) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20427241192633197296869215365518833763213030588162450995658579708413921 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (20427241192633197296869215365518833763213030588162450995658579708413921 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P00AtanP3 * (q11EdgeS005G038082P00AtanDown ^ 2)) = q11EdgeS005G038082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00AtanDown ^ 2) 3 q11EdgeS005G038082P00AtanP3 q11EdgeS005G038082P00AtanP4 q11EdgeS005G038082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f77c2aee1b26075f : q11EdgeS005G038082P00AtanP5 = N3.frac (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanP5_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP5 = N3.frac (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_f77c2aee1b26075f
  have hBridge2 : q11EdgeS005G038082P00AtanP4 = N3.frac (20427241192633197296869215365518833763213030588162450995658579708413921) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e7d0160e52587e3e
  have hBridge3 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge10 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20427241192633197296869215365518833763213030588162450995658579708413921 : Int) * (378052774100361369 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P00AtanP4 * (q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P00AtanP4 * (q11EdgeS005G038082P00AtanDown ^ 2)) = q11EdgeS005G038082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00AtanDown ^ 2) 4 q11EdgeS005G038082P00AtanP4 q11EdgeS005G038082P00AtanP5 q11EdgeS005G038082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e312719021337cc8 : q11EdgeS005G038082P00AtanP6 = N3.frac (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanP6_exact : (q11EdgeS005G038082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P00AtanP6 = N3.frac (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_e312719021337cc8
  have hBridge2 : q11EdgeS005G038082P00AtanP5 = N3.frac (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_f77c2aee1b26075f
  have hBridge3 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-614859963 : Int) * (-614859963 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (378052774100361369 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P00AtanDown ^ 2) = (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanDown) := pow_two q11EdgeS005G038082P00AtanDown
  have hBridge10 : (q11EdgeS005G038082P00AtanDown ^ 2) = N3.frac (378052774100361369) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7722575200092154493556568779698712921466850918561147750014646791985702090398895930217849 : Int) * (378052774100361369 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P00AtanP5 * (q11EdgeS005G038082P00AtanDown ^ 2)) = N3.frac (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P00AtanP5 * (q11EdgeS005G038082P00AtanDown ^ 2)) = q11EdgeS005G038082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P00AtanDown ^ 2) 5 q11EdgeS005G038082P00AtanP5 q11EdgeS005G038082P00AtanP6 q11EdgeS005G038082P00AtanP5_exact hBridge19
def q11EdgeS005G038082P00AtanSeries : QI := ⟨((-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323 : Rat) / (5005 * 2 ^ 442)), ((-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS005G038082P00AtanShifted : QI := ⟨((1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269 : Rat) / (477313995361328125 * 2 ^ 442)), ((1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS005G038082P00AtanPositive : QI := ⟨((7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637 : Rat) / (477313995361328125 * 2 ^ 442)), ((7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS005G038082P00AtanValue : QI := ⟨((-748543093281 : Rat) / 549755813888), ((-23391971665 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_ee8549ad46d6c989 : q11EdgeS005G038082P00AtanSeries.lo = N3.frac (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0b854d9a3895e78 : q11EdgeS005G038082P00AtanSeries.hi = N3.frac (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanSeries_exact : atser q11EdgeS005G038082P00AtanRatio = q11EdgeS005G038082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P00AtanRatio q11EdgeS005G038082P00AtanDown q11EdgeS005G038082P00AtanUp q11EdgeS005G038082P00AtanH0 q11EdgeS005G038082P00AtanP6 q11EdgeS005G038082P00AtanSeries
    q11EdgeS005G038082P00AtanDown_exact q11EdgeS005G038082P00AtanUp_exact q11EdgeS005G038082P00AtanH0_exact q11EdgeS005G038082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P00AtanDown = N3.frac (-614859963) (17179869184) := by simp only [q11EdgeS005G038082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P00AtanUp = N3.frac (-39351037631) (1099511627776) := by simp only [q11EdgeS005G038082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P00AtanH0 = N3.frac (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_80c1874143cb8442
  have hBridge7 : q11EdgeS005G038082P00AtanP6 = N3.frac (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_e312719021337cc8
  have hInt8 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-614859963 : Int) * 1 < (0 : Int) * 17179869184 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-614859963 : Int) * (861933836460319257406107470665267608784837636340072960703601060754563619339810858821400476908012788715637 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (-529968606794439949576906715387270027322543744041064716035516602182311739068422189081924520839843097673223383341431 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanH0) = N3.frac (-529968606794439949576906715387270027322543744041064716035516602182311739068422189081924520839843097673223383341431) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G038082P00AtanDown) = N3.frac (614859963) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-614859963) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (614859963 : Int) * (2919540977593492281212323504219732225863409375142892641822600058743135365708044663174763190408317793875281 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) = N3.frac (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) / (13 : Rat)) = N3.frac (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-529968606794439949576906715387270027322543744041064716035516602182311739068422189081924520839843097673223383341431 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanH0) - (((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) / (13 : Rat))) = N3.frac (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-529968606794439949576906715387270027322543744041064716035516602182311739068422189081924520839843097673223383341431 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (1795108857460118493066994824948574900264283531454212089464016124682602037463239810401982357788220233634396902274603 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (-2033448613380588091432120231080359362257377040139464118076396170302162235723335611625130934711020843831566208248133601093568664551197013 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanH0) + (((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) / (13 : Rat))) = N3.frac (-2033448613380588091432120231080359362257377040139464118076396170302162235723335611625130934711020843831566208248133601093568664551197013) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-39351037631 : Int) * 17179869184 - (-614859963 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge44 : (q11EdgeS005G038082P00AtanUp - q11EdgeS005G038082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2033448613380588091432120231080359362257377040139464118076396170302162235723335611625130934711020843831566208248133601093568664551197013 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanH0) + (((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P00AtanUp - q11EdgeS005G038082P00AtanDown)) = N3.frac (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G038082P00AtanSeries.lo = N3.frac (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ee8549ad46d6c989
  have hBridge53 : q11EdgeS005G038082P00AtanSeries.hi = N3.frac (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f0b854d9a3895e78
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanH0) - (((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) / (13 : Rat))) = q11EdgeS005G038082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G038082P00AtanDown * q11EdgeS005G038082P00AtanH0) + (((-q11EdgeS005G038082P00AtanDown) * q11EdgeS005G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P00AtanUp - q11EdgeS005G038082P00AtanDown)) = q11EdgeS005G038082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aad14c911f8632c5 : q11EdgeS005G038082P00AtanShifted.lo = N3.frac (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d3f9ce23464c845 : q11EdgeS005G038082P00AtanShifted.hi = N3.frac (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanShifted_exact : atanS q11EdgeS005G038082P00AtanReduced = q11EdgeS005G038082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P00AtanReduced q11EdgeS005G038082P00AtanRatio q11EdgeS005G038082P00AtanIndex q11EdgeS005G038082P00AtanSeries q11EdgeS005G038082P00AtanShifted
    q11EdgeS005G038082P00AtanIndex_exact q11EdgeS005G038082P00AtanRatio_exact q11EdgeS005G038082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P00AtanSeries.lo = N3.frac (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ee8549ad46d6c989
  have hBridge9 : q11EdgeS005G038082P00AtanSeries.hi = N3.frac (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f0b854d9a3895e78
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (-2033448613380588092814354051324650601918963055349866791279894489521905544610628027630734503557715497841092623745063180992054279302641323 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G038082P00AtanSeries.lo) = N3.frac (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (-2033448613328891448872820321115447860433876742415383408103955115575292435405391846232353773994535343858897848862786819590674259733809493 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G038082P00AtanSeries.hi) = N3.frac (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G038082P00AtanShifted.lo = N3.frac (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_aad14c911f8632c5
  have hBridge21 : q11EdgeS005G038082P00AtanShifted.hi = N3.frac (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6d3f9ce23464c845
  have hInt22 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G038082P00AtanSeries.lo) = q11EdgeS005G038082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G038082P00AtanSeries.hi) = q11EdgeS005G038082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G038082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ba6f9e9edc10e2a4 : q11EdgeS005G038082P00AtanPositive.lo = N3.frac (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a78f0938d01733a5 : q11EdgeS005G038082P00AtanPositive.hi = N3.frac (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P00AtanPositive_exact : atanP q11EdgeS005G038082P00AtanMagnitude = q11EdgeS005G038082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P00AtanMagnitude q11EdgeS005G038082P00AtanReduced q11EdgeS005G038082P00AtanShifted q11EdgeS005G038082P00AtanPositive
    q11EdgeS005G038082P00AtanReduced_exact q11EdgeS005G038082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P00AtanMagnitude = N3.frac (366054666538261673498889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (366054666538261673498889 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P00AtanShifted.lo = N3.frac (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_aad14c911f8632c5
  have hBridge24 : q11EdgeS005G038082P00AtanShifted.hi = N3.frac (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6d3f9ce23464c845
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (1134052103125677521722458050011580060641250142347131671285669208342489346028716904979340094591562168777463044708827577096026192132812642871260869339323 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P00AtanShifted.hi) = N3.frac (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (1134052103120747345554472529702984164234116421018208770859072700982353890938085609978884467796778929610494523217969885896020848436808547851689861011269 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P00AtanShifted.lo) = N3.frac (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P00AtanPositive.lo = N3.frac (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ba6f9e9edc10e2a4
  have hBridge46 : q11EdgeS005G038082P00AtanPositive.hi = N3.frac (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a78f0938d01733a5
  have hInt47 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P00AtanShifted.hi) = q11EdgeS005G038082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P00AtanShifted.lo) = q11EdgeS005G038082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P00AtanValue_exact : atanI q11EdgeS005G038082P00AtanArgument = q11EdgeS005G038082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P00AtanArgument q11EdgeS005G038082P00AtanMagnitude q11EdgeS005G038082P00AtanPositive q11EdgeS005G038082P00AtanValue
    q11EdgeS005G038082P00AtanMagnitude_exact q11EdgeS005G038082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P00AtanArgument = N3.frac (-366054666538261673498889) (77717363531425000000000) := by simp only [q11EdgeS005G038082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-366054666538261673498889 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P00AtanPositive.lo = N3.frac (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_ba6f9e9edc10e2a4
  have hBridge10 : q11EdgeS005G038082P00AtanPositive.hi = N3.frac (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_a78f0938d01733a5
  have hBridge11 : (-q11EdgeS005G038082P00AtanPositive.hi) = N3.frac (-7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451) (((477313995361328125 * 2 ^ 442 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1497086186562 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) ≤ (-7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218803647187636011974982037918134665409212286507390962905747754153120457026613800953384589191848903590425980407001484059853792197761789991542035841024 rfl
  have hInt14 : (-7380898424831295727124473081776227765567374303227230083410844000540158595431331434472142898186603066368058918214393834385718864174450410536543348107451 : Int) * 1099511627776 < ((-1497086186562 : Int)+1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5201982219638410227161722255689730153223353167498844177222475019665699717023056606591565372742220857494512695710898858519839824954238210008457964158975 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P00AtanPositive.hi)) = N3.frac (-1497086186562) 1099511627776 := root129_rdn_cert (-1497086186562 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P00AtanPositive.lo) = N3.frac (-7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637) (((477313995361328125 * 2 ^ 442 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1497086186560 : Int)-1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) < (-7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218803833846876687436063943048941277904793382203721717762724155763829453372184498564819147193482680943457058990329086449618107581790593978612148338687 rfl
  have hInt19 : (-7380898424826365550929383632133501637964557060430267858891084665909991964640059025602593170521571475163365646913865794380288827097856813804073871693637 : Int) * 1099511627776 ≤ (-1497086186560 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5201982032979169551700640350558923540727772071802513422365498618054990720677485908980130814740587080141481617127571256130075509570209406021387851661312 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P00AtanPositive.lo)) = N3.frac (-1497086186560) 1099511627776 := root129_rup_cert (-1497086186560 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P00AtanValue.lo = N3.frac (-748543093281) (549755813888) := by simp only [q11EdgeS005G038082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P00AtanValue.hi = N3.frac (-23391971665) (17179869184) := by simp only [q11EdgeS005G038082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1497086186562 : Int) * 549755813888 = (-748543093281 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P00AtanPositive.hi)) = q11EdgeS005G038082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1497086186560 : Int) * 17179869184 = (-23391971665 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P00AtanPositive.lo)) = q11EdgeS005G038082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P00 : EV := ⟨⟨((703772920815 : Rat) / 1099511627776), ((351886460411 : Rat) / 549755813888)⟩, ⟨((-124030199423 : Rat) / 137438953472), ((-1984483190741 : Rat) / 2199023255552)⟩, ⟨((-748543093281 : Rat) / 549755813888), ((-23391971665 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS005G038082P00AtU_exact : edge q11EdgeS005G038082P00U q11EdgeS005G038082Y = q11EdgeS005G038082P00 := by
  refine q11Edge082_exact q11EdgeS005G038082P00U q11EdgeS005G038082Y q11EdgeS005G038082P00LogArgument q11EdgeS005G038082P00AtanArgument q11EdgeS005G038082P00LogValue q11EdgeS005G038082P00AtanValue q11EdgeS005G038082P00
    q11EdgeS005G038082P00LogArgument_exact q11EdgeS005G038082P00AtanArgument_exact q11EdgeS005G038082P00LogValue_exact q11EdgeS005G038082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P00U = N3.frac (-366054666538261673498889) (922664708991158604445000) := by simp only [q11EdgeS005G038082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-366054666538261673498889 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P00LogValue.lo = N3.frac (-124030199423) (68719476736) := by simp only [q11EdgeS005G038082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P00LogValue.hi = N3.frac (-1984483190741) (1099511627776) := by simp only [q11EdgeS005G038082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-124030199423 : Int) * (137438953472 : Int) = (-124030199423 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) = N3.frac (-124030199423) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1984483190741 : Int) * (2199023255552 : Int) = (-1984483190741 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) = N3.frac (-1984483190741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P00AtanValue.lo = N3.frac (-748543093281) (549755813888) := by simp only [q11EdgeS005G038082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P00AtanValue.hi = N3.frac (-23391971665) (17179869184) := by simp only [q11EdgeS005G038082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1984483190741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4183506446293 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) - (1 : Rat)) = N3.frac (-4183506446293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-366054666538261673498889 : Int) * (-4183506446293 : Int) * (2028961152148676279931020918128640000 : Int) = (1531392057158452234013060175673668477 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) - (1 : Rat))) = N3.frac (1531392057158452234013060175673668477) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-748543093281 : Int) * (1585125900116153343696110092288 : Int) = (-181796236560802660468298203125 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.lo) = N3.frac (-181796236560802660468298203125) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (156073934780667406148540070625280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1531392057158452234013060175673668477 : Int) * 1585125900116153343696110092288 + (-181796236560802660468298203125 : Int) * 2028961152148676279931020918128640000) * (156073934780667406148540070625280000 : Int) = (99899451873894217585664498128743729 : Int) * 2028961152148676279931020918128640000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.lo)) = N3.frac (99899451873894217585664498128743729) (156073934780667406148540070625280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-124030199423 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-261469152895 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) - (1 : Rat)) = N3.frac (-261469152895) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25362014401858453499137761476608000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-366054666538261673498889 : Int) * (-261469152895 : Int) * (25362014401858453499137761476608000 : Int) = (19142400714604196375119915510726731 : Int) * 922664708991158604445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) - (1 : Rat))) = N3.frac (19142400714604196375119915510726731) (25362014401858453499137761476608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (49535184378629791990503440384 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-23391971665 : Int) * (49535184378629791990503440384 : Int) = (-5681132392517493553351953125 : Int) * 184532941798231720889 * 17179869184 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.hi) = N3.frac (-5681132392517493553351953125) (49535184378629791990503440384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25362014401858453499137761476608000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (49535184378629791990503440384 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25362014401858453499137761476608000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((19142400714604196375119915510726731 : Int) * 49535184378629791990503440384 + (-5681132392517493553351953125 : Int) * 25362014401858453499137761476608000) * (25362014401858453499137761476608000 : Int) = (16233660929635239675803715510726731 : Int) * 25362014401858453499137761476608000 * 49535184378629791990503440384 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.hi)) = N3.frac (16233660929635239675803715510726731) (25362014401858453499137761476608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (156073934780667406148540070625280000 : Nat) := by decide +kernel
  have hInt79 : (703772920815 : Int) * 156073934780667406148540070625280000 ≤ (99899451873894217585664498128743729 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (99899451873894217585664498128743729 : Int) * 1099511627776 < ((703772920815 : Int)+1) * 156073934780667406148540070625280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.lo))) = N3.frac (703772920815) 1099511627776 := root129_rdn_cert (703772920815 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25362014401858453499137761476608000 : Nat) := by decide +kernel
  have hInt83 : ((703772920822 : Int)-1) * 25362014401858453499137761476608000 < (16233660929635239675803715510726731 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16233660929635239675803715510726731 : Int) * 1099511627776 ≤ (703772920822 : Int) * 25362014401858453499137761476608000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.hi))) = N3.frac (703772920822) 1099511627776 := root129_rup_cert (703772920822 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P00.g.lo = N3.frac (703772920815) (1099511627776) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (703772920815 : Int) * 1099511627776 = (703772920815 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.lo))) = q11EdgeS005G038082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P00.g.hi = N3.frac (351886460411) (549755813888) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (703772920822 : Int) * 549755813888 = (351886460411 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P00AtanValue.hi))) = q11EdgeS005G038082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P00.l.lo = N3.frac (-124030199423) (137438953472) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-124030199423 : Int) * 137438953472 = (-124030199423 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.lo) = q11EdgeS005G038082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P00.l.hi = N3.frac (-1984483190741) (2199023255552) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1984483190741 : Int) * 2199023255552 = (-1984483190741 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P00LogValue.hi) = q11EdgeS005G038082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P00.a.lo = N3.frac (-748543093281) (549755813888) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-748543093281 : Int) * 549755813888 = (-748543093281 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P00AtanValue.lo = q11EdgeS005G038082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P00.a.hi = N3.frac (-23391971665) (17179869184) := by simp only [q11EdgeS005G038082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-23391971665 : Int) * 17179869184 = (-23391971665 : Int) * 17179869184 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P00AtanValue.hi = q11EdgeS005G038082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P00_exact : edge (q11EdgeS005G038082X - pinnedEdge 0) q11EdgeS005G038082Y = q11EdgeS005G038082P00 := by
  rw [q11EdgeS005G038082P00U_exact]
  exact q11EdgeS005G038082P00AtU_exact

end Li2Lean.P0.Q11Data
end
