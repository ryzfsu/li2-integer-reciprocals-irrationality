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

def q11EdgeS005G038082E2U : Rat := ((-1980717907272789231277639 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082E2LogArgument : Rat := ((3929283416785373348078144607289191219688301414321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082E2AtanArgument : Rat := ((-1980717907272789231277639 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082E2U_exact : q11EdgeS005G038082X - 2 = q11EdgeS005G038082E2U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 1 - (2 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (-1980717907272789231277639 : Int) * 922664708991158604445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - (2 : Rat)) = N3.frac (-1980717907272789231277639) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082E2U = N3.frac (-1980717907272789231277639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1980717907272789231277639 : Int) * 922664708991158604445000 = (-1980717907272789231277639 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - (2 : Rat)) = q11EdgeS005G038082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082E2LogArgument_exact : q11EdgeS005G038082E2U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082E2LogArgument := by
  have hBridge1 : q11EdgeS005G038082E2U = N3.frac (-1980717907272789231277639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1980717907272789231277639 : Int) * (-1980717907272789231277639 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (3923243428191097679531182076664191219688301414321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2U * q11EdgeS005G038082E2U) = N3.frac (3923243428191097679531182076664191219688301414321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2U ^ 2) = (q11EdgeS005G038082E2U * q11EdgeS005G038082E2U) := pow_two q11EdgeS005G038082E2U
  have hBridge8 : (q11EdgeS005G038082E2U ^ 2) = N3.frac (3923243428191097679531182076664191219688301414321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3923243428191097679531182076664191219688301414321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (3929283416785373348078144607289191219688301414321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082E2U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (3929283416785373348078144607289191219688301414321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082E2LogArgument = N3.frac (3929283416785373348078144607289191219688301414321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3929283416785373348078144607289191219688301414321 : Int) * 851310165217739393686262233285359973758025000000 = (3929283416785373348078144607289191219688301414321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082E2U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082E2AtanArgument_exact : q11EdgeS005G038082E2U / q11EdgeS005G038082Y = q11EdgeS005G038082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G038082E2U = N3.frac (-1980717907272789231277639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1980717907272789231277639 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-1980717907272789231277639 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2U / q11EdgeS005G038082Y) = N3.frac (-1980717907272789231277639) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082E2AtanArgument = N3.frac (-1980717907272789231277639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1980717907272789231277639 : Int) * 77717363531425000000000 = (-1980717907272789231277639 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082E2U / q11EdgeS005G038082Y) = q11EdgeS005G038082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082E2LogK : Int := 2
def q11EdgeS005G038082E2LogDown : Rat := ((79294924277 : Rat) / 68719476736)
def q11EdgeS005G038082E2LogUp : Rat := ((1268718788433 : Rat) / 1099511627776)
def q11EdgeS005G038082E2LogY : Rat := ((10575447541 : Rat) / 148014401013)
theorem q11EdgeS005G038082E2LogK_exact : logRed q11EdgeS005G038082E2LogArgument = q11EdgeS005G038082E2LogK := by
  have hBridge1 : q11EdgeS005G038082E2LogArgument = N3.frac (3929283416785373348078144607289191219688301414321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-58453242298520541218217183730640240450254359919 : Int) * 3929283416785373348078144607289191219688301414321 + (269795152231230634592242109510889207135339143451 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082E2LogArgument.num = (3929283416785373348078144607289191219688301414321 : Int) ∧ q11EdgeS005G038082E2LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (-58453242298520541218217183730640240450254359919) (269795152231230634592242109510889207135339143451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 161 ≤ 3929283416785373348078144607289191219688301414321 := by decide +kernel
  have hInt6 : (3929283416785373348078144607289191219688301414321 : Nat) < 2 ^ (161 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3929283416785373348078144607289191219688301414321 = 161 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3405240660870957574745048933141439895032100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3929283416785373348078144607289191219688301414321 : Int) * 1 * (3405240660870957574745048933141439895032100000000 : Int) = (3929283416785373348078144607289191219688301414321 : Int) * 851310165217739393686262233285359973758025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082E2LogArgument / pow2z (2 : Int)) = N3.frac (3929283416785373348078144607289191219688301414321) (3405240660870957574745048933141439895032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3405240660870957574745048933141439895032100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3929283416785373348078144607289191219688301414321 : Int) * 3 ≤ (4 : Int) * 3405240660870957574745048933141439895032100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G038082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3405240660870957574745048933141439895032100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3405240660870957574745048933141439895032100000000 ≤ (3929283416785373348078144607289191219688301414321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (161 : Int) - 159 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3929283416785373348078144607289191219688301414321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G038082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G038082E2LogDown_exact : rdn (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK) = q11EdgeS005G038082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G038082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G038082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogArgument = N3.frac (3929283416785373348078144607289191219688301414321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3405240660870957574745048933141439895032100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3929283416785373348078144607289191219688301414321 : Int) * 1 * (3405240660870957574745048933141439895032100000000 : Int) = (3929283416785373348078144607289191219688301414321 : Int) * 851310165217739393686262233285359973758025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK) = N3.frac (3929283416785373348078144607289191219688301414321) (3405240660870957574745048933141439895032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3405240660870957574745048933141439895032100000000 : Nat) := by decide +kernel
  have hInt17 : (1268718788432 : Int) * 3405240660870957574745048933141439895032100000000 ≤ (3929283416785373348078144607289191219688301414321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3929283416785373348078144607289191219688301414321 : Int) * 1099511627776 < ((1268718788432 : Int)+1) * 3405240660870957574745048933141439895032100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK)) = N3.frac (1268718788432) 1099511627776 := root129_rdn_cert (1268718788432 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082E2LogDown = N3.frac (79294924277) (68719476736) := by simp only [q11EdgeS005G038082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1268718788432 : Int) * 68719476736 = (79294924277 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK)) = q11EdgeS005G038082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082E2LogUp_exact : rup (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK) = q11EdgeS005G038082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G038082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G038082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogArgument = N3.frac (3929283416785373348078144607289191219688301414321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3405240660870957574745048933141439895032100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3929283416785373348078144607289191219688301414321 : Int) * 1 * (3405240660870957574745048933141439895032100000000 : Int) = (3929283416785373348078144607289191219688301414321 : Int) * 851310165217739393686262233285359973758025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK) = N3.frac (3929283416785373348078144607289191219688301414321) (3405240660870957574745048933141439895032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3405240660870957574745048933141439895032100000000 : Nat) := by decide +kernel
  have hInt17 : ((1268718788433 : Int)-1) * 3405240660870957574745048933141439895032100000000 < (3929283416785373348078144607289191219688301414321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3929283416785373348078144607289191219688301414321 : Int) * 1099511627776 ≤ (1268718788433 : Int) * 3405240660870957574745048933141439895032100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK)) = N3.frac (1268718788433) 1099511627776 := root129_rup_cert (1268718788433 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082E2LogUp = N3.frac (1268718788433) (1099511627776) := by simp only [q11EdgeS005G038082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1268718788433 : Int) * 1099511627776 = (1268718788433 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082E2LogArgument / pow2z q11EdgeS005G038082E2LogK)) = q11EdgeS005G038082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082E2LogY_exact : logCoordinate q11EdgeS005G038082E2LogDown = q11EdgeS005G038082E2LogY := by
  have hBridge1 : q11EdgeS005G038082E2LogDown = N3.frac (79294924277) (68719476736) := by simp only [q11EdgeS005G038082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((79294924277 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (10575447541 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082E2LogDown - (1 : Rat)) = N3.frac (10575447541) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((79294924277 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148014401013 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082E2LogDown + (1 : Rat)) = N3.frac (148014401013) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10575447541 : Int) * 68719476736 * (148014401013 : Int) = (10575447541 : Int) * 68719476736 * (148014401013 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082E2LogDown - (1 : Rat)) / (q11EdgeS005G038082E2LogDown + (1 : Rat))) = N3.frac (10575447541) (148014401013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082E2LogDown = ((q11EdgeS005G038082E2LogDown - (1 : Rat)) / (q11EdgeS005G038082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082E2LogDown = N3.frac (10575447541) (148014401013) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10575447541 : Int) * 148014401013 = (10575447541 : Int) * 148014401013 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082E2LogDown = q11EdgeS005G038082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082E2LogH0 : Rat := ((1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708 : Rat) / 1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865)
def q11EdgeS005G038082E2LogH1 : Rat := ((29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803 : Rat) / 88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585)
def q11EdgeS005G038082E2LogH2 : Rat := ((812646312739574458324608592694054776285289365878826154390273445270368 : Rat) / 4048410675960999899802930312137040103770414659136610090548749672151465)
def q11EdgeS005G038082E2LogH3 : Rat := ((5300742388569554921374984149671122488218183815 : Rat) / 36957842738172070625082225269319522401291275197)
def q11EdgeS005G038082E2LogH4 : Rat := ((26888605866204546245332 : Rat) / 240990891979608929687859)
def q11EdgeS005G038082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082E2LogP1 : Rat := ((111840090692442946681 : Rat) / 21908262907237175426169)
def q11EdgeS005G038082E2LogP2 : Rat := ((12508205886093863432813716988266208915761 : Rat) / 479971983612624293832236691809344446770016561)
def q11EdgeS005G038082E2LogP3 : Rat := ((1398918880700486376233058497571346007408955061380300943539241 : Rat) / 10515352405093506233254364447109195074728349763991195040386362784809)
def q11EdgeS005G038082E2LogP4 : Rat := ((156455214488913171281610211092358749753107712272409682281798440482566647194209121 : Rat) / 230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721)
def q11EdgeS005G038082E2LogP5 : Rat := ((17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401 : Rat) / 5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849)
def q11EdgeS005G038082E2LogP6 : Rat := ((1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081 : Rat) / 110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481)
theorem q11EdgeS005G038082E2LogH6_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 6 0 = q11EdgeS005G038082E2LogH6 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082E2LogH5_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 5 1 = q11EdgeS005G038082E2LogH5 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111840090692442946681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21908262907237175426169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH6)) = q11EdgeS005G038082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 5 0 q11EdgeS005G038082E2LogH6 q11EdgeS005G038082E2LogH5 q11EdgeS005G038082E2LogH6_exact hBridge32
theorem q11EdgeS005G038082E2LogH4_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 4 2 = q11EdgeS005G038082E2LogH4 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH4 = N3.frac (26888605866204546245332) (240990891979608929687859) := by simp only [q11EdgeS005G038082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (240990891979608929687859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111840090692442946681 : Int) * (1 : Int) * (240990891979608929687859 : Int) = (111840090692442946681 : Int) * 21908262907237175426169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH5) = N3.frac (111840090692442946681) (240990891979608929687859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (240990891979608929687859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (240990891979608929687859 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 240990891979608929687859 + (111840090692442946681 : Int) * 9) * (240990891979608929687859 : Int) = (26888605866204546245332 : Int) * 9 * 240990891979608929687859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH5)) = N3.frac (26888605866204546245332) (240990891979608929687859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240990891979608929687859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (240990891979608929687859 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26888605866204546245332 : Int) * 240990891979608929687859 = (26888605866204546245332 : Int) * 240990891979608929687859 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH5)) = q11EdgeS005G038082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 4 1 q11EdgeS005G038082E2LogH5 q11EdgeS005G038082E2LogH4 q11EdgeS005G038082E2LogH5_exact hBridge32
theorem q11EdgeS005G038082E2LogH3_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 3 3 = q11EdgeS005G038082E2LogH3 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH3 = N3.frac (5300742388569554921374984149671122488218183815) (36957842738172070625082225269319522401291275197) := by simp only [q11EdgeS005G038082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E2LogH4 = N3.frac (26888605866204546245332) (240990891979608929687859) := by simp only [q11EdgeS005G038082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (240990891979608929687859 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5279691819738867232154603609902788914470182171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111840090692442946681 : Int) * (26888605866204546245332 : Int) * (5279691819738867232154603609902788914470182171 : Int) = (3007224118669669888625791395476224821143092 : Int) * 21908262907237175426169 * 240990891979608929687859 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH4) = N3.frac (3007224118669669888625791395476224821143092) (5279691819738867232154603609902788914470182171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5279691819738867232154603609902788914470182171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36957842738172070625082225269319522401291275197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5279691819738867232154603609902788914470182171 + (3007224118669669888625791395476224821143092 : Int) * 7) * (36957842738172070625082225269319522401291275197 : Int) = (5300742388569554921374984149671122488218183815 : Int) * 7 * 5279691819738867232154603609902788914470182171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH4)) = N3.frac (5300742388569554921374984149671122488218183815) (36957842738172070625082225269319522401291275197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36957842738172070625082225269319522401291275197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36957842738172070625082225269319522401291275197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5300742388569554921374984149671122488218183815 : Int) * 36957842738172070625082225269319522401291275197 = (5300742388569554921374984149671122488218183815 : Int) * 36957842738172070625082225269319522401291275197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH4)) = q11EdgeS005G038082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 3 2 q11EdgeS005G038082E2LogH4 q11EdgeS005G038082E2LogH3 q11EdgeS005G038082E2LogH4_exact hBridge32
theorem q11EdgeS005G038082E2LogH2_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 2 4 = q11EdgeS005G038082E2LogH2 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH2 = N3.frac (812646312739574458324608592694054776285289365878826154390273445270368) (4048410675960999899802930312137040103770414659136610090548749672151465) := by simp only [q11EdgeS005G038082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E2LogH3 = N3.frac (5300742388569554921374984149671122488218183815) (36957842738172070625082225269319522401291275197) := by simp only [q11EdgeS005G038082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36957842738172070625082225269319522401291275197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (809682135192199979960586062427408020754082931827322018109749934430293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111840090692442946681 : Int) * (5300742388569554921374984149671122488218183815 : Int) * (809682135192199979960586062427408020754082931827322018109749934430293 : Int) = (592835509474895672804506053329351106241286810300827256104702168015 : Int) * 21908262907237175426169 * 36957842738172070625082225269319522401291275197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH3) = N3.frac (592835509474895672804506053329351106241286810300827256104702168015) (809682135192199979960586062427408020754082931827322018109749934430293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (809682135192199979960586062427408020754082931827322018109749934430293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4048410675960999899802930312137040103770414659136610090548749672151465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 809682135192199979960586062427408020754082931827322018109749934430293 + (592835509474895672804506053329351106241286810300827256104702168015 : Int) * 5) * (4048410675960999899802930312137040103770414659136610090548749672151465 : Int) = (812646312739574458324608592694054776285289365878826154390273445270368 : Int) * 5 * 809682135192199979960586062427408020754082931827322018109749934430293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH3)) = N3.frac (812646312739574458324608592694054776285289365878826154390273445270368) (4048410675960999899802930312137040103770414659136610090548749672151465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4048410675960999899802930312137040103770414659136610090548749672151465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4048410675960999899802930312137040103770414659136610090548749672151465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (812646312739574458324608592694054776285289365878826154390273445270368 : Int) * 4048410675960999899802930312137040103770414659136610090548749672151465 = (812646312739574458324608592694054776285289365878826154390273445270368 : Int) * 4048410675960999899802930312137040103770414659136610090548749672151465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH3)) = q11EdgeS005G038082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 2 3 q11EdgeS005G038082E2LogH3 q11EdgeS005G038082E2LogH2 q11EdgeS005G038082E2LogH3_exact hBridge32
theorem q11EdgeS005G038082E2LogH1_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 1 5 = q11EdgeS005G038082E2LogH1 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH1 = N3.frac (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803) (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585) := by simp only [q11EdgeS005G038082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E2LogH2 = N3.frac (812646312739574458324608592694054776285289365878826154390273445270368) (4048410675960999899802930312137040103770414659136610090548749672151465) := by simp only [q11EdgeS005G038082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4048410675960999899802930312137040103770414659136610090548749672151465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111840090692442946681 : Int) * (812646312739574458324608592694054776285289365878826154390273445270368 : Int) * (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) = (90886437317673361383565881905972832985720445956938853823250396774980420781479600653248608 : Int) * 21908262907237175426169 * 4048410675960999899802930312137040103770414659136610090548749672151465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH2) = N3.frac (90886437317673361383565881905972832985720445956938853823250396774980420781479600653248608) (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 + (90886437317673361383565881905972832985720445956938853823250396774980420781479600653248608 : Int) * 3) * (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) = (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803 : Int) * 3 * 88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH2)) = N3.frac (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803) (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803 : Int) * 88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 = (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803 : Int) * 88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH2)) = q11EdgeS005G038082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 1 4 q11EdgeS005G038082E2LogH2 q11EdgeS005G038082E2LogH1 q11EdgeS005G038082E2LogH2_exact hBridge32
theorem q11EdgeS005G038082E2LogH0_exact : hsum (q11EdgeS005G038082E2LogY ^ 2) 0 6 = q11EdgeS005G038082E2LogH0 := by
  have hBridge1 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge8 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082E2LogH0 = N3.frac (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708) (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865) := by simp only [q11EdgeS005G038082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082E2LogH1 = N3.frac (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803) (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585) := by simp only [q11EdgeS005G038082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (111840090692442946681 : Int) * (29655434919124124765004043975958297467019359446128150711491801758588392730038605514817477803 : Int) * (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) = (3316666530878681575394213000509620702552087811032146196056895897953334014973707805243293196628873607789630021843 : Int) * 21908262907237175426169 * 88693645445419354210861434282156973902100917000513635573005654085440236927771377742492687585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH1) = N3.frac (3316666530878681575394213000509620702552087811032146196056895897953334014973707805243293196628873607789630021843) (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 + (3316666530878681575394213000509620702552087811032146196056895897953334014973707805243293196628873607789630021843 : Int) * 1) * (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) = (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708 : Int) * 1 * 1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH1)) = N3.frac (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708) (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708 : Int) * 1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 = (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708 : Int) * 1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082E2LogY ^ 2) * q11EdgeS005G038082E2LogH1)) = q11EdgeS005G038082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 0 5 q11EdgeS005G038082E2LogH1 q11EdgeS005G038082E2LogH0 q11EdgeS005G038082E2LogH1_exact hBridge32
theorem q11EdgeS005G038082E2LogP0_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082E2LogP0 := by
  have hBridge1 : q11EdgeS005G038082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082E2LogP1_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082E2LogP1 := by
  have hBridge1 : q11EdgeS005G038082E2LogP1 = N3.frac (111840090692442946681) (21908262907237175426169) := by simp only [q11EdgeS005G038082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge10 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (111840090692442946681 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 1 * 21908262907237175426169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogP0 * (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111840090692442946681 : Int) * 21908262907237175426169 = (111840090692442946681 : Int) * 21908262907237175426169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E2LogP0 * (q11EdgeS005G038082E2LogY ^ 2)) = q11EdgeS005G038082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 0 q11EdgeS005G038082E2LogP0 q11EdgeS005G038082E2LogP1 q11EdgeS005G038082E2LogP0_exact hBridge19
theorem q11EdgeS005G038082E2LogP2_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082E2LogP2 := by
  have hBridge1 : q11EdgeS005G038082E2LogP2 = N3.frac (12508205886093863432813716988266208915761) (479971983612624293832236691809344446770016561) := by simp only [q11EdgeS005G038082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E2LogP1 = N3.frac (111840090692442946681) (21908262907237175426169) := by simp only [q11EdgeS005G038082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge10 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge9.trans hBridge8
  have hInt11 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (479971983612624293832236691809344446770016561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (111840090692442946681 : Int) * (111840090692442946681 : Int) * (479971983612624293832236691809344446770016561 : Int) = (12508205886093863432813716988266208915761 : Int) * 21908262907237175426169 * 21908262907237175426169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogP1 * (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (12508205886093863432813716988266208915761) (479971983612624293832236691809344446770016561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479971983612624293832236691809344446770016561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (479971983612624293832236691809344446770016561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12508205886093863432813716988266208915761 : Int) * 479971983612624293832236691809344446770016561 = (12508205886093863432813716988266208915761 : Int) * 479971983612624293832236691809344446770016561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E2LogP1 * (q11EdgeS005G038082E2LogY ^ 2)) = q11EdgeS005G038082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 1 q11EdgeS005G038082E2LogP1 q11EdgeS005G038082E2LogP2 q11EdgeS005G038082E2LogP1_exact hBridge19
theorem q11EdgeS005G038082E2LogP3_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082E2LogP3 := by
  have hBridge1 : q11EdgeS005G038082E2LogP3 = N3.frac (1398918880700486376233058497571346007408955061380300943539241) (10515352405093506233254364447109195074728349763991195040386362784809) := by simp only [q11EdgeS005G038082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E2LogP2 = N3.frac (12508205886093863432813716988266208915761) (479971983612624293832236691809344446770016561) := by simp only [q11EdgeS005G038082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge10 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge9.trans hBridge8
  have hInt11 : (479971983612624293832236691809344446770016561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10515352405093506233254364447109195074728349763991195040386362784809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12508205886093863432813716988266208915761 : Int) * (111840090692442946681 : Int) * (10515352405093506233254364447109195074728349763991195040386362784809 : Int) = (1398918880700486376233058497571346007408955061380300943539241 : Int) * 479971983612624293832236691809344446770016561 * 21908262907237175426169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogP2 * (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (1398918880700486376233058497571346007408955061380300943539241) (10515352405093506233254364447109195074728349763991195040386362784809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10515352405093506233254364447109195074728349763991195040386362784809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10515352405093506233254364447109195074728349763991195040386362784809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1398918880700486376233058497571346007408955061380300943539241 : Int) * 10515352405093506233254364447109195074728349763991195040386362784809 = (1398918880700486376233058497571346007408955061380300943539241 : Int) * 10515352405093506233254364447109195074728349763991195040386362784809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E2LogP2 * (q11EdgeS005G038082E2LogY ^ 2)) = q11EdgeS005G038082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 2 q11EdgeS005G038082E2LogP2 q11EdgeS005G038082E2LogP3 q11EdgeS005G038082E2LogP2_exact hBridge19
theorem q11EdgeS005G038082E2LogP4_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082E2LogP4 := by
  have hBridge1 : q11EdgeS005G038082E2LogP4 = N3.frac (156455214488913171281610211092358749753107712272409682281798440482566647194209121) (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721) := by simp only [q11EdgeS005G038082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E2LogP3 = N3.frac (1398918880700486376233058497571346007408955061380300943539241) (10515352405093506233254364447109195074728349763991195040386362784809) := by simp only [q11EdgeS005G038082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge10 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge9.trans hBridge8
  have hInt11 : (10515352405093506233254364447109195074728349763991195040386362784809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1398918880700486376233058497571346007408955061380300943539241 : Int) * (111840090692442946681 : Int) * (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 : Int) = (156455214488913171281610211092358749753107712272409682281798440482566647194209121 : Int) * 10515352405093506233254364447109195074728349763991195040386362784809 * 21908262907237175426169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogP3 * (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (156455214488913171281610211092358749753107712272409682281798440482566647194209121) (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (156455214488913171281610211092358749753107712272409682281798440482566647194209121 : Int) * 230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 = (156455214488913171281610211092358749753107712272409682281798440482566647194209121 : Int) * 230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E2LogP3 * (q11EdgeS005G038082E2LogY ^ 2)) = q11EdgeS005G038082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 3 q11EdgeS005G038082E2LogP3 q11EdgeS005G038082E2LogP4 q11EdgeS005G038082E2LogP3_exact hBridge19
theorem q11EdgeS005G038082E2LogP5_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082E2LogP5 := by
  have hBridge1 : q11EdgeS005G038082E2LogP5 = N3.frac (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401) (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849) := by simp only [q11EdgeS005G038082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E2LogP4 = N3.frac (156455214488913171281610211092358749753107712272409682281798440482566647194209121) (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721) := by simp only [q11EdgeS005G038082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge10 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge9.trans hBridge8
  have hInt11 : (230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (156455214488913171281610211092358749753107712272409682281798440482566647194209121 : Int) * (111840090692442946681 : Int) * (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 : Int) = (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401 : Int) * 230373105053037283664575153979628503641820563637697754735079621001143472539665916214266721 * 21908262907237175426169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogP4 * (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401) (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401 : Int) * 5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 = (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401 : Int) * 5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E2LogP4 * (q11EdgeS005G038082E2LogY ^ 2)) = q11EdgeS005G038082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 4 q11EdgeS005G038082E2LogP4 q11EdgeS005G038082E2LogP5 q11EdgeS005G038082E2LogP4_exact hBridge19
theorem q11EdgeS005G038082E2LogP6_exact : (q11EdgeS005G038082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082E2LogP6 := by
  have hBridge1 : q11EdgeS005G038082E2LogP6 = N3.frac (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081) (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481) := by simp only [q11EdgeS005G038082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082E2LogP5 = N3.frac (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401) (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849) := by simp only [q11EdgeS005G038082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge10 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge9.trans hBridge8
  have hInt11 : (5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17497965377745662822631623080879040719926368842055388906361809921073405193057444364589574624566877401 : Int) * (111840090692442946681 : Int) * (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 : Int) = (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081 : Int) * 5047074552258509828765478800946700334169459054989155267651527222364276690831029083905097280323820503671009221849 * 21908262907237175426169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082E2LogP5 * (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081) (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081 : Int) * 110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 = (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081 : Int) * 110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082E2LogP5 * (q11EdgeS005G038082E2LogY ^ 2)) = q11EdgeS005G038082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2LogY ^ 2) 5 q11EdgeS005G038082E2LogP5 q11EdgeS005G038082E2LogP6 q11EdgeS005G038082E2LogP5_exact hBridge19
def q11EdgeS005G038082E2LogPositive : QI := ⟨((420408116431 : Rat) / 274877906944), ((1681632465725 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082E2LogPositive_exact : logPos q11EdgeS005G038082E2LogArgument q11EdgeS005G038082E2LogK = q11EdgeS005G038082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082E2LogArgument q11EdgeS005G038082E2LogK q11EdgeS005G038082E2LogDown q11EdgeS005G038082E2LogUp q11EdgeS005G038082E2LogY q11EdgeS005G038082E2LogH0 q11EdgeS005G038082E2LogP6 q11EdgeS005G038082E2LogPositive
    q11EdgeS005G038082E2LogDown_exact q11EdgeS005G038082E2LogUp_exact q11EdgeS005G038082E2LogY_exact q11EdgeS005G038082E2LogH0_exact q11EdgeS005G038082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2LogDown = N3.frac (79294924277) (68719476736) := by simp only [q11EdgeS005G038082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082E2LogUp = N3.frac (1268718788433) (1099511627776) := by simp only [q11EdgeS005G038082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082E2LogY = N3.frac (10575447541) (148014401013) := by simp only [q11EdgeS005G038082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082E2LogH0 = N3.frac (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708) (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865) := by simp only [q11EdgeS005G038082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082E2LogP6 = N3.frac (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081) (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481) := by simp only [q11EdgeS005G038082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (79294924277 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (148014401013 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 148014401013 ≤ (10575447541 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10575447541 : Int) * (1946440369150404965650103551364989249357793823981856924241894876508199859984919905108705746121299767521128180433708 : Int) * (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) = (20584478015634782453138577068678242750612316525013915638087770460949140875614065507563815520511069914155186681313461582112028 : Int) * 148014401013 * 1943123702619526284074709338364479628655241736170824778045837980610246525969946197303462452924670893913338550411865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0) = N3.frac (20584478015634782453138577068678242750612316525013915638087770460949140875614065507563815520511069914155186681313461582112028) (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (20584478015634782453138577068678242750612316525013915638087770460949140875614065507563815520511069914155186681313461582112028 : Int) * (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) = (41168956031269564906277154137356485501224633050027831276175540921898281751228131015127631041022139828310373362626923164224056 : Int) * 1 * 287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) = N3.frac (41168956031269564906277154137356485501224633050027831276175540921898281751228131015127631041022139828310373362626923164224056) (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16366342516060664407409860277759560193815972199646068448128968944563501870205289245416099899362921873082019211437842744791559530813907379828045253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10575447541 : Int) * (1956974034780301634281098788082102134327844428507072954617805765072352182270500683289075298592898525754238970899306856081 : Int) * (16366342516060664407409860277759560193815972199646068448128968944563501870205289245416099899362921873082019211437842744791559530813907379828045253 : Int) = (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * 148014401013 * 110572636203305786014476287746969759064899133239085159801584859753902586096366093635465515832488962795313833652569812496205365641166481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) = N3.frac (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821) (16366342516060664407409860277759560193815972199646068448128968944563501870205289245416099899362921873082019211437842744791559530813907379828045253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (148014401013 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (10575447541 : Int) * (10575447541 : Int) * (21908262907237175426169 : Int) = (111840090692442946681 : Int) * 148014401013 * 148014401013 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) = N3.frac (111840090692442946681) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082E2LogY ^ 2) = (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogY) := pow_two q11EdgeS005G038082E2LogY
  have hBridge38 : (q11EdgeS005G038082E2LogY ^ 2) = N3.frac (111840090692442946681) (21908262907237175426169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 21908262907237175426169 - (111840090692442946681 : Int) * 1) * (21908262907237175426169 : Int) = (21796422816544732479488 : Int) * 1 * 21908262907237175426169 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2)) = N3.frac (21796422816544732479488) (21908262907237175426169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16366342516060664407409860277759560193815972199646068448128968944563501870205289245416099899362921873082019211437842744791559530813907379828045253 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (21908262907237175426169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16282793526391786967743785884971328543401338437472572885236185622259513020686742001169293028114816745615270214025913960733231579927744599667245056 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (21796422816544732479488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * 21908262907237175426169 * (16282793526391786967743785884971328543401338437472572885236185622259513020686742001169293028114816745615270214025913960733231579927744599667245056 : Int) = (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * 16366342516060664407409860277759560193815972199646068448128968944563501870205289245416099899362921873082019211437842744791559530813907379828045253 * (21796422816544732479488 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))) = N3.frac (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821) (16282793526391786967743785884971328543401338437472572885236185622259513020686742001169293028114816745615270214025913960733231579927744599667245056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16282793526391786967743785884971328543401338437472572885236185622259513020686742001169293028114816745615270214025913960733231579927744599667245056 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * (8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 : Int) = (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * 1 * 16282793526391786967743785884971328543401338437472572885236185622259513020686742001169293028114816745615270214025913960733231579927744599667245056 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2)))) = N3.frac (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821) (8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G038082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G038082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G038082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G038082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1268718788433 : Int) * 68719476736 - (79294924277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082E2LogUp - q11EdgeS005G038082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1268718788432 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (79294924277 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1268718788432 : Int) = (1 : Int) * 1099511627776 * (79294924277 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082E2LogUp - q11EdgeS005G038082E2LogDown) / q11EdgeS005G038082E2LogDown) = N3.frac (1) (1268718788432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1044812584610139663763559594285660248201585883071156760135988577428318752160732611741696302637367407843646505399996145813715693045363611811981557760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((41168956031269564906277154137356485501224633050027831276175540921898281751228131015127631041022139828310373362626923164224056 : Int) * 8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 - (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * 287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245) * (1044812584610139663763559594285660248201585883071156760135988577428318752160732611741696302637367407843646505399996145813715693045363611811981557760 : Int) = (149555995428879147606951728200850001806812636516068252488202936646658325722248213788282865081313414106648332519487314234070279348328604004358185193 : Int) * 287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 * 8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) = N3.frac (149555995428879147606951728200850001806812636516068252488202936646658325722248213788282865081313414106648332519487314234070279348328604004358185193) (1044812584610139663763559594285660248201585883071156760135988577428318752160732611741696302637367407843646505399996145813715693045363611811981557760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1044812584610139663763559594285660248201585883071156760135988577428318752160732611741696302637367407843646505399996145813715693045363611811981557760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (99641092740072218300205192020956063099058712298503566754912240736801028457711468862695341361748448166241312541961302358028001122032509976576000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((149555995428879147606951728200850001806812636516068252488202936646658325722248213788282865081313414106648332519487314234070279348328604004358185193 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1044812584610139663763559594285660248201585883071156760135988577428318752160732611741696302637367407843646505399996145813715693045363611811981557760) * (99641092740072218300205192020956063099058712298503566754912240736801028457711468862695341361748448166241312541961302358028001122032509976576000000000000000000000 : Int) = (152394656171895444320609193798665091730888110618970908919654163658606974229380117277846884294372778298336637253938223423471943063463627736859039726864587056698009 : Int) * 1044812584610139663763559594285660248201585883071156760135988577428318752160732611741696302637367407843646505399996145813715693045363611811981557760 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogK : Rat) * L2.lo)) = N3.frac (152394656171895444320609193798665091730888110618970908919654163658606974229380117277846884294372778298336637253938223423471943063463627736859039726864587056698009) (99641092740072218300205192020956063099058712298503566754912240736801028457711468862695341361748448166241312541961302358028001122032509976576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((41168956031269564906277154137356485501224633050027831276175540921898281751228131015127631041022139828310373362626923164224056 : Int) * 8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 + (20695876243918189393496327481200947122588254049285674979020478573050030573078550247928271158668109474250191695123445249746252346821 : Int) * 287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245) * (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 : Int) = (448667986286653378645563001608382997592598434277489150420226759909708822935245889888389865727631147088737172002757115349816083097828116627381607749 : Int) * 287610290937391921975127783660095993310846276262042805768633381357671147751705735233709110760580872372738073070293902423219245 * 8141396763195893483871892942485664271700669218736286442618092811129756510343371000584646514057408372807635107012956980366615789963872299833622528 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) = N3.frac (448667986286653378645563001608382997592598434277489150420226759909708822935245889888389865727631147088737172002757115349816083097828116627381607749) (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1268718788432 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((448667986286653378645563001608382997592598434277489150420226759909708822935245889888389865727631147088737172002757115349816083097828116627381607749 : Int) * 1268718788432 + (1 : Int) * 3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280) * (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 : Int) = (448667986289123932232701288585218512705080585220470589457484469863565543966336077205022585849719978183725045068365235241438024337860000244007230789 : Int) * 3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 * 1268718788432 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogUp - q11EdgeS005G038082E2LogDown) / q11EdgeS005G038082E2LogDown)) = N3.frac (448667986289123932232701288585218512705080585220470589457484469863565543966336077205022585849719978183725045068365235241438024337860000244007230789) (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (298923278220216654900615576062868189297176136895510700264736722210403085373134406588086024085245344498723937625883907074084003366097529929728000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((448667986289123932232701288585218512705080585220470589457484469863565543966336077205022585849719978183725045068365235241438024337860000244007230789 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280) * (298923278220216654900615576062868189297176136895510700264736722210403085373134406588086024085245344498723937625883907074084003366097529929728000000000000000000000 : Int) = (457183968515923463071434799136085582930703733220092867586340303859390402378730959219628442716067413601200996177796677963352637330694892181392297991502286796359733 : Int) * 3134437753830418991290678782856980744604757649213470280407965732284956256482197835225088907912102223530939516199988437441147079136090835435944673280 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogUp - q11EdgeS005G038082E2LogDown) / q11EdgeS005G038082E2LogDown)) + ((q11EdgeS005G038082E2LogK : Rat) * L2.hi)) = N3.frac (457183968515923463071434799136085582930703733220092867586340303859390402378730959219628442716067413601200996177796677963352637330694892181392297991502286796359733) (298923278220216654900615576062868189297176136895510700264736722210403085373134406588086024085245344498723937625883907074084003366097529929728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (99641092740072218300205192020956063099058712298503566754912240736801028457711468862695341361748448166241312541961302358028001122032509976576000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1681632465724 : Int) * 99641092740072218300205192020956063099058712298503566754912240736801028457711468862695341361748448166241312541961302358028001122032509976576000000000000000000000 ≤ (152394656171895444320609193798665091730888110618970908919654163658606974229380117277846884294372778298336637253938223423471943063463627736859039726864587056698009 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (152394656171895444320609193798665091730888110618970908919654163658606974229380117277846884294372778298336637253938223423471943063463627736859039726864587056698009 : Int) * 1099511627776 < ((1681632465724 : Int)+1) * 99641092740072218300205192020956063099058712298503566754912240736801028457711468862695341361748448166241312541961302358028001122032509976576000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogK : Rat) * L2.lo))) = N3.frac (1681632465724) 1099511627776 := root129_rdn_cert (1681632465724 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (298923278220216654900615576062868189297176136895510700264736722210403085373134406588086024085245344498723937625883907074084003366097529929728000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1681632465725 : Int)-1) * 298923278220216654900615576062868189297176136895510700264736722210403085373134406588086024085245344498723937625883907074084003366097529929728000000000000000000000 < (457183968515923463071434799136085582930703733220092867586340303859390402378730959219628442716067413601200996177796677963352637330694892181392297991502286796359733 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (457183968515923463071434799136085582930703733220092867586340303859390402378730959219628442716067413601200996177796677963352637330694892181392297991502286796359733 : Int) * 1099511627776 ≤ (1681632465725 : Int) * 298923278220216654900615576062868189297176136895510700264736722210403085373134406588086024085245344498723937625883907074084003366097529929728000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogUp - q11EdgeS005G038082E2LogDown) / q11EdgeS005G038082E2LogDown)) + ((q11EdgeS005G038082E2LogK : Rat) * L2.hi))) = N3.frac (1681632465725) 1099511627776 := root129_rup_cert (1681632465725 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082E2LogPositive.lo = N3.frac (420408116431) (274877906944) := by simp only [q11EdgeS005G038082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082E2LogPositive.hi = N3.frac (1681632465725) (1099511627776) := by simp only [q11EdgeS005G038082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1681632465724 : Int) * 274877906944 = (420408116431 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogK : Rat) * L2.lo))) = q11EdgeS005G038082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1681632465725 : Int) * 1099511627776 = (1681632465725 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082E2LogY * q11EdgeS005G038082E2LogP6) / ((1 : Rat) - (q11EdgeS005G038082E2LogY ^ 2))))) + ((q11EdgeS005G038082E2LogUp - q11EdgeS005G038082E2LogDown) / q11EdgeS005G038082E2LogDown)) + ((q11EdgeS005G038082E2LogK : Rat) * L2.hi))) = q11EdgeS005G038082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082E2LogValue : QI := ⟨((420408116431 : Rat) / 274877906944), ((1681632465725 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082E2LogValue_exact : logI q11EdgeS005G038082E2LogArgument = q11EdgeS005G038082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082E2LogArgument q11EdgeS005G038082E2LogK q11EdgeS005G038082E2LogPositive q11EdgeS005G038082E2LogValue q11EdgeS005G038082E2LogK_exact q11EdgeS005G038082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2LogArgument = N3.frac (3929283416785373348078144607289191219688301414321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (3929283416785373348078144607289191219688301414321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082E2LogPositive.lo = N3.frac (420408116431) (274877906944) := by simp only [q11EdgeS005G038082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082E2LogPositive.hi = N3.frac (1681632465725) (1099511627776) := by simp only [q11EdgeS005G038082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082E2LogValue.lo = N3.frac (420408116431) (274877906944) := by simp only [q11EdgeS005G038082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082E2LogValue.hi = N3.frac (1681632465725) (1099511627776) := by simp only [q11EdgeS005G038082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (420408116431 : Int) * 274877906944 = (420408116431 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082E2LogPositive.lo = q11EdgeS005G038082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1681632465725 : Int) * 1099511627776 = (1681632465725 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082E2LogPositive.hi = q11EdgeS005G038082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082E2AtanMagnitude : Rat := ((1980717907272789231277639 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082E2AtanReduced : Rat := ((77717363531425000000000 : Rat) / 1980717907272789231277639)
def q11EdgeS005G038082E2AtanRatio : Rat := ((77717363531425000000000 : Rat) / 1980717907272789231277639)
def q11EdgeS005G038082E2AtanDown : Rat := ((43141501659 : Rat) / 1099511627776)
def q11EdgeS005G038082E2AtanUp : Rat := ((10785375415 : Rat) / 274877906944)
def q11EdgeS005G038082E2AtanIndex : Nat := 0
theorem q11EdgeS005G038082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082E2AtanArgument = q11EdgeS005G038082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082E2AtanArgument = N3.frac (-1980717907272789231277639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1980717907272789231277639 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082E2AtanArgument) = N3.frac (1980717907272789231277639) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1980717907272789231277639) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082E2AtanMagnitude = N3.frac (1980717907272789231277639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1980717907272789231277639 : Int) * 77717363531425000000000 = (1980717907272789231277639 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082E2AtanArgument) = q11EdgeS005G038082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082E2AtanMagnitude = q11EdgeS005G038082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G038082E2AtanMagnitude = N3.frac (1980717907272789231277639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (1980717907272789231277639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (1980717907272789231277639 : Int) = (77717363531425000000000 : Int) * 1 * (1980717907272789231277639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082E2AtanMagnitude) = N3.frac (77717363531425000000000) (1980717907272789231277639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082E2AtanReduced = N3.frac (77717363531425000000000) (1980717907272789231277639) := by simp only [q11EdgeS005G038082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 1980717907272789231277639 = (77717363531425000000000 : Int) * 1980717907272789231277639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082E2AtanMagnitude) = q11EdgeS005G038082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082E2AtanIndex_exact : atIdx q11EdgeS005G038082E2AtanReduced = q11EdgeS005G038082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G038082E2AtanReduced = N3.frac (77717363531425000000000) (1980717907272789231277639) := by simp only [q11EdgeS005G038082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1980717907272789231277639 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 1980717907272789231277639 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082E2AtanIndex]
theorem q11EdgeS005G038082E2AtanRatio_exact : (q11EdgeS005G038082E2AtanReduced - (q11EdgeS005G038082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082E2AtanReduced * ((q11EdgeS005G038082E2AtanIndex : Rat) / 4)) = q11EdgeS005G038082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G038082E2AtanReduced = N3.frac (77717363531425000000000) (1980717907272789231277639) := by simp only [q11EdgeS005G038082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 1980717907272789231277639) * (1980717907272789231277639 : Int) = (77717363531425000000000 : Int) * 1980717907272789231277639 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082E2AtanReduced - ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (1980717907272789231277639) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1980717907272789231277639 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082E2AtanReduced * ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082E2AtanReduced * ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (1980717907272789231277639 : Int) = (77717363531425000000000 : Int) * 1980717907272789231277639 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082E2AtanReduced - ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082E2AtanReduced * ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (1980717907272789231277639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082E2AtanRatio = N3.frac (77717363531425000000000) (1980717907272789231277639) := by simp only [q11EdgeS005G038082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1980717907272789231277639 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 1980717907272789231277639 = (77717363531425000000000 : Int) * 1980717907272789231277639 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082E2AtanReduced - ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082E2AtanReduced * ((q11EdgeS005G038082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082E2AtanDown_exact : rdn q11EdgeS005G038082E2AtanRatio = q11EdgeS005G038082E2AtanDown := by
  have hBridge1 : q11EdgeS005G038082E2AtanRatio = N3.frac (77717363531425000000000) (1980717907272789231277639) := by simp only [q11EdgeS005G038082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1980717907272789231277639 : Nat) := by decide +kernel
  have hInt3 : (43141501659 : Int) * 1980717907272789231277639 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((43141501659 : Int)+1) * 1980717907272789231277639 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082E2AtanRatio) = N3.frac (43141501659) 1099511627776 := root129_rdn_cert (43141501659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43141501659 : Int) * 1099511627776 = (43141501659 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082E2AtanRatio) = q11EdgeS005G038082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082E2AtanUp_exact : rup q11EdgeS005G038082E2AtanRatio = q11EdgeS005G038082E2AtanUp := by
  have hBridge1 : q11EdgeS005G038082E2AtanRatio = N3.frac (77717363531425000000000) (1980717907272789231277639) := by simp only [q11EdgeS005G038082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1980717907272789231277639 : Nat) := by decide +kernel
  have hInt3 : ((43141501660 : Int)-1) * 1980717907272789231277639 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (43141501660 : Int) * 1980717907272789231277639 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082E2AtanRatio) = N3.frac (43141501660) 1099511627776 := root129_rup_cert (43141501660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082E2AtanUp = N3.frac (10785375415) (274877906944) := by simp only [q11EdgeS005G038082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43141501660 : Int) * 274877906944 = (10785375415 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082E2AtanRatio) = q11EdgeS005G038082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082E2AtanH0 : Rat := ((993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G038082E2AtanH1 : Rat := ((821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G038082E2AtanH2 : Rat := ((135897795699203088616332258258987980722939795556963097521661218475786310277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G038082E2AtanH3 : Rat := ((16057291919697164110465538102002977323676479711895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G038082E2AtanH4 : Rat := ((13281433313272379423997407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082E2AtanP1 : Rat := ((1861189165393499752281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082E2AtanP2 : Rat := ((3464025109378152175906004525775208364702961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082E2AtanP3 : Rat := ((6447206002225649739952896492986314951635528827619339257647204041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082E2AtanP4 : Rat := ((11999469958402319145865768070448364719860093870401894060258763902502488990025762167521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082E2AtanP5 : Rat := ((22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082E2AtanP6 : Rat := ((41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082E2AtanH6_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 6 0 = q11EdgeS005G038082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082E2AtanH5_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 5 1 = q11EdgeS005G038082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1861189165393499752281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH6)) = q11EdgeS005G038082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E2AtanDown ^ 2) 5 0 q11EdgeS005G038082E2AtanH6 q11EdgeS005G038082E2AtanH5 q11EdgeS005G038082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4362a1134a7a5776 : q11EdgeS005G038082E2AtanH4 = N3.frac (13281433313272379423997407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanH4_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 4 2 = q11EdgeS005G038082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH4 = N3.frac (13281433313272379423997407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4362a1134a7a5776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1861189165393499752281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1861189165393499752281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH5) = N3.frac (-1861189165393499752281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1861189165393499752281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281433313272379423997407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH5)) = N3.frac (13281433313272379423997407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281433313272379423997407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281433313272379423997407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH5)) = q11EdgeS005G038082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E2AtanDown ^ 2) 4 1 q11EdgeS005G038082E2AtanH5 q11EdgeS005G038082E2AtanH4 q11EdgeS005G038082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e01098836da45ecb : q11EdgeS005G038082E2AtanH3 = N3.frac (16057291919697164110465538102002977323676479711895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanH3_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 3 3 = q11EdgeS005G038082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH3 = N3.frac (16057291919697164110465538102002977323676479711895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e01098836da45ecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E2AtanH4 = N3.frac (13281433313272379423997407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4362a1134a7a5776
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1861189165393499752281 : Int) * (13281433313272379423997407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2746584420395427110713579696590841791254037263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH4) = N3.frac (-2746584420395427110713579696590841791254037263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2746584420395427110713579696590841791254037263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16057291919697164110465538102002977323676479711895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH4)) = N3.frac (16057291919697164110465538102002977323676479711895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16057291919697164110465538102002977323676479711895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16057291919697164110465538102002977323676479711895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH4)) = q11EdgeS005G038082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E2AtanDown ^ 2) 3 2 q11EdgeS005G038082E2AtanH4 q11EdgeS005G038082E2AtanH3 q11EdgeS005G038082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3273b00404580b65 : q11EdgeS005G038082E2AtanH2 = N3.frac (135897795699203088616332258258987980722939795556963097521661218475786310277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanH2_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 2 4 = q11EdgeS005G038082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH2 = N3.frac (135897795699203088616332258258987980722939795556963097521661218475786310277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3273b00404580b65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E2AtanH3 = N3.frac (16057291919697164110465538102002977323676479711895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e01098836da45ecb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1861189165393499752281 : Int) * (16057291919697164110465538102002977323676479711895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-29885657746500952316329859643348999155292900491912450740491804749082495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH3) = N3.frac (-29885657746500952316329859643348999155292900491912450740491804749082495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-29885657746500952316329859643348999155292900491912450740491804749082495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135897795699203088616332258258987980722939795556963097521661218475786310277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH3)) = N3.frac (135897795699203088616332258258987980722939795556963097521661218475786310277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135897795699203088616332258258987980722939795556963097521661218475786310277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135897795699203088616332258258987980722939795556963097521661218475786310277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH3)) = q11EdgeS005G038082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E2AtanDown ^ 2) 2 3 q11EdgeS005G038082E2AtanH3 q11EdgeS005G038082E2AtanH2 q11EdgeS005G038082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5530cd17aef72ef8 : q11EdgeS005G038082E2AtanH1 = N3.frac (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanH1_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 1 5 = q11EdgeS005G038082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH1 = N3.frac (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5530cd17aef72ef8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E2AtanH2 = N3.frac (135897795699203088616332258258987980722939795556963097521661218475786310277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3273b00404580b65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1861189165393499752281 : Int) * (135897795699203088616332258258987980722939795556963097521661218475786310277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-252931504956216136610422803671247028262465501194168070257895975927263430044707082195690504491837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH2) = N3.frac (-252931504956216136610422803671247028262465501194168070257895975927263430044707082195690504491837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-252931504956216136610422803671247028262465501194168070257895975927263430044707082195690504491837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH2)) = N3.frac (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH2)) = q11EdgeS005G038082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E2AtanDown ^ 2) 1 4 q11EdgeS005G038082E2AtanH2 q11EdgeS005G038082E2AtanH1 q11EdgeS005G038082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_10043653c63d2a55 : q11EdgeS005G038082E2AtanH0 = N3.frac (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanH0_exact : hsum (-q11EdgeS005G038082E2AtanDown ^ 2) 0 6 = q11EdgeS005G038082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge8 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (-1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082E2AtanH0 = N3.frac (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10043653c63d2a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082E2AtanH1 = N3.frac (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5530cd17aef72ef8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1861189165393499752281 : Int) * (821596214314681733312252088464263823037253844603728812218837331083772804135412490512253331957106249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-509715324136933816424005932346012073190442319672414397595367268575883502040598899944413582856679781437610084966365701323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH1) = N3.frac (-509715324136933816424005932346012073190442319672414397595367268575883502040598899944413582856679781437610084966365701323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-509715324136933816424005932346012073190442319672414397595367268575883502040598899944413582856679781437610084966365701323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH1)) = N3.frac (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082E2AtanDown ^ 2)) * q11EdgeS005G038082E2AtanH1)) = q11EdgeS005G038082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082E2AtanDown ^ 2) 0 5 q11EdgeS005G038082E2AtanH1 q11EdgeS005G038082E2AtanH0 q11EdgeS005G038082E2AtanH1_exact hBridge33
theorem q11EdgeS005G038082E2AtanP0_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62db7f326eec9c2c : q11EdgeS005G038082E2AtanP1 = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanP1_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP1 = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62db7f326eec9c2c
  have hBridge2 : q11EdgeS005G038082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge10 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1861189165393499752281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E2AtanP0 * (q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1861189165393499752281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1861189165393499752281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E2AtanP0 * (q11EdgeS005G038082E2AtanDown ^ 2)) = q11EdgeS005G038082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2AtanDown ^ 2) 0 q11EdgeS005G038082E2AtanP0 q11EdgeS005G038082E2AtanP1 q11EdgeS005G038082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f2e49e6b1310bfe : q11EdgeS005G038082E2AtanP2 = N3.frac (3464025109378152175906004525775208364702961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanP2_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP2 = N3.frac (3464025109378152175906004525775208364702961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f2e49e6b1310bfe
  have hBridge2 : q11EdgeS005G038082E2AtanP1 = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62db7f326eec9c2c
  have hBridge3 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge10 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1861189165393499752281 : Int) * (1861189165393499752281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3464025109378152175906004525775208364702961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E2AtanP1 * (q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (3464025109378152175906004525775208364702961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3464025109378152175906004525775208364702961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3464025109378152175906004525775208364702961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E2AtanP1 * (q11EdgeS005G038082E2AtanDown ^ 2)) = q11EdgeS005G038082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2AtanDown ^ 2) 1 q11EdgeS005G038082E2AtanP1 q11EdgeS005G038082E2AtanP2 q11EdgeS005G038082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f34afb77433de17c : q11EdgeS005G038082E2AtanP3 = N3.frac (6447206002225649739952896492986314951635528827619339257647204041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanP3_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP3 = N3.frac (6447206002225649739952896492986314951635528827619339257647204041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f34afb77433de17c
  have hBridge2 : q11EdgeS005G038082E2AtanP2 = N3.frac (3464025109378152175906004525775208364702961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f2e49e6b1310bfe
  have hBridge3 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge10 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3464025109378152175906004525775208364702961 : Int) * (1861189165393499752281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6447206002225649739952896492986314951635528827619339257647204041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E2AtanP2 * (q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (6447206002225649739952896492986314951635528827619339257647204041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6447206002225649739952896492986314951635528827619339257647204041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6447206002225649739952896492986314951635528827619339257647204041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E2AtanP2 * (q11EdgeS005G038082E2AtanDown ^ 2)) = q11EdgeS005G038082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2AtanDown ^ 2) 2 q11EdgeS005G038082E2AtanP2 q11EdgeS005G038082E2AtanP3 q11EdgeS005G038082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b27557d1426d89b : q11EdgeS005G038082E2AtanP4 = N3.frac (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanP4_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP4 = N3.frac (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b27557d1426d89b
  have hBridge2 : q11EdgeS005G038082E2AtanP3 = N3.frac (6447206002225649739952896492986314951635528827619339257647204041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f34afb77433de17c
  have hBridge3 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge10 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6447206002225649739952896492986314951635528827619339257647204041 : Int) * (1861189165393499752281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E2AtanP3 * (q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E2AtanP3 * (q11EdgeS005G038082E2AtanDown ^ 2)) = q11EdgeS005G038082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2AtanDown ^ 2) 3 q11EdgeS005G038082E2AtanP3 q11EdgeS005G038082E2AtanP4 q11EdgeS005G038082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eac9ae8a9eefc5ba : q11EdgeS005G038082E2AtanP5 = N3.frac (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanP5_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP5 = N3.frac (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eac9ae8a9eefc5ba
  have hBridge2 : q11EdgeS005G038082E2AtanP4 = N3.frac (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b27557d1426d89b
  have hBridge3 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge10 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11999469958402319145865768070448364719860093870401894060258763902502488990025762167521 : Int) * (1861189165393499752281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E2AtanP4 * (q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E2AtanP4 * (q11EdgeS005G038082E2AtanDown ^ 2)) = q11EdgeS005G038082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2AtanDown ^ 2) 4 q11EdgeS005G038082E2AtanP4 q11EdgeS005G038082E2AtanP5 q11EdgeS005G038082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_864f3ddb4bd57651 : q11EdgeS005G038082E2AtanP6 = N3.frac (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanP6_exact : (q11EdgeS005G038082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G038082E2AtanP6 = N3.frac (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_864f3ddb4bd57651
  have hBridge2 : q11EdgeS005G038082E2AtanP5 = N3.frac (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eac9ae8a9eefc5ba
  have hBridge3 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43141501659 : Int) * (43141501659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1861189165393499752281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082E2AtanDown ^ 2) = (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanDown) := pow_two q11EdgeS005G038082E2AtanDown
  have hBridge10 : (q11EdgeS005G038082E2AtanDown ^ 2) = N3.frac (1861189165393499752281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22333283477043185561292036035555536349571097901341406319412020302255777776161735870618067402692735123865401 : Int) * (1861189165393499752281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082E2AtanP5 * (q11EdgeS005G038082E2AtanDown ^ 2)) = N3.frac (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082E2AtanP5 * (q11EdgeS005G038082E2AtanDown ^ 2)) = q11EdgeS005G038082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082E2AtanDown ^ 2) 5 q11EdgeS005G038082E2AtanP5 q11EdgeS005G038082E2AtanP6 q11EdgeS005G038082E2AtanP5_exact hBridge19
def q11EdgeS005G038082E2AtanSeries : QI := ⟨((673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Rat) / (5005 * 2 ^ 520)), ((673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G038082E2AtanShifted : QI := ⟨((673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Rat) / (5005 * 2 ^ 520)), ((673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G038082E2AtanPositive : QI := ⟨((501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G038082E2AtanValue : QI := ⟨((-841994721721 : Rat) / 549755813888), ((-105249340215 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8eb3a95d50a1eaf6 : q11EdgeS005G038082E2AtanSeries.lo = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58d74ddf3853b510 : q11EdgeS005G038082E2AtanSeries.hi = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanSeries_exact : atser q11EdgeS005G038082E2AtanRatio = q11EdgeS005G038082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082E2AtanRatio q11EdgeS005G038082E2AtanDown q11EdgeS005G038082E2AtanUp q11EdgeS005G038082E2AtanH0 q11EdgeS005G038082E2AtanP6 q11EdgeS005G038082E2AtanSeries
    q11EdgeS005G038082E2AtanDown_exact q11EdgeS005G038082E2AtanUp_exact q11EdgeS005G038082E2AtanH0_exact q11EdgeS005G038082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2AtanDown = N3.frac (43141501659) (1099511627776) := by simp only [q11EdgeS005G038082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082E2AtanUp = N3.frac (10785375415) (274877906944) := by simp only [q11EdgeS005G038082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082E2AtanH0 = N3.frac (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_10043653c63d2a55
  have hBridge7 : q11EdgeS005G038082E2AtanP6 = N3.frac (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_864f3ddb4bd57651
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43141501659 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (43141501659 : Int) * (993656487739322873201104875288813559543746287919578638042208484999573450974443261032469047429996385321385111124541419248437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (42867833014282110893742112617905338283198225763357593471678897867632974649506299112433633462567338743706539019757302994120659368656983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanH0) = N3.frac (42867833014282110893742112617905338283198225763357593471678897867632974649506299112433633462567338743706539019757302994120659368656983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43141501659 : Int) * (41566465235134444719599024738873051131874608672905182452327223721615276606151409390406817035210571826075769603179548144686729681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) = N3.frac (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) / (13 : Rat)) = N3.frac (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((42867833014282110893742112617905338283198225763357593471678897867632974649506299112433633462567338743706539019757302994120659368656983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanH0) - ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) / (13 : Rat))) = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((42867833014282110893742112617905338283198225763357593471678897867632974649506299112433633462567338743706539019757302994120659368656983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1793239728900318471958625115586873777196160257842114717116772610596929609864024917821423875809446345848986473795272247958872920568146040779 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (673712392104622786361990292042491803702553522155338238336320979538884152316154923901182879502793037305464295709437564446282732809420606810138073530992048851019 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanH0) + ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) / (13 : Rat))) = N3.frac (673712392104622786361990292042491803702553522155338238336320979538884152316154923901182879502793037305464295709437564446282732809420606810138073530992048851019) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((10785375415 : Int) * 1099511627776 - (43141501659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082E2AtanUp - q11EdgeS005G038082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((673712392104622786361990292042491803702553522155338238336320979538884152316154923901182879502793037305464295709437564446282732809420606810138073530992048851019 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanH0) + ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G038082E2AtanUp - q11EdgeS005G038082E2AtanDown)) = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082E2AtanSeries.lo = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8eb3a95d50a1eaf6
  have hBridge52 : q11EdgeS005G038082E2AtanSeries.hi = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58d74ddf3853b510
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanH0) - ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) / (13 : Rat))) = q11EdgeS005G038082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanH0) + ((q11EdgeS005G038082E2AtanDown * q11EdgeS005G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G038082E2AtanUp - q11EdgeS005G038082E2AtanDown)) = q11EdgeS005G038082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1c4afdf195b99bc : q11EdgeS005G038082E2AtanShifted.lo = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91e3f7cc79f130dc : q11EdgeS005G038082E2AtanShifted.hi = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanShifted_exact : atanS q11EdgeS005G038082E2AtanReduced = q11EdgeS005G038082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082E2AtanReduced q11EdgeS005G038082E2AtanRatio q11EdgeS005G038082E2AtanIndex q11EdgeS005G038082E2AtanSeries q11EdgeS005G038082E2AtanShifted
    q11EdgeS005G038082E2AtanIndex_exact q11EdgeS005G038082E2AtanRatio_exact q11EdgeS005G038082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2AtanSeries.lo = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8eb3a95d50a1eaf6
  have hBridge5 : q11EdgeS005G038082E2AtanSeries.hi = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58d74ddf3853b510
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082E2AtanSeries.lo) = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082E2AtanSeries.hi) = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082E2AtanShifted.lo = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c4afdf195b99bc
  have hBridge17 : q11EdgeS005G038082E2AtanShifted.hi = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91e3f7cc79f130dc
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082E2AtanSeries.lo) = q11EdgeS005G038082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082E2AtanSeries.hi) = q11EdgeS005G038082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c28e8854ab935402 : q11EdgeS005G038082E2AtanPositive.lo = N3.frac (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c92bdda4e005908b : q11EdgeS005G038082E2AtanPositive.hi = N3.frac (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082E2AtanPositive_exact : atanP q11EdgeS005G038082E2AtanMagnitude = q11EdgeS005G038082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082E2AtanMagnitude q11EdgeS005G038082E2AtanReduced q11EdgeS005G038082E2AtanShifted q11EdgeS005G038082E2AtanPositive
    q11EdgeS005G038082E2AtanReduced_exact q11EdgeS005G038082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2AtanMagnitude = N3.frac (1980717907272789231277639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (1980717907272789231277639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082E2AtanShifted.lo = N3.frac (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c4afdf195b99bc
  have hBridge24 : q11EdgeS005G038082E2AtanShifted.hi = N3.frac (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91e3f7cc79f130dc
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (673712392120247137856321833160556697837668319515609972040359160148934232899079909453975806431495169351297073025092498236545372957012323928412911398950031181899 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082E2AtanShifted.hi) = N3.frac (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (673712392104622784981195700789246580294412183153445429895277581000455820136240013741547079907493850582967911336163878142563147987060975881805924693519597451189 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082E2AtanShifted.lo) = N3.frac (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082E2AtanPositive.lo = N3.frac (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c28e8854ab935402
  have hBridge46 : q11EdgeS005G038082E2AtanPositive.hi = N3.frac (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c92bdda4e005908b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082E2AtanShifted.hi) = q11EdgeS005G038082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082E2AtanShifted.lo) = q11EdgeS005G038082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082E2AtanValue_exact : atanI q11EdgeS005G038082E2AtanArgument = q11EdgeS005G038082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082E2AtanArgument q11EdgeS005G038082E2AtanMagnitude q11EdgeS005G038082E2AtanPositive q11EdgeS005G038082E2AtanValue
    q11EdgeS005G038082E2AtanMagnitude_exact q11EdgeS005G038082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2AtanArgument = N3.frac (-1980717907272789231277639) (77717363531425000000000) := by simp only [q11EdgeS005G038082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1980717907272789231277639 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082E2AtanPositive.lo = N3.frac (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c28e8854ab935402
  have hBridge10 : q11EdgeS005G038082E2AtanPositive.hi = N3.frac (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c92bdda4e005908b
  have hBridge11 : (-q11EdgeS005G038082E2AtanPositive.hi) = N3.frac (-501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-1683989443442 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (-501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124993248225305304938434409354370082456073311602932606146802982438252087601879915331062934786674493140617592666992521522958982878633634380310347008230498112680171864655396864 rfl
  have hInt14 : (-501847133199226242117088437056486595127553005384594350917094863178388696564256988299647064558085324354485145018861052642466900183957555075593406943627300580750848822469670111 : Int) * 1099511627776 < ((-1683989443442 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 202673151625098496249885879298072592680812557205978179280474483508170905418228007612752401455148512990186164414176241585063664501609493464327838603466039487319828135344603135 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082E2AtanPositive.hi)) = N3.frac (-1683989443442) 1099511627776 := root129_rdn_cert (-1683989443442 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082E2AtanPositive.lo) = N3.frac (-501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1683989443440 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (-501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124993278984031774632787508640013954638515517971869785631510939209523755586665046560735478396985758668412069662002201634432196492102450096960528584272349191098583472251338751 rfl
  have hInt19 : (-501847133198928231234500586236065483608655621311133381473274569974242854551891873710995639470990741031568872107928415042271289278000576234139921920504953927071671871461968673 : Int) * 1099511627776 ≤ (-1683989443440 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 202673120866372026555532780012428720498370350837040999795766526736899237433442876383079857844837247462391687419166561473590450888140677747677657027424188408901416527748661248 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082E2AtanPositive.lo)) = N3.frac (-1683989443440) 1099511627776 := root129_rup_cert (-1683989443440 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082E2AtanValue.lo = N3.frac (-841994721721) (549755813888) := by simp only [q11EdgeS005G038082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082E2AtanValue.hi = N3.frac (-105249340215) (68719476736) := by simp only [q11EdgeS005G038082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1683989443442 : Int) * 549755813888 = (-841994721721 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082E2AtanPositive.hi)) = q11EdgeS005G038082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1683989443440 : Int) * 68719476736 = (-105249340215 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082E2AtanPositive.lo)) = q11EdgeS005G038082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082E2 : EV := ⟨⟨((413505987339 : Rat) / 1099511627776), ((206752993671 : Rat) / 549755813888)⟩, ⟨((420408116431 : Rat) / 549755813888), ((1681632465725 : Rat) / 2199023255552)⟩, ⟨((-841994721721 : Rat) / 549755813888), ((-105249340215 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G038082E2AtU_exact : edge q11EdgeS005G038082E2U q11EdgeS005G038082Y = q11EdgeS005G038082E2 := by
  refine q11Edge082_exact q11EdgeS005G038082E2U q11EdgeS005G038082Y q11EdgeS005G038082E2LogArgument q11EdgeS005G038082E2AtanArgument q11EdgeS005G038082E2LogValue q11EdgeS005G038082E2AtanValue q11EdgeS005G038082E2
    q11EdgeS005G038082E2LogArgument_exact q11EdgeS005G038082E2AtanArgument_exact q11EdgeS005G038082E2LogValue_exact q11EdgeS005G038082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082E2U = N3.frac (-1980717907272789231277639) (922664708991158604445000) := by simp only [q11EdgeS005G038082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1980717907272789231277639 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082E2LogValue.lo = N3.frac (420408116431) (274877906944) := by simp only [q11EdgeS005G038082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082E2LogValue.hi = N3.frac (1681632465725) (1099511627776) := by simp only [q11EdgeS005G038082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (420408116431 : Int) * (549755813888 : Int) = (420408116431 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) = N3.frac (420408116431) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1681632465725 : Int) * (2199023255552 : Int) = (1681632465725 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) = N3.frac (1681632465725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082E2AtanValue.lo = N3.frac (-841994721721) (549755813888) := by simp only [q11EdgeS005G038082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082E2AtanValue.hi = N3.frac (-105249340215) (68719476736) := by simp only [q11EdgeS005G038082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1681632465725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517390789827 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) - (1 : Rat)) = N3.frac (-517390789827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1980717907272789231277639 : Int) * (-517390789827 : Int) * (2028961152148676279931020918128640000 : Int) = (1024805202468350967916037814533778453 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) - (1 : Rat))) = N3.frac (1024805202468350967916037814533778453) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-841994721721 : Int) * (1585125900116153343696110092288 : Int) = (-204492530873537458479945078125 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.lo) = N3.frac (-204492530873537458479945078125) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1024805202468350967916037814533778453 : Int) * 1585125900116153343696110092288 + (-204492530873537458479945078125 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (763054762950223021061708114533778453 : Int) * 2028961152148676279931020918128640000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.lo)) = N3.frac (763054762950223021061708114533778453) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((420408116431 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129347697457 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) - (1 : Rat)) = N3.frac (-129347697457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1980717907272789231277639 : Int) * (-129347697457 : Int) * (507240288037169069982755229532160000 : Int) = (256201300617582921455827650941264023 : Int) * 922664708991158604445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) - (1 : Rat))) = N3.frac (256201300617582921455827650941264023) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (198140737514519167962013761536 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-105249340215 : Int) * (198140737514519167962013761536 : Int) = (-25561566359161823964863671875 : Int) * 184532941798231720889 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.hi) = N3.frac (-25561566359161823964863671875) (198140737514519167962013761536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (198140737514519167962013761536 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((256201300617582921455827650941264023 : Int) * 198140737514519167962013761536 + (-25561566359161823964863671875 : Int) * 507240288037169069982755229532160000) * (507240288037169069982755229532160000 : Int) = (190763690738128652105776650941264023 : Int) * 507240288037169069982755229532160000 * 198140737514519167962013761536 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.hi)) = N3.frac (190763690738128652105776650941264023) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt79 : (413505987339 : Int) * 2028961152148676279931020918128640000 ≤ (763054762950223021061708114533778453 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (763054762950223021061708114533778453 : Int) * 1099511627776 < ((413505987339 : Int)+1) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.lo))) = N3.frac (413505987339) 1099511627776 := root129_rdn_cert (413505987339 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (507240288037169069982755229532160000 : Nat) := by decide +kernel
  have hInt83 : ((413505987342 : Int)-1) * 507240288037169069982755229532160000 < (190763690738128652105776650941264023 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (190763690738128652105776650941264023 : Int) * 1099511627776 ≤ (413505987342 : Int) * 507240288037169069982755229532160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.hi))) = N3.frac (413505987342) 1099511627776 := root129_rup_cert (413505987342 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082E2.g.lo = N3.frac (413505987339) (1099511627776) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (413505987339 : Int) * 1099511627776 = (413505987339 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.lo))) = q11EdgeS005G038082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082E2.g.hi = N3.frac (206752993671) (549755813888) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (413505987342 : Int) * 549755813888 = (206752993671 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082E2AtanValue.hi))) = q11EdgeS005G038082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082E2.l.lo = N3.frac (420408116431) (549755813888) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (420408116431 : Int) * 549755813888 = (420408116431 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.lo) = q11EdgeS005G038082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082E2.l.hi = N3.frac (1681632465725) (2199023255552) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1681632465725 : Int) * 2199023255552 = (1681632465725 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082E2LogValue.hi) = q11EdgeS005G038082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082E2.a.lo = N3.frac (-841994721721) (549755813888) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-841994721721 : Int) * 549755813888 = (-841994721721 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082E2AtanValue.lo = q11EdgeS005G038082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082E2.a.hi = N3.frac (-105249340215) (68719476736) := by simp only [q11EdgeS005G038082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-105249340215 : Int) * 68719476736 = (-105249340215 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082E2AtanValue.hi = q11EdgeS005G038082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082E2_exact : edge (q11EdgeS005G038082X - 2) q11EdgeS005G038082Y = q11EdgeS005G038082E2 := by
  rw [q11EdgeS005G038082E2U_exact]
  exact q11EdgeS005G038082E2AtU_exact

end Li2Lean.P0.Q11Data
end
