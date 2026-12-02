/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G037.Coordinates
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

def q11EdgeS005G037082F04U : Rat := ((3622958469273292632149 : Rat) / 831065587905948005000)
def q11EdgeS005G037082F04LogArgument : Rat := ((13139396205194822116934420365048928628358201 : Rat) / 690670011401458990954349657763480025000000)
def q11EdgeS005G037082F04AtanArgument : Rat := ((3622958469273292632149 : Rat) / 116482338213750000000)
theorem q11EdgeS005G037082F04U_exact : q11EdgeS005G037082X + frequencyEdge 4 = q11EdgeS005G037082F04U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 2 + (9 : Int) * 831065587905948005000) * (831065587905948005000 : Int) = (3622958469273292632149 : Int) * 831065587905948005000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X + frequencyEdge 4) = N3.frac (3622958469273292632149) (831065587905948005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082F04U = N3.frac (3622958469273292632149) (831065587905948005000) := by simp only [q11EdgeS005G037082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3622958469273292632149 : Int) * 831065587905948005000 = (3622958469273292632149 : Int) * 831065587905948005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X + frequencyEdge 4) = q11EdgeS005G037082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082F04LogArgument_exact : q11EdgeS005G037082F04U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082F04LogArgument := by
  have hBridge1 : q11EdgeS005G037082F04U = N3.frac (3622958469273292632149) (831065587905948005000) := by simp only [q11EdgeS005G037082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3622958469273292632149 : Int) * (3622958469273292632149 : Int) * (690670011401458990954349657763480025000000 : Int) = (13125828070079079673393731302548928628358201 : Int) * 831065587905948005000 * 831065587905948005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04U * q11EdgeS005G037082F04U) = N3.frac (13125828070079079673393731302548928628358201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04U ^ 2) = (q11EdgeS005G037082F04U * q11EdgeS005G037082F04U) := pow_two q11EdgeS005G037082F04U
  have hBridge8 : (q11EdgeS005G037082F04U ^ 2) = N3.frac (13125828070079079673393731302548928628358201) (690670011401458990954349657763480025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((13125828070079079673393731302548928628358201 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 690670011401458990954349657763480025000000) * (690670011401458990954349657763480025000000 : Int) = (13139396205194822116934420365048928628358201 : Int) * 690670011401458990954349657763480025000000 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082F04U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (13139396205194822116934420365048928628358201) (690670011401458990954349657763480025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082F04LogArgument = N3.frac (13139396205194822116934420365048928628358201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13139396205194822116934420365048928628358201 : Int) * 690670011401458990954349657763480025000000 = (13139396205194822116934420365048928628358201 : Int) * 690670011401458990954349657763480025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082F04U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082F04AtanArgument_exact : q11EdgeS005G037082F04U / q11EdgeS005G037082Y = q11EdgeS005G037082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G037082F04U = N3.frac (3622958469273292632149) (831065587905948005000) := by simp only [q11EdgeS005G037082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3622958469273292632149 : Int) * 166213117581189601 * (116482338213750000000 : Int) = (3622958469273292632149 : Int) * 831065587905948005000 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04U / q11EdgeS005G037082Y) = N3.frac (3622958469273292632149) (116482338213750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082F04AtanArgument = N3.frac (3622958469273292632149) (116482338213750000000) := by simp only [q11EdgeS005G037082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3622958469273292632149 : Int) * 116482338213750000000 = (3622958469273292632149 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F04U / q11EdgeS005G037082Y) = q11EdgeS005G037082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082F04LogK : Int := 4
def q11EdgeS005G037082F04LogDown : Rat := ((1307328271015 : Rat) / 1099511627776)
def q11EdgeS005G037082F04LogUp : Rat := ((163416033877 : Rat) / 137438953472)
def q11EdgeS005G037082F04LogY : Rat := ((207816643239 : Rat) / 2406839898791)
theorem q11EdgeS005G037082F04LogK_exact : logRed q11EdgeS005G037082F04LogArgument = q11EdgeS005G037082F04LogK := by
  have hBridge1 : q11EdgeS005G037082F04LogArgument = N3.frac (13139396205194822116934420365048928628358201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (690670011401458990954349657763480025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (280924457385628985291218915903622185881801 : Int) * 13139396205194822116934420365048928628358201 + (-5344343446777528148537444895322150383378563 : Int) * 690670011401458990954349657763480025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082F04LogArgument.num = (13139396205194822116934420365048928628358201 : Int) ∧ q11EdgeS005G037082F04LogArgument.den = (690670011401458990954349657763480025000000 : Nat) := N3.canonical hInt2 (280924457385628985291218915903622185881801) (-5344343446777528148537444895322150383378563) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13139396205194822116934420365048928628358201 := by decide +kernel
  have hInt6 : (13139396205194822116934420365048928628358201 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13139396205194822116934420365048928628358201 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 690670011401458990954349657763480025000000 := by decide +kernel
  have hInt9 : (690670011401458990954349657763480025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 690670011401458990954349657763480025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (22101440364846687710539189048431360800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13139396205194822116934420365048928628358201 : Int) * 1 * (22101440364846687710539189048431360800000000 : Int) = (13139396205194822116934420365048928628358201 : Int) * 690670011401458990954349657763480025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F04LogArgument / pow2z (5 : Int)) = N3.frac (13139396205194822116934420365048928628358201) (22101440364846687710539189048431360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (22101440364846687710539189048431360800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13139396205194822116934420365048928628358201 : Int) * 3 ≤ (4 : Int) * 22101440364846687710539189048431360800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (22101440364846687710539189048431360800000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (13139396205194822116934420365048928628358201 : Int) * 3 < (2 : Int) * 22101440364846687710539189048431360800000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G037082F04LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 138 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13139396205194822116934420365048928628358201 : Int) - (Nat.log2 690670011401458990954349657763480025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G037082F04LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS005G037082F04LogDown_exact : rdn (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK) = q11EdgeS005G037082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogArgument = N3.frac (13139396205194822116934420365048928628358201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11050720182423343855269594524215680400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13139396205194822116934420365048928628358201 : Int) * 1 * (11050720182423343855269594524215680400000000 : Int) = (13139396205194822116934420365048928628358201 : Int) * 690670011401458990954349657763480025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK) = N3.frac (13139396205194822116934420365048928628358201) (11050720182423343855269594524215680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11050720182423343855269594524215680400000000 : Nat) := by decide +kernel
  have hInt17 : (1307328271015 : Int) * 11050720182423343855269594524215680400000000 ≤ (13139396205194822116934420365048928628358201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13139396205194822116934420365048928628358201 : Int) * 1099511627776 < ((1307328271015 : Int)+1) * 11050720182423343855269594524215680400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK)) = N3.frac (1307328271015) 1099511627776 := root129_rdn_cert (1307328271015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F04LogDown = N3.frac (1307328271015) (1099511627776) := by simp only [q11EdgeS005G037082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1307328271015 : Int) * 1099511627776 = (1307328271015 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK)) = q11EdgeS005G037082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F04LogUp_exact : rup (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK) = q11EdgeS005G037082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G037082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogArgument = N3.frac (13139396205194822116934420365048928628358201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (690670011401458990954349657763480025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11050720182423343855269594524215680400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13139396205194822116934420365048928628358201 : Int) * 1 * (11050720182423343855269594524215680400000000 : Int) = (13139396205194822116934420365048928628358201 : Int) * 690670011401458990954349657763480025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK) = N3.frac (13139396205194822116934420365048928628358201) (11050720182423343855269594524215680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11050720182423343855269594524215680400000000 : Nat) := by decide +kernel
  have hInt17 : ((1307328271016 : Int)-1) * 11050720182423343855269594524215680400000000 < (13139396205194822116934420365048928628358201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13139396205194822116934420365048928628358201 : Int) * 1099511627776 ≤ (1307328271016 : Int) * 11050720182423343855269594524215680400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK)) = N3.frac (1307328271016) 1099511627776 := root129_rup_cert (1307328271016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082F04LogUp = N3.frac (163416033877) (137438953472) := by simp only [q11EdgeS005G037082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1307328271016 : Int) * 137438953472 = (163416033877 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082F04LogArgument / pow2z q11EdgeS005G037082F04LogK)) = q11EdgeS005G037082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082F04LogY_exact : logCoordinate q11EdgeS005G037082F04LogDown = q11EdgeS005G037082F04LogY := by
  have hBridge1 : q11EdgeS005G037082F04LogDown = N3.frac (1307328271015) (1099511627776) := by simp only [q11EdgeS005G037082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1307328271015 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (207816643239 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082F04LogDown - (1 : Rat)) = N3.frac (207816643239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1307328271015 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2406839898791 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082F04LogDown + (1 : Rat)) = N3.frac (2406839898791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (207816643239 : Int) * 1099511627776 * (2406839898791 : Int) = (207816643239 : Int) * 1099511627776 * (2406839898791 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082F04LogDown - (1 : Rat)) / (q11EdgeS005G037082F04LogDown + (1 : Rat))) = N3.frac (207816643239) (2406839898791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082F04LogDown = ((q11EdgeS005G037082F04LogDown - (1 : Rat)) / (q11EdgeS005G037082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082F04LogDown = N3.frac (207816643239) (2406839898791) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (207816643239 : Int) * 2406839898791 = (207816643239 : Int) * 2406839898791 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082F04LogDown = q11EdgeS005G037082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082F04LogH0 : Rat := ((2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372 : Rat) / 2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385)
def q11EdgeS005G037082F04LogH1 : Rat := ((435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041 : Rat) / 1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755)
def q11EdgeS005G037082F04LogH2 : Rat := ((15048525224039469060004758307503438095539932475231982066215711361501957935712 : Rat) / 74841751607232767883132760738226156101096373927597108646768019135864283432785)
def q11EdgeS005G037082F04LogH3 : Rat := ((371285326109441729960130300516850300002349617927511 : Rat) / 2583922801476620426117627421233245960977888226823597)
def q11EdgeS005G037082F04LogH4 : Rat := ((64110351097399114595578580 : Rat) / 573494951542814841202906419)
def q11EdgeS005G037082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F04LogP1 : Rat := ((43187757207125804411121 : Rat) / 5792878298412271123261681)
def q11EdgeS005G037082F04LogP2 : Rat := ((1865182372581646861575142544147951501588476641 : Rat) / 33557438980215849689839317158873324168544002945761)
def q11EdgeS005G037082F04LogP3 : Rat := ((80553043454067026611936697482990846747272370783854707686900469124561 : Rat) / 194394160018786410086059118800587418444406166045706775705890958794452684241)
def q11EdgeS005G037082F04LogP4 : Rat := ((3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881 : Rat) / 1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121)
def q11EdgeS005G037082F04LogP5 : Rat := ((150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601 : Rat) / 6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401)
def q11EdgeS005G037082F04LogP6 : Rat := ((6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721 : Rat) / 37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081)
theorem q11EdgeS005G037082F04LogH6_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 6 0 = q11EdgeS005G037082F04LogH6 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082F04LogH5_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 5 1 = q11EdgeS005G037082F04LogH5 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43187757207125804411121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5792878298412271123261681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH6)) = q11EdgeS005G037082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 5 0 q11EdgeS005G037082F04LogH6 q11EdgeS005G037082F04LogH5 q11EdgeS005G037082F04LogH6_exact hBridge32
theorem q11EdgeS005G037082F04LogH4_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 4 2 = q11EdgeS005G037082F04LogH4 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH4 = N3.frac (64110351097399114595578580) (573494951542814841202906419) := by simp only [q11EdgeS005G037082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63721661282534982355878491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43187757207125804411121 : Int) * (1 : Int) * (63721661282534982355878491 : Int) = (43187757207125804411121 : Int) * 5792878298412271123261681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH5) = N3.frac (43187757207125804411121) (63721661282534982355878491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63721661282534982355878491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (573494951542814841202906419 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63721661282534982355878491 + (43187757207125804411121 : Int) * 9) * (573494951542814841202906419 : Int) = (64110351097399114595578580 : Int) * 9 * 63721661282534982355878491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH5)) = N3.frac (64110351097399114595578580) (573494951542814841202906419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (573494951542814841202906419 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (573494951542814841202906419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (64110351097399114595578580 : Int) * 573494951542814841202906419 = (64110351097399114595578580 : Int) * 573494951542814841202906419 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH5)) = q11EdgeS005G037082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 4 1 q11EdgeS005G037082F04LogH5 q11EdgeS005G037082F04LogH4 q11EdgeS005G037082F04LogH5_exact hBridge32
theorem q11EdgeS005G037082F04LogH3_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 3 3 = q11EdgeS005G037082F04LogH3 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH3 = N3.frac (371285326109441729960130300516850300002349617927511) (2583922801476620426117627421233245960977888226823597) := by simp only [q11EdgeS005G037082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F04LogH4 = N3.frac (64110351097399114595578580) (573494951542814841202906419) := by simp only [q11EdgeS005G037082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (573494951542814841202906419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (369131828782374346588232488747606565853984032403371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43187757207125804411121 : Int) * (64110351097399114595578580 : Int) * (369131828782374346588232488747606565853984032403371 : Int) = (307642475295340481699687395606247735480797932020 : Int) * 5792878298412271123261681 * 573494951542814841202906419 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH4) = N3.frac (307642475295340481699687395606247735480797932020) (369131828782374346588232488747606565853984032403371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (369131828782374346588232488747606565853984032403371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2583922801476620426117627421233245960977888226823597 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 369131828782374346588232488747606565853984032403371 + (307642475295340481699687395606247735480797932020 : Int) * 7) * (2583922801476620426117627421233245960977888226823597 : Int) = (371285326109441729960130300516850300002349617927511 : Int) * 7 * 369131828782374346588232488747606565853984032403371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH4)) = N3.frac (371285326109441729960130300516850300002349617927511) (2583922801476620426117627421233245960977888226823597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2583922801476620426117627421233245960977888226823597 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2583922801476620426117627421233245960977888226823597 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (371285326109441729960130300516850300002349617927511 : Int) * 2583922801476620426117627421233245960977888226823597 = (371285326109441729960130300516850300002349617927511 : Int) * 2583922801476620426117627421233245960977888226823597 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH4)) = q11EdgeS005G037082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 3 2 q11EdgeS005G037082F04LogH4 q11EdgeS005G037082F04LogH3 q11EdgeS005G037082F04LogH4_exact hBridge32
theorem q11EdgeS005G037082F04LogH2_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 2 4 = q11EdgeS005G037082F04LogH2 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH2 = N3.frac (15048525224039469060004758307503438095539932475231982066215711361501957935712) (74841751607232767883132760738226156101096373927597108646768019135864283432785) := by simp only [q11EdgeS005G037082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F04LogH3 = N3.frac (371285326109441729960130300516850300002349617927511) (2583922801476620426117627421233245960977888226823597) := by simp only [q11EdgeS005G037082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2583922801476620426117627421233245960977888226823597 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14968350321446553576626552147645231220219274785519421729353603827172856686557 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43187757207125804411121 : Int) * (371285326109441729960130300516850300002349617927511 : Int) * (14968350321446553576626552147645231220219274785519421729353603827172856686557 : Int) = (16034980518583096675641231971641375064131537942512067372421506865820249831 : Int) * 5792878298412271123261681 * 2583922801476620426117627421233245960977888226823597 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH3) = N3.frac (16034980518583096675641231971641375064131537942512067372421506865820249831) (14968350321446553576626552147645231220219274785519421729353603827172856686557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14968350321446553576626552147645231220219274785519421729353603827172856686557 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (74841751607232767883132760738226156101096373927597108646768019135864283432785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14968350321446553576626552147645231220219274785519421729353603827172856686557 + (16034980518583096675641231971641375064131537942512067372421506865820249831 : Int) * 5) * (74841751607232767883132760738226156101096373927597108646768019135864283432785 : Int) = (15048525224039469060004758307503438095539932475231982066215711361501957935712 : Int) * 5 * 14968350321446553576626552147645231220219274785519421729353603827172856686557 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH3)) = N3.frac (15048525224039469060004758307503438095539932475231982066215711361501957935712) (74841751607232767883132760738226156101096373927597108646768019135864283432785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74841751607232767883132760738226156101096373927597108646768019135864283432785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74841751607232767883132760738226156101096373927597108646768019135864283432785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15048525224039469060004758307503438095539932475231982066215711361501957935712 : Int) * 74841751607232767883132760738226156101096373927597108646768019135864283432785 = (15048525224039469060004758307503438095539932475231982066215711361501957935712 : Int) * 74841751607232767883132760738226156101096373927597108646768019135864283432785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH3)) = q11EdgeS005G037082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 2 3 q11EdgeS005G037082F04LogH3 q11EdgeS005G037082F04LogH2 q11EdgeS005G037082F04LogH3_exact hBridge32
theorem q11EdgeS005G037082F04LogH1_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 1 5 = q11EdgeS005G037082F04LogH1 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH1 = N3.frac (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041) (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755) := by simp only [q11EdgeS005G037082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F04LogH2 = N3.frac (15048525224039469060004758307503438095539932475231982066215711361501957935712) (74841751607232767883132760738226156101096373927597108646768019135864283432785) := by simp only [q11EdgeS005G037082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (74841751607232767883132760738226156101096373927597108646768019135864283432785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (433549158700700413906656742473206512654066348898182376332459986791700521528524327921846668520529611585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43187757207125804411121 : Int) * (15048525224039469060004758307503438095539932475231982066215711361501957935712 : Int) * (433549158700700413906656742473206512654066348898182376332459986791700521528524327921846668520529611585 : Int) = (649912053701125040402723816047130128820266475978785661418689002991043866579448633644574760935853152 : Int) * 5792878298412271123261681 * 74841751607232767883132760738226156101096373927597108646768019135864283432785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH2) = N3.frac (649912053701125040402723816047130128820266475978785661418689002991043866579448633644574760935853152) (433549158700700413906656742473206512654066348898182376332459986791700521528524327921846668520529611585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (433549158700700413906656742473206512654066348898182376332459986791700521528524327921846668520529611585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 433549158700700413906656742473206512654066348898182376332459986791700521528524327921846668520529611585 + (649912053701125040402723816047130128820266475978785661418689002991043866579448633644574760935853152 : Int) * 3) * (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 : Int) = (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041 : Int) * 3 * 433549158700700413906656742473206512654066348898182376332459986791700521528524327921846668520529611585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH2)) = N3.frac (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041) (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041 : Int) * 1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 = (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041 : Int) * 1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH2)) = q11EdgeS005G037082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 1 4 q11EdgeS005G037082F04LogH2 q11EdgeS005G037082F04LogH1 q11EdgeS005G037082F04LogH2_exact hBridge32
theorem q11EdgeS005G037082F04LogH0_exact : hsum (q11EdgeS005G037082F04LogY ^ 2) 0 6 = q11EdgeS005G037082F04LogH0 := by
  have hBridge1 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge8 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082F04LogH0 = N3.frac (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372) (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385) := by simp only [q11EdgeS005G037082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082F04LogH1 = N3.frac (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041) (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755) := by simp only [q11EdgeS005G037082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (43187757207125804411121 : Int) * (435498894861803789027864913921347903040527148326118733316716053800673653128262673822780392803337171041 : Int) * (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) = (6269406845087729846873338659461208199082892030351024678143098518070359736893035029874591685077565210502822780551141019848987 : Int) * 5792878298412271123261681 * 1300647476102101241719970227419619537962199046694547128997379960375101564585572983765540005561588834755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH1) = N3.frac (6269406845087729846873338659461208199082892030351024678143098518070359736893035029874591685077565210502822780551141019848987) (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 + (6269406845087729846873338659461208199082892030351024678143098518070359736893035029874591685077565210502822780551141019848987 : Int) * 1) * (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) = (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372 : Int) * 1 * 2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH1)) = N3.frac (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372) (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372 : Int) * 2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 = (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372 : Int) * 2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082F04LogY ^ 2) * q11EdgeS005G037082F04LogH1)) = q11EdgeS005G037082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 0 5 q11EdgeS005G037082F04LogH1 q11EdgeS005G037082F04LogH0 q11EdgeS005G037082F04LogH1_exact hBridge32
theorem q11EdgeS005G037082F04LogP0_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F04LogP0 := by
  have hBridge1 : q11EdgeS005G037082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082F04LogP1_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F04LogP1 := by
  have hBridge1 : q11EdgeS005G037082F04LogP1 = N3.frac (43187757207125804411121) (5792878298412271123261681) := by simp only [q11EdgeS005G037082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge10 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (43187757207125804411121 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 1 * 5792878298412271123261681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogP0 * (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43187757207125804411121 : Int) * 5792878298412271123261681 = (43187757207125804411121 : Int) * 5792878298412271123261681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F04LogP0 * (q11EdgeS005G037082F04LogY ^ 2)) = q11EdgeS005G037082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 0 q11EdgeS005G037082F04LogP0 q11EdgeS005G037082F04LogP1 q11EdgeS005G037082F04LogP0_exact hBridge19
theorem q11EdgeS005G037082F04LogP2_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F04LogP2 := by
  have hBridge1 : q11EdgeS005G037082F04LogP2 = N3.frac (1865182372581646861575142544147951501588476641) (33557438980215849689839317158873324168544002945761) := by simp only [q11EdgeS005G037082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F04LogP1 = N3.frac (43187757207125804411121) (5792878298412271123261681) := by simp only [q11EdgeS005G037082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge10 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge9.trans hBridge8
  have hInt11 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33557438980215849689839317158873324168544002945761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43187757207125804411121 : Int) * (43187757207125804411121 : Int) * (33557438980215849689839317158873324168544002945761 : Int) = (1865182372581646861575142544147951501588476641 : Int) * 5792878298412271123261681 * 5792878298412271123261681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogP1 * (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (1865182372581646861575142544147951501588476641) (33557438980215849689839317158873324168544002945761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33557438980215849689839317158873324168544002945761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33557438980215849689839317158873324168544002945761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1865182372581646861575142544147951501588476641 : Int) * 33557438980215849689839317158873324168544002945761 = (1865182372581646861575142544147951501588476641 : Int) * 33557438980215849689839317158873324168544002945761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F04LogP1 * (q11EdgeS005G037082F04LogY ^ 2)) = q11EdgeS005G037082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 1 q11EdgeS005G037082F04LogP1 q11EdgeS005G037082F04LogP2 q11EdgeS005G037082F04LogP1_exact hBridge19
theorem q11EdgeS005G037082F04LogP3_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F04LogP3 := by
  have hBridge1 : q11EdgeS005G037082F04LogP3 = N3.frac (80553043454067026611936697482990846747272370783854707686900469124561) (194394160018786410086059118800587418444406166045706775705890958794452684241) := by simp only [q11EdgeS005G037082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F04LogP2 = N3.frac (1865182372581646861575142544147951501588476641) (33557438980215849689839317158873324168544002945761) := by simp only [q11EdgeS005G037082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge10 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge9.trans hBridge8
  have hInt11 : (33557438980215849689839317158873324168544002945761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (194394160018786410086059118800587418444406166045706775705890958794452684241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1865182372581646861575142544147951501588476641 : Int) * (43187757207125804411121 : Int) * (194394160018786410086059118800587418444406166045706775705890958794452684241 : Int) = (80553043454067026611936697482990846747272370783854707686900469124561 : Int) * 33557438980215849689839317158873324168544002945761 * 5792878298412271123261681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogP2 * (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (80553043454067026611936697482990846747272370783854707686900469124561) (194394160018786410086059118800587418444406166045706775705890958794452684241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194394160018786410086059118800587418444406166045706775705890958794452684241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (194394160018786410086059118800587418444406166045706775705890958794452684241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80553043454067026611936697482990846747272370783854707686900469124561 : Int) * 194394160018786410086059118800587418444406166045706775705890958794452684241 = (80553043454067026611936697482990846747272370783854707686900469124561 : Int) * 194394160018786410086059118800587418444406166045706775705890958794452684241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F04LogP2 * (q11EdgeS005G037082F04LogY ^ 2)) = q11EdgeS005G037082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 2 q11EdgeS005G037082F04LogP2 q11EdgeS005G037082F04LogP3 q11EdgeS005G037082F04LogP2_exact hBridge19
theorem q11EdgeS005G037082F04LogP4_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F04LogP4 := by
  have hBridge1 : q11EdgeS005G037082F04LogP4 = N3.frac (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881) (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121) := by simp only [q11EdgeS005G037082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F04LogP3 = N3.frac (80553043454067026611936697482990846747272370783854707686900469124561) (194394160018786410086059118800587418444406166045706775705890958794452684241) := by simp only [q11EdgeS005G037082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge10 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge9.trans hBridge8
  have hInt11 : (194394160018786410086059118800587418444406166045706775705890958794452684241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (80553043454067026611936697482990846747272370783854707686900469124561 : Int) * (43187757207125804411121 : Int) * (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 : Int) = (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881 : Int) * 194394160018786410086059118800587418444406166045706775705890958794452684241 * 5792878298412271123261681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogP3 * (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881) (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881 : Int) * 1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 = (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881 : Int) * 1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F04LogP3 * (q11EdgeS005G037082F04LogY ^ 2)) = q11EdgeS005G037082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 3 q11EdgeS005G037082F04LogP3 q11EdgeS005G037082F04LogP4 q11EdgeS005G037082F04LogP3_exact hBridge19
theorem q11EdgeS005G037082F04LogP5_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F04LogP5 := by
  have hBridge1 : q11EdgeS005G037082F04LogP5 = N3.frac (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601) (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401) := by simp only [q11EdgeS005G037082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F04LogP4 = N3.frac (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881) (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121) := by simp only [q11EdgeS005G037082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge10 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge9.trans hBridge8
  have hInt11 : (1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3478905282989301330216473125044194833540722025301271150065270441600914414025081039002642881 : Int) * (43187757207125804411121 : Int) * (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 : Int) = (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601 : Int) * 1126101710910910165991316214216120812088484023112162016447948017640780575398764488108692645507869121 * 5792878298412271123261681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogP4 * (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601) (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601 : Int) * 6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 = (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601 : Int) * 6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F04LogP4 * (q11EdgeS005G037082F04LogY ^ 2)) = q11EdgeS005G037082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 4 q11EdgeS005G037082F04LogP4 q11EdgeS005G037082F04LogP5 q11EdgeS005G037082F04LogP4_exact hBridge19
theorem q11EdgeS005G037082F04LogP6_exact : (q11EdgeS005G037082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F04LogP6 := by
  have hBridge1 : q11EdgeS005G037082F04LogP6 = N3.frac (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721) (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081) := by simp only [q11EdgeS005G037082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082F04LogP5 = N3.frac (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601) (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401) := by simp only [q11EdgeS005G037082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge10 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge9.trans hBridge8
  have hInt11 : (6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (150246116708329234658423378988640342980710190504321790611258742914300671870721086179296984279391023687806867879601 : Int) * (43187757207125804411121 : Int) * (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 : Int) = (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721 : Int) * 6523370162940740529262815062686319561123277463361853758745372695154352623911959402798416601390757172303376966020837582452401 * 5792878298412271123261681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082F04LogP5 * (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721) (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721 : Int) * 37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 = (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721 : Int) * 37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082F04LogP5 * (q11EdgeS005G037082F04LogY ^ 2)) = q11EdgeS005G037082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04LogY ^ 2) 5 q11EdgeS005G037082F04LogP5 q11EdgeS005G037082F04LogP6 q11EdgeS005G037082F04LogP5_exact hBridge19
def q11EdgeS005G037082F04LogPositive : QI := ⟨((3238840398827 : Rat) / 1099511627776), ((3238840398829 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F04LogPositive_exact : logPos q11EdgeS005G037082F04LogArgument q11EdgeS005G037082F04LogK = q11EdgeS005G037082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082F04LogArgument q11EdgeS005G037082F04LogK q11EdgeS005G037082F04LogDown q11EdgeS005G037082F04LogUp q11EdgeS005G037082F04LogY q11EdgeS005G037082F04LogH0 q11EdgeS005G037082F04LogP6 q11EdgeS005G037082F04LogPositive
    q11EdgeS005G037082F04LogDown_exact q11EdgeS005G037082F04LogUp_exact q11EdgeS005G037082F04LogY_exact q11EdgeS005G037082F04LogH0_exact q11EdgeS005G037082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04LogDown = N3.frac (1307328271015) (1099511627776) := by simp only [q11EdgeS005G037082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F04LogUp = N3.frac (163416033877) (137438953472) := by simp only [q11EdgeS005G037082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F04LogY = N3.frac (207816643239) (2406839898791) := by simp only [q11EdgeS005G037082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082F04LogH0 = N3.frac (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372) (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385) := by simp only [q11EdgeS005G037082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082F04LogP6 = N3.frac (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721) (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081) := by simp only [q11EdgeS005G037082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1307328271015 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2406839898791 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2406839898791 ≤ (207816643239 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (207816643239 : Int) * (2517766919577272833613057137793694239231544715424664721795111586152496119942997405107264983220519076547302954698573610264023372 : Int) * (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) = (523233869684746113155531302576994619298231445640283328870483892153648698807525644753479243544975934195224590044244050746418773695681781908 : Int) * 2406839898791 * 2511497512732185103766183799134233031032461823394313697116968487634425760206104370077390391535441511336800131918022469244174385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0) = N3.frac (523233869684746113155531302576994619298231445640283328870483892153648698807525644753479243544975934195224590044244050746418773695681781908) (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (523233869684746113155531302576994619298231445640283328870483892153648698807525644753479243544975934195224590044244050746418773695681781908 : Int) * (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) = (1046467739369492226311062605153989238596462891280566657740967784307297397615051289506958487089951868390449180088488101492837547391363563816 : Int) * 1 * 6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) = N3.frac (1046467739369492226311062605153989238596462891280566657740967784307297397615051289506958487089951868390449180088488101492837547391363563816) (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (90952288225820895506238324450360278609016311873898786851310887743833320297188439712542234112971093818067857239614937497998734524926864469001530174092989288888071 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (207816643239 : Int) * (6488792809712810645283826867455935920472083294828518088497294638512186697734573089321032142694059333773228758562872800795979653733442721 : Int) * (90952288225820895506238324450360278609016311873898786851310887743833320297188439712542234112971093818067857239614937497998734524926864469001530174092989288888071 : Int) = (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * 2406839898791 * 37789089449409536816542909423082381217596945590761352290420880368051138200826014973966854304059451844584982374489545893250562910257053253730049746081 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) = N3.frac (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319) (90952288225820895506238324450360278609016311873898786851310887743833320297188439712542234112971093818067857239614937497998734524926864469001530174092989288888071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2406839898791 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (207816643239 : Int) * (207816643239 : Int) * (5792878298412271123261681 : Int) = (43187757207125804411121 : Int) * 2406839898791 * 2406839898791 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) = N3.frac (43187757207125804411121) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082F04LogY ^ 2) = (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogY) := pow_two q11EdgeS005G037082F04LogY
  have hBridge38 : (q11EdgeS005G037082F04LogY ^ 2) = N3.frac (43187757207125804411121) (5792878298412271123261681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5792878298412271123261681 - (43187757207125804411121 : Int) * 1) * (5792878298412271123261681 : Int) = (5749690541205145318850560 : Int) * 1 * 5792878298412271123261681 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2)) = N3.frac (5749690541205145318850560) (5792878298412271123261681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (90952288225820895506238324450360278609016311873898786851310887743833320297188439712542234112971093818067857239614937497998734524926864469001530174092989288888071 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5792878298412271123261681 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (90274209878757073296340472214352248234977015963445478579564805238261370484889869654850500303278082760320563832644499348562657868865716108425191973930239220776960 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5749690541205145318850560 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * 5792878298412271123261681 * (90274209878757073296340472214352248234977015963445478579564805238261370484889869654850500303278082760320563832644499348562657868865716108425191973930239220776960 : Int) = (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * 90952288225820895506238324450360278609016311873898786851310887743833320297188439712542234112971093818067857239614937497998734524926864469001530174092989288888071 * (5749690541205145318850560 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))) = N3.frac (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319) (90274209878757073296340472214352248234977015963445478579564805238261370484889869654850500303278082760320563832644499348562657868865716108425191973930239220776960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (90274209878757073296340472214352248234977015963445478579564805238261370484889869654850500303278082760320563832644499348562657868865716108425191973930239220776960 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * (45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 : Int) = (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * 1 * 90274209878757073296340472214352248234977015963445478579564805238261370484889869654850500303278082760320563832644499348562657868865716108425191973930239220776960 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2)))) = N3.frac (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319) (45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G037082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G037082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G037082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G037082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((163416033877 : Int) * 1099511627776 - (1307328271015 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082F04LogUp - q11EdgeS005G037082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1307328271015 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1307328271015 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1307328271015 : Int) = (1 : Int) * 1099511627776 * (1307328271015 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082F04LogUp - q11EdgeS005G037082F04LogDown) / q11EdgeS005G037082F04LogDown) = N3.frac (1) (1307328271015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1046467739369492226311062605153989238596462891280566657740967784307297397615051289506958487089951868390449180088488101492837547391363563816 : Int) * 45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 - (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * 6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535) * (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) = (601686566272806238671542852297631842560920750826906388357266948690355702709648841846174679196342102343624434955782147072411014536133183574202173979017276654908133 : Int) * 6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 * 45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) = N3.frac (601686566272806238671542852297631842560920750826906388357266948690355702709648841846174679196342102343624434955782147072411014536133183574202173979017276654908133) (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((601686566272806238671542852297631842560920750826906388357266948690355702709648841846174679196342102343624434955782147072411014536133183574202173979017276654908133 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960) * (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 : Int) = (976369565077051095556932686550074071817606725005838635150022110374513241724863008181829742074093367998577866885105601758928806739750232115166925650116262808240594651950064823253 : Int) * 3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogK : Rat) * L2.lo)) = N3.frac (976369565077051095556932686550074071817606725005838635150022110374513241724863008181829742074093367998577866885105601758928806739750232115166925650116262808240594651950064823253) (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1046467739369492226311062605153989238596462891280566657740967784307297397615051289506958487089951868390449180088488101492837547391363563816 : Int) * 45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 + (1348479140387875583918910426010733174737592010540469797280300509508354572716867305219399017537503068891449104647395403193954818925425620353298413319 : Int) * 6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535) * (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) = (601686566273013904459162585137555354766526403735815977526890181039136868988113128450373076761345889792325210428391430234526713428225052616316689524551684610559259 : Int) * 6044772419358180629036879648036541301833579577253941294853909463266777631701863477377449098800557910235364108619368648584512587059754668535 * 45137104939378536648170236107176124117488507981722739289782402619130685242444934827425250151639041380160281916322249674281328934432858054212595986965119610388480 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) = N3.frac (601686566273013904459162585137555354766526403735815977526890181039136868988113128450373076761345889792325210428391430234526713428225052616316689524551684610559259) (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1307328271015 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((601686566273013904459162585137555354766526403735815977526890181039136868988113128450373076761345889792325210428391430234526713428225052616316689524551684610559259 : Int) * 1307328271015 + (1 : Int) * 3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960) * (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) = (601686566275672423484100178288201023227705789131459214812667505414023415854542642511322973614603410916395924699215365467465965146147684117477342232303737882250523 : Int) * 3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 * 1307328271015 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogUp - q11EdgeS005G037082F04LogDown) / q11EdgeS005G037082F04LogDown)) = N3.frac (601686566275672423484100178288201023227705789131459214812667505414023415854542642511322973614603410916395924699215365467465965146147684117477342232303737882250523) (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((601686566275672423484100178288201023227705789131459214812667505414023415854542642511322973614603410916395924699215365467465965146147684117477342232303737882250523 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960) * (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 : Int) = (976369565077324436242439464724655386853848396665838775596073423506040028228287345632986410305383646290243751550607963356003727149929537520111709582334030667512585386430470329387 : Int) * 3475557080332147321909108180252561557046615114592650925313245001673062763668259981711744261676206186272341707556813224919662327951330070174369890996314209999912960 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogUp - q11EdgeS005G037082F04LogDown) / q11EdgeS005G037082F04LogDown)) + ((q11EdgeS005G037082F04LogK : Rat) * L2.hi)) = N3.frac (976369565077324436242439464724655386853848396665838775596073423506040028228287345632986410305383646290243751550607963356003727149929537520111709582334030667512585386430470329387) (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3238840398827 : Int) * 331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 ≤ (976369565077051095556932686550074071817606725005838635150022110374513241724863008181829742074093367998577866885105601758928806739750232115166925650116262808240594651950064823253 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (976369565077051095556932686550074071817606725005838635150022110374513241724863008181829742074093367998577866885105601758928806739750232115166925650116262808240594651950064823253 : Int) * 1099511627776 < ((3238840398827 : Int)+1) * 331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogK : Rat) * L2.lo))) = N3.frac (3238840398827) 1099511627776 := root129_rdn_cert (3238840398827 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3238840398829 : Int)-1) * 331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 < (976369565077324436242439464724655386853848396665838775596073423506040028228287345632986410305383646290243751550607963356003727149929537520111709582334030667512585386430470329387 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (976369565077324436242439464724655386853848396665838775596073423506040028228287345632986410305383646290243751550607963356003727149929537520111709582334030667512585386430470329387 : Int) * 1099511627776 ≤ (3238840398829 : Int) * 331454952271666271391783540749794154839192878207459538012814045111948276869607923670935083549137705447420283084565470210996849818356520669400204753524228096000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogUp - q11EdgeS005G037082F04LogDown) / q11EdgeS005G037082F04LogDown)) + ((q11EdgeS005G037082F04LogK : Rat) * L2.hi))) = N3.frac (3238840398829) 1099511627776 := root129_rup_cert (3238840398829 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082F04LogPositive.lo = N3.frac (3238840398827) (1099511627776) := by simp only [q11EdgeS005G037082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082F04LogPositive.hi = N3.frac (3238840398829) (1099511627776) := by simp only [q11EdgeS005G037082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3238840398827 : Int) * 1099511627776 = (3238840398827 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogK : Rat) * L2.lo))) = q11EdgeS005G037082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3238840398829 : Int) * 1099511627776 = (3238840398829 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082F04LogY * q11EdgeS005G037082F04LogP6) / ((1 : Rat) - (q11EdgeS005G037082F04LogY ^ 2))))) + ((q11EdgeS005G037082F04LogUp - q11EdgeS005G037082F04LogDown) / q11EdgeS005G037082F04LogDown)) + ((q11EdgeS005G037082F04LogK : Rat) * L2.hi))) = q11EdgeS005G037082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082F04LogValue : QI := ⟨((3238840398827 : Rat) / 1099511627776), ((3238840398829 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082F04LogValue_exact : logI q11EdgeS005G037082F04LogArgument = q11EdgeS005G037082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082F04LogArgument q11EdgeS005G037082F04LogK q11EdgeS005G037082F04LogPositive q11EdgeS005G037082F04LogValue q11EdgeS005G037082F04LogK_exact q11EdgeS005G037082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04LogArgument = N3.frac (13139396205194822116934420365048928628358201) (690670011401458990954349657763480025000000) := by simp only [q11EdgeS005G037082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (690670011401458990954349657763480025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 690670011401458990954349657763480025000000 < (13139396205194822116934420365048928628358201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F04LogPositive.lo = N3.frac (3238840398827) (1099511627776) := by simp only [q11EdgeS005G037082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082F04LogPositive.hi = N3.frac (3238840398829) (1099511627776) := by simp only [q11EdgeS005G037082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082F04LogValue.lo = N3.frac (3238840398827) (1099511627776) := by simp only [q11EdgeS005G037082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082F04LogValue.hi = N3.frac (3238840398829) (1099511627776) := by simp only [q11EdgeS005G037082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3238840398827 : Int) * 1099511627776 = (3238840398827 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082F04LogPositive.lo = q11EdgeS005G037082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3238840398829 : Int) * 1099511627776 = (3238840398829 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082F04LogPositive.hi = q11EdgeS005G037082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082F04AtanMagnitude : Rat := ((3622958469273292632149 : Rat) / 116482338213750000000)
def q11EdgeS005G037082F04AtanReduced : Rat := ((116482338213750000000 : Rat) / 3622958469273292632149)
def q11EdgeS005G037082F04AtanRatio : Rat := ((116482338213750000000 : Rat) / 3622958469273292632149)
def q11EdgeS005G037082F04AtanDown : Rat := ((35350580577 : Rat) / 1099511627776)
def q11EdgeS005G037082F04AtanUp : Rat := ((17675290289 : Rat) / 549755813888)
def q11EdgeS005G037082F04AtanIndex : Nat := 0
theorem q11EdgeS005G037082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082F04AtanArgument = q11EdgeS005G037082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082F04AtanArgument = N3.frac (3622958469273292632149) (116482338213750000000) := by simp only [q11EdgeS005G037082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 116482338213750000000 ≤ (3622958469273292632149 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G037082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G037082F04AtanMagnitude = N3.frac (3622958469273292632149) (116482338213750000000) := by simp only [q11EdgeS005G037082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3622958469273292632149 : Int) * 116482338213750000000 = (3622958469273292632149 : Int) * 116482338213750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082F04AtanArgument = q11EdgeS005G037082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G037082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082F04AtanMagnitude = q11EdgeS005G037082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G037082F04AtanMagnitude = N3.frac (3622958469273292632149) (116482338213750000000) := by simp only [q11EdgeS005G037082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 116482338213750000000 < (3622958469273292632149 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (116482338213750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 116482338213750000000 * (3622958469273292632149 : Int) = (116482338213750000000 : Int) * 1 * (3622958469273292632149 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082F04AtanMagnitude) = N3.frac (116482338213750000000) (3622958469273292632149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082F04AtanReduced = N3.frac (116482338213750000000) (3622958469273292632149) := by simp only [q11EdgeS005G037082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (116482338213750000000 : Int) * 3622958469273292632149 = (116482338213750000000 : Int) * 3622958469273292632149 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082F04AtanMagnitude) = q11EdgeS005G037082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082F04AtanIndex_exact : atIdx q11EdgeS005G037082F04AtanReduced = q11EdgeS005G037082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G037082F04AtanReduced = N3.frac (116482338213750000000) (3622958469273292632149) := by simp only [q11EdgeS005G037082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3622958469273292632149 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (116482338213750000000 : Int) * 8 < (1 : Int) * 3622958469273292632149 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082F04AtanIndex]
theorem q11EdgeS005G037082F04AtanRatio_exact : (q11EdgeS005G037082F04AtanReduced - (q11EdgeS005G037082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082F04AtanReduced * ((q11EdgeS005G037082F04AtanIndex : Rat) / 4)) = q11EdgeS005G037082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G037082F04AtanReduced = N3.frac (116482338213750000000) (3622958469273292632149) := by simp only [q11EdgeS005G037082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((116482338213750000000 : Int) * 1 - (0 : Int) * 3622958469273292632149) * (3622958469273292632149 : Int) = (116482338213750000000 : Int) * 3622958469273292632149 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082F04AtanReduced - ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (116482338213750000000) (3622958469273292632149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (116482338213750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3622958469273292632149 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082F04AtanReduced * ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082F04AtanReduced * ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116482338213750000000 : Int) * 1 * (3622958469273292632149 : Int) = (116482338213750000000 : Int) * 3622958469273292632149 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082F04AtanReduced - ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F04AtanReduced * ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116482338213750000000) (3622958469273292632149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082F04AtanRatio = N3.frac (116482338213750000000) (3622958469273292632149) := by simp only [q11EdgeS005G037082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3622958469273292632149 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116482338213750000000 : Int) * 3622958469273292632149 = (116482338213750000000 : Int) * 3622958469273292632149 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082F04AtanReduced - ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082F04AtanReduced * ((q11EdgeS005G037082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082F04AtanDown_exact : rdn q11EdgeS005G037082F04AtanRatio = q11EdgeS005G037082F04AtanDown := by
  have hBridge1 : q11EdgeS005G037082F04AtanRatio = N3.frac (116482338213750000000) (3622958469273292632149) := by simp only [q11EdgeS005G037082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3622958469273292632149 : Nat) := by decide +kernel
  have hInt3 : (35350580577 : Int) * 3622958469273292632149 ≤ (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 < ((35350580577 : Int)+1) * 3622958469273292632149 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082F04AtanRatio) = N3.frac (35350580577) 1099511627776 := root129_rdn_cert (35350580577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35350580577 : Int) * 1099511627776 = (35350580577 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082F04AtanRatio) = q11EdgeS005G037082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082F04AtanUp_exact : rup q11EdgeS005G037082F04AtanRatio = q11EdgeS005G037082F04AtanUp := by
  have hBridge1 : q11EdgeS005G037082F04AtanRatio = N3.frac (116482338213750000000) (3622958469273292632149) := by simp only [q11EdgeS005G037082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3622958469273292632149 : Nat) := by decide +kernel
  have hInt3 : ((35350580578 : Int)-1) * 3622958469273292632149 < (116482338213750000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (116482338213750000000 : Int) * 1099511627776 ≤ (35350580578 : Int) * 3622958469273292632149 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082F04AtanRatio) = N3.frac (35350580578) 1099511627776 := root129_rup_cert (35350580578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082F04AtanUp = N3.frac (17675290289) (549755813888) := by simp only [q11EdgeS005G037082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (35350580578 : Int) * 549755813888 = (17675290289 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082F04AtanRatio) = q11EdgeS005G037082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082F04AtanH0 : Rat := ((993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G037082F04AtanH1 : Rat := ((821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G037082F04AtanH2 : Rat := ((135946853488462111749848615691295495023748754518760941458989421017614480157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G037082F04AtanH3 : Rat := ((16063603632180271175472400404773442475128396504711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G037082F04AtanH4 : Rat := ((13286937043836742194891575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G037082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082F04AtanP1 : Rat := ((1249663547130969652929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G037082F04AtanP2 : Rat := ((1561658981027957211074379208314342718279041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G037082F04AtanP3 : Rat := ((1951548301640332649294123753865427652415271368764191423944961089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G037082F04AtanP4 : Rat := ((2438778773025277620516815504978583745672080817466391801180437729694112536824739879681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G037082F04AtanP5 : Rat := ((3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G037082F04AtanP6 : Rat := ((3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G037082F04AtanH6_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 6 0 = q11EdgeS005G037082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082F04AtanH5_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 5 1 = q11EdgeS005G037082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1249663547130969652929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH6)) = q11EdgeS005G037082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F04AtanDown ^ 2) 5 0 q11EdgeS005G037082F04AtanH6 q11EdgeS005G037082F04AtanH5 q11EdgeS005G037082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_432b23cc42f958d0 : q11EdgeS005G037082F04AtanH4 = N3.frac (13286937043836742194891575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanH4_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 4 2 = q11EdgeS005G037082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH4 = N3.frac (13286937043836742194891575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_432b23cc42f958d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1249663547130969652929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1249663547130969652929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH5) = N3.frac (-1249663547130969652929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1249663547130969652929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286937043836742194891575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH5)) = N3.frac (13286937043836742194891575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286937043836742194891575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286937043836742194891575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH5)) = q11EdgeS005G037082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F04AtanDown ^ 2) 4 1 q11EdgeS005G037082F04AtanH5 q11EdgeS005G037082F04AtanH4 q11EdgeS005G037082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dd0187ca6a389d7 : q11EdgeS005G037082F04AtanH3 = N3.frac (16063603632180271175472400404773442475128396504711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanH3_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 3 3 = q11EdgeS005G037082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH3 = N3.frac (16063603632180271175472400404773442475128396504711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dd0187ca6a389d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F04AtanH4 = N3.frac (13286937043836742194891575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_432b23cc42f958d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1249663547130969652929 : Int) * (13286937043836742194891575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1844911208522989252590393586524391583837352575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH4) = N3.frac (-1844911208522989252590393586524391583837352575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1844911208522989252590393586524391583837352575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16063603632180271175472400404773442475128396504711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH4)) = N3.frac (16063603632180271175472400404773442475128396504711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16063603632180271175472400404773442475128396504711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16063603632180271175472400404773442475128396504711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH4)) = q11EdgeS005G037082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F04AtanDown ^ 2) 3 2 q11EdgeS005G037082F04AtanH4 q11EdgeS005G037082F04AtanH3 q11EdgeS005G037082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c38a25c78a18e8d3 : q11EdgeS005G037082F04AtanH2 = N3.frac (135946853488462111749848615691295495023748754518760941458989421017614480157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanH2_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 2 4 = q11EdgeS005G037082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH2 = N3.frac (135946853488462111749848615691295495023748754518760941458989421017614480157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c38a25c78a18e8d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F04AtanH3 = N3.frac (16063603632180271175472400404773442475128396504711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dd0187ca6a389d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1249663547130969652929 : Int) * (16063603632180271175472400404773442475128396504711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-20074099894696325613058373181846138993501108132343663274851296383448519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH3) = N3.frac (-20074099894696325613058373181846138993501108132343663274851296383448519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-20074099894696325613058373181846138993501108132343663274851296383448519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135946853488462111749848615691295495023748754518760941458989421017614480157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH3)) = N3.frac (135946853488462111749848615691295495023748754518760941458989421017614480157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135946853488462111749848615691295495023748754518760941458989421017614480157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135946853488462111749848615691295495023748754518760941458989421017614480157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH3)) = q11EdgeS005G037082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F04AtanDown ^ 2) 2 3 q11EdgeS005G037082F04AtanH3 q11EdgeS005G037082F04AtanH2 q11EdgeS005G037082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73753f96b7cf2393 : q11EdgeS005G037082F04AtanH1 = N3.frac (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanH1_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 1 5 = q11EdgeS005G037082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH1 = N3.frac (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73753f96b7cf2393
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F04AtanH2 = N3.frac (135946853488462111749848615691295495023748754518760941458989421017614480157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c38a25c78a18e8d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1249663547130969652929 : Int) * (135946853488462111749848615691295495023748754518760941458989421017614480157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-169887827151685798362599693479668271401878792198388697140518215826353592109317363340687047429853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH2) = N3.frac (-169887827151685798362599693479668271401878792198388697140518215826353592109317363340687047429853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-169887827151685798362599693479668271401878792198388697140518215826353592109317363340687047429853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH2)) = N3.frac (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH2)) = q11EdgeS005G037082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F04AtanDown ^ 2) 1 4 q11EdgeS005G037082F04AtanH2 q11EdgeS005G037082F04AtanH1 q11EdgeS005G037082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d39c533e6e291902 : q11EdgeS005G037082F04AtanH0 = N3.frac (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanH0_exact : hsum (-q11EdgeS005G037082F04AtanDown ^ 2) 0 6 = q11EdgeS005G037082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge8 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (-1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082F04AtanH0 = N3.frac (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d39c533e6e291902
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082F04AtanH1 = N3.frac (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73753f96b7cf2393
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1249663547130969652929 : Int) * (821845345348095324326995557794838559307835604730716150338189464364075533649218659668818342328292201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-342343389820259184111380948641818583675571491133603445301192606770216130292669276786100001220496526244127495447422502243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH1) = N3.frac (-342343389820259184111380948641818583675571491133603445301192606770216130292669276786100001220496526244127495447422502243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-342343389820259184111380948641818583675571491133603445301192606770216130292669276786100001220496526244127495447422502243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH1)) = N3.frac (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082F04AtanDown ^ 2)) * q11EdgeS005G037082F04AtanH1)) = q11EdgeS005G037082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082F04AtanDown ^ 2) 0 5 q11EdgeS005G037082F04AtanH1 q11EdgeS005G037082F04AtanH0 q11EdgeS005G037082F04AtanH1_exact hBridge33
theorem q11EdgeS005G037082F04AtanP0_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e104ea715af603bd : q11EdgeS005G037082F04AtanP1 = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanP1_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP1 = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e104ea715af603bd
  have hBridge2 : q11EdgeS005G037082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge10 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1249663547130969652929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F04AtanP0 * (q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1249663547130969652929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1249663547130969652929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F04AtanP0 * (q11EdgeS005G037082F04AtanDown ^ 2)) = q11EdgeS005G037082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04AtanDown ^ 2) 0 q11EdgeS005G037082F04AtanP0 q11EdgeS005G037082F04AtanP1 q11EdgeS005G037082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_265f8c96a60b0f95 : q11EdgeS005G037082F04AtanP2 = N3.frac (1561658981027957211074379208314342718279041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanP2_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP2 = N3.frac (1561658981027957211074379208314342718279041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_265f8c96a60b0f95
  have hBridge2 : q11EdgeS005G037082F04AtanP1 = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e104ea715af603bd
  have hBridge3 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge10 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1249663547130969652929 : Int) * (1249663547130969652929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1561658981027957211074379208314342718279041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F04AtanP1 * (q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (1561658981027957211074379208314342718279041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1561658981027957211074379208314342718279041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1561658981027957211074379208314342718279041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F04AtanP1 * (q11EdgeS005G037082F04AtanDown ^ 2)) = q11EdgeS005G037082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04AtanDown ^ 2) 1 q11EdgeS005G037082F04AtanP1 q11EdgeS005G037082F04AtanP2 q11EdgeS005G037082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba17839cf969ce18 : q11EdgeS005G037082F04AtanP3 = N3.frac (1951548301640332649294123753865427652415271368764191423944961089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanP3_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP3 = N3.frac (1951548301640332649294123753865427652415271368764191423944961089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba17839cf969ce18
  have hBridge2 : q11EdgeS005G037082F04AtanP2 = N3.frac (1561658981027957211074379208314342718279041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_265f8c96a60b0f95
  have hBridge3 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge10 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1561658981027957211074379208314342718279041 : Int) * (1249663547130969652929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1951548301640332649294123753865427652415271368764191423944961089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F04AtanP2 * (q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (1951548301640332649294123753865427652415271368764191423944961089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1951548301640332649294123753865427652415271368764191423944961089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1951548301640332649294123753865427652415271368764191423944961089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F04AtanP2 * (q11EdgeS005G037082F04AtanDown ^ 2)) = q11EdgeS005G037082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04AtanDown ^ 2) 2 q11EdgeS005G037082F04AtanP2 q11EdgeS005G037082F04AtanP3 q11EdgeS005G037082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51ca3d428325490d : q11EdgeS005G037082F04AtanP4 = N3.frac (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanP4_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP4 = N3.frac (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51ca3d428325490d
  have hBridge2 : q11EdgeS005G037082F04AtanP3 = N3.frac (1951548301640332649294123753865427652415271368764191423944961089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba17839cf969ce18
  have hBridge3 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge10 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1951548301640332649294123753865427652415271368764191423944961089 : Int) * (1249663547130969652929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F04AtanP3 * (q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F04AtanP3 * (q11EdgeS005G037082F04AtanDown ^ 2)) = q11EdgeS005G037082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04AtanDown ^ 2) 3 q11EdgeS005G037082F04AtanP3 q11EdgeS005G037082F04AtanP4 q11EdgeS005G037082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_183ed6d39cb21402 : q11EdgeS005G037082F04AtanP5 = N3.frac (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanP5_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP5 = N3.frac (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_183ed6d39cb21402
  have hBridge2 : q11EdgeS005G037082F04AtanP4 = N3.frac (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51ca3d428325490d
  have hBridge3 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge10 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2438778773025277620516815504978583745672080817466391801180437729694112536824739879681 : Int) * (1249663547130969652929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F04AtanP4 * (q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F04AtanP4 * (q11EdgeS005G037082F04AtanDown ^ 2)) = q11EdgeS005G037082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04AtanDown ^ 2) 4 q11EdgeS005G037082F04AtanP4 q11EdgeS005G037082F04AtanP5 q11EdgeS005G037082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f63ce945f565417a : q11EdgeS005G037082F04AtanP6 = N3.frac (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanP6_exact : (q11EdgeS005G037082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G037082F04AtanP6 = N3.frac (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f63ce945f565417a
  have hBridge2 : q11EdgeS005G037082F04AtanP5 = N3.frac (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_183ed6d39cb21402
  have hBridge3 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35350580577 : Int) * (35350580577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1249663547130969652929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082F04AtanDown ^ 2) = (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanDown) := pow_two q11EdgeS005G037082F04AtanDown
  have hBridge10 : (q11EdgeS005G037082F04AtanDown ^ 2) = N3.frac (1249663547130969652929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3047652932166482361388496714399091418948489397974343962063676535624704999747907191677115602249525789235649 : Int) * (1249663547130969652929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082F04AtanP5 * (q11EdgeS005G037082F04AtanDown ^ 2)) = N3.frac (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082F04AtanP5 * (q11EdgeS005G037082F04AtanDown ^ 2)) = q11EdgeS005G037082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082F04AtanDown ^ 2) 5 q11EdgeS005G037082F04AtanP5 q11EdgeS005G037082F04AtanP6 q11EdgeS005G037082F04AtanP5_exact hBridge19
def q11EdgeS005G037082F04AtanSeries : QI := ⟨((42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Rat) / (385 * 2 ^ 520)), ((42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G037082F04AtanShifted : QI := ⟨((42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Rat) / (385 * 2 ^ 520)), ((42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G037082F04AtanPositive : QI := ⟨((38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071 : Rat) / (7343292236328125 * 2 ^ 520)), ((38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G037082F04AtanValue : QI := ⟨((1691770418653 : Rat) / 1099511627776), ((1691770418655 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_168f199e5b91953e : q11EdgeS005G037082F04AtanSeries.lo = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69fe215f6f94a5c1 : q11EdgeS005G037082F04AtanSeries.hi = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanSeries_exact : atser q11EdgeS005G037082F04AtanRatio = q11EdgeS005G037082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082F04AtanRatio q11EdgeS005G037082F04AtanDown q11EdgeS005G037082F04AtanUp q11EdgeS005G037082F04AtanH0 q11EdgeS005G037082F04AtanP6 q11EdgeS005G037082F04AtanSeries
    q11EdgeS005G037082F04AtanDown_exact q11EdgeS005G037082F04AtanUp_exact q11EdgeS005G037082F04AtanH0_exact q11EdgeS005G037082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04AtanDown = N3.frac (35350580577) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082F04AtanUp = N3.frac (17675290289) (549755813888) := by simp only [q11EdgeS005G037082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082F04AtanH0 = N3.frac (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d39c533e6e291902
  have hBridge7 : q11EdgeS005G037082F04AtanP6 = N3.frac (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f63ce945f565417a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35350580577 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (35350580577 : Int) * (993823859673639547833417500272517753033261158748117448994502659661379118346191190655627361011632568576578593714060362447517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (35132250430738135758539071116665558287265284753409714327739853900400390058042250666319324483927585349783819772062236540542774642077309 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanH0) = N3.frac (35132250430738135758539071116665558287265284753409714327739853900400390058042250666319324483927585349783819772062236540542774642077309) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35350580577 : Int) * (3808540773635266789019578024031666321398338111297139081212063443727387169282092524993027599624238484702626752458030753724065921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (134634127499183415834128651769069862694169130717299509079962795591921105349382551047935408523701537475744588896323448970266635164370216417 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) = N3.frac (134634127499183415834128651769069862694169130717299509079962795591921105349382551047935408523701537475744588896323448970266635164370216417) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (134634127499183415834128651769069862694169130717299509079962795591921105349382551047935408523701537475744588896323448970266635164370216417 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10356471346091031987240665520697681745705317747484577621535599660917008103798657772918108347977041344288045299717188382328202704951555109 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) / (13 : Rat)) = N3.frac (10356471346091031987240665520697681745705317747484577621535599660917008103798657772918108347977041344288045299717188382328202704951555109) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((35132250430738135758539071116665558287265284753409714327739853900400390058042250666319324483927585349783819772062236540542774642077309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (10356471346091031987240665520697681745705317747484577621535599660917008103798657772918108347977041344288045299717188382328202704951555109 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanH0) - ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) / (13 : Rat))) = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((35132250430738135758539071116665558287265284753409714327739853900400390058042250666319324483927585349783819772062236540542774642077309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (10356471346091031987240665520697681745705317747484577621535599660917008103798657772918108347977041344288045299717188382328202704951555109 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (42472284646886509638227550933206868401197574675485793384246340755122018477919180371457899620990232132586380850974070283334717411959105212519885541862700477349 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanH0) + ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) / (13 : Rat))) = N3.frac (42472284646886509638227550933206868401197574675485793384246340755122018477919180371457899620990232132586380850974070283334717411959105212519885541862700477349) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17675290289 : Int) * 1099511627776 - (35350580577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082F04AtanUp - q11EdgeS005G037082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((42472284646886509638227550933206868401197574675485793384246340755122018477919180371457899620990232132586380850974070283334717411959105212519885541862700477349 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanH0) + ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F04AtanUp - q11EdgeS005G037082F04AtanDown)) = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082F04AtanSeries.lo = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168f199e5b91953e
  have hBridge52 : q11EdgeS005G037082F04AtanSeries.hi = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69fe215f6f94a5c1
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanH0) - ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) / (13 : Rat))) = q11EdgeS005G037082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanH0) + ((q11EdgeS005G037082F04AtanDown * q11EdgeS005G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G037082F04AtanUp - q11EdgeS005G037082F04AtanDown)) = q11EdgeS005G037082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c7b9134f34b4707 : q11EdgeS005G037082F04AtanShifted.lo = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38c4ff2fe0305fea : q11EdgeS005G037082F04AtanShifted.hi = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanShifted_exact : atanS q11EdgeS005G037082F04AtanReduced = q11EdgeS005G037082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082F04AtanReduced q11EdgeS005G037082F04AtanRatio q11EdgeS005G037082F04AtanIndex q11EdgeS005G037082F04AtanSeries q11EdgeS005G037082F04AtanShifted
    q11EdgeS005G037082F04AtanIndex_exact q11EdgeS005G037082F04AtanRatio_exact q11EdgeS005G037082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04AtanSeries.lo = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168f199e5b91953e
  have hBridge5 : q11EdgeS005G037082F04AtanSeries.hi = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69fe215f6f94a5c1
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082F04AtanSeries.lo) = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082F04AtanSeries.hi) = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082F04AtanShifted.lo = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c7b9134f34b4707
  have hBridge17 : q11EdgeS005G037082F04AtanShifted.hi = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c4ff2fe0305fea
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082F04AtanSeries.lo) = q11EdgeS005G037082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082F04AtanSeries.hi) = q11EdgeS005G037082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f4e189639065bee : q11EdgeS005G037082F04AtanPositive.lo = N3.frac (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60d363430bbfd2a9 : q11EdgeS005G037082F04AtanPositive.hi = N3.frac (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082F04AtanPositive_exact : atanP q11EdgeS005G037082F04AtanMagnitude = q11EdgeS005G037082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082F04AtanMagnitude q11EdgeS005G037082F04AtanReduced q11EdgeS005G037082F04AtanShifted q11EdgeS005G037082F04AtanPositive
    q11EdgeS005G037082F04AtanReduced_exact q11EdgeS005G037082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04AtanMagnitude = N3.frac (3622958469273292632149) (116482338213750000000) := by simp only [q11EdgeS005G037082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 116482338213750000000 < (3622958469273292632149 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082F04AtanShifted.lo = N3.frac (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c7b9134f34b4707
  have hBridge24 : q11EdgeS005G037082F04AtanShifted.hi = N3.frac (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c4ff2fe0305fea
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (42472284648088382830099207942288783334667943703199003669172354648202793907374948490903509384736549982265825259870603651816458961773852683156411531705622195109 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F04AtanShifted.hi) = N3.frac (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (42472284646886509630253067996716773771022262224548578440053246089558893709336768632551803381065265647439437423031748448232922531176870158127169459050003043419 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F04AtanShifted.lo) = N3.frac (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082F04AtanPositive.lo = N3.frac (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f4e189639065bee
  have hBridge46 : q11EdgeS005G037082F04AtanPositive.hi = N3.frac (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60d363430bbfd2a9
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082F04AtanShifted.hi) = q11EdgeS005G037082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082F04AtanShifted.lo) = q11EdgeS005G037082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082F04AtanValue_exact : atanI q11EdgeS005G037082F04AtanArgument = q11EdgeS005G037082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082F04AtanArgument q11EdgeS005G037082F04AtanMagnitude q11EdgeS005G037082F04AtanPositive q11EdgeS005G037082F04AtanValue
    q11EdgeS005G037082F04AtanMagnitude_exact q11EdgeS005G037082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04AtanArgument = N3.frac (3622958469273292632149) (116482338213750000000) := by simp only [q11EdgeS005G037082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (116482338213750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 116482338213750000000 ≤ (3622958469273292632149 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G037082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082F04AtanPositive.lo = N3.frac (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f4e189639065bee
  have hBridge10 : q11EdgeS005G037082F04AtanPositive.hi = N3.frac (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60d363430bbfd2a9
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1691770418653 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13178401732124194500989561652538856759816533398252916235797133974214257234427577754765443251452582610251679736431134603266749803255558604688157177883104019146262809826820096 rfl
  have hInt13 : (38781996020911387826204177365764078788036154072059004497421171223549302445680815252878157347351366751711565790350887500075067927657477819460142135433119364660904620558673071 : Int) * 1099511627776 < ((1691770418653 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12026705948676097898111999013033656712251610356278682643224209560125972997888416317835736459456879399810147731351077943504223072147758921822472484555091180853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS005G037082F04AtanPositive.lo) = N3.frac (1691770418653) 1099511627776 := root129_rdn_cert (1691770418653 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1691770418655 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13178402037927767765180759581717611367623596597883956120246548620538948301576150656958502799867862780212479347922692029001451460948306384225522097916239886716909856564969471 rfl
  have hInt17 : (38781996020934311738375608100273503406076539528101604484465332830052442545293630174024889512071740444891542282106859508069704160611718291317021789098763942094673894359145297 : Int) * 1099511627776 ≤ (1691770418655 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12026705642872524633920801083854902104444547156647642758774794913801281930739843415642676911041599229849348119859520517769521414455011142285107564521955313283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS005G037082F04AtanPositive.hi) = N3.frac (1691770418655) 1099511627776 := root129_rup_cert (1691770418655 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G037082F04AtanValue.lo = N3.frac (1691770418653) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G037082F04AtanValue.hi = N3.frac (1691770418655) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1691770418653 : Int) * 1099511627776 = (1691770418653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G037082F04AtanPositive.lo) = q11EdgeS005G037082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1691770418655 : Int) * 1099511627776 = (1691770418655 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G037082F04AtanPositive.hi) = q11EdgeS005G037082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G037082F04 : EV := ⟨⟨((1251807659483 : Rat) / 549755813888), ((625903829743 : Rat) / 274877906944)⟩, ⟨((3238840398827 : Rat) / 2199023255552), ((3238840398829 : Rat) / 2199023255552)⟩, ⟨((1691770418653 : Rat) / 1099511627776), ((1691770418655 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082F04AtU_exact : edge q11EdgeS005G037082F04U q11EdgeS005G037082Y = q11EdgeS005G037082F04 := by
  refine q11Edge082_exact q11EdgeS005G037082F04U q11EdgeS005G037082Y q11EdgeS005G037082F04LogArgument q11EdgeS005G037082F04AtanArgument q11EdgeS005G037082F04LogValue q11EdgeS005G037082F04AtanValue q11EdgeS005G037082F04
    q11EdgeS005G037082F04LogArgument_exact q11EdgeS005G037082F04AtanArgument_exact q11EdgeS005G037082F04LogValue_exact q11EdgeS005G037082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082F04U = N3.frac (3622958469273292632149) (831065587905948005000) := by simp only [q11EdgeS005G037082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (831065587905948005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 831065587905948005000 ≤ (3622958469273292632149 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G037082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082F04LogValue.lo = N3.frac (3238840398827) (1099511627776) := by simp only [q11EdgeS005G037082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082F04LogValue.hi = N3.frac (3238840398829) (1099511627776) := by simp only [q11EdgeS005G037082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3238840398827 : Int) * (2199023255552 : Int) = (3238840398827 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) = N3.frac (3238840398827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3238840398829 : Int) * (2199023255552 : Int) = (3238840398829 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) = N3.frac (3238840398829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082F04AtanValue.lo = N3.frac (1691770418653) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082F04AtanValue.hi = N3.frac (1691770418655) (1099511627776) := by simp only [q11EdgeS005G037082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3238840398827 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1039817143275 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) - (1 : Rat)) = N3.frac (1039817143275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (73101302187766984813597582950400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3622958469273292632149 : Int) * (1039817143275 : Int) * (73101302187766984813597582950400 : Int) = (150688573028948880400571144165919 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) - (1 : Rat))) = N3.frac (150688573028948880400571144165919) (73101302187766984813597582950400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (1691770418653 : Int) * (11422078466838591377124622336 : Int) = (2463267176069452221263484375 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.lo) = N3.frac (2463267176069452221263484375) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (73101302187766984813597582950400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (73101302187766984813597582950400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((150688573028948880400571144165919 : Int) * 11422078466838591377124622336 + (2463267176069452221263484375 : Int) * 73101302187766984813597582950400) * (73101302187766984813597582950400 : Int) = (166453482955793374616657444165919 : Int) * 73101302187766984813597582950400 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.lo)) = N3.frac (166453482955793374616657444165919) (73101302187766984813597582950400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3238840398829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1039817143277 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) - (1 : Rat)) = N3.frac (1039817143277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3622958469273292632149 : Int) * (1039817143277 : Int) * (1827532554694174620339939573760000 : Int) = (3767214325730967926952825189412273 : Int) * 831065587905948005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) - (1 : Rat))) = N3.frac (3767214325730967926952825189412273) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (1691770418655 : Int) * (11422078466838591377124622336 : Int) = (2463267176072364279718828125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.hi) = N3.frac (2463267176072364279718828125) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1827532554694174620339939573760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3767214325730967926952825189412273 : Int) * 11422078466838591377124622336 + (2463267176072364279718828125 : Int) * 1827532554694174620339939573760000) * (1827532554694174620339939573760000 : Int) = (4161337073902546211707837689412273 : Int) * 1827532554694174620339939573760000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.hi)) = N3.frac (4161337073902546211707837689412273) (1827532554694174620339939573760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (73101302187766984813597582950400 : Nat) := by decide +kernel
  have hInt79 : (2503615318966 : Int) * 73101302187766984813597582950400 ≤ (166453482955793374616657444165919 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (166453482955793374616657444165919 : Int) * 1099511627776 < ((2503615318966 : Int)+1) * 73101302187766984813597582950400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.lo))) = N3.frac (2503615318966) 1099511627776 := root129_rdn_cert (2503615318966 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1827532554694174620339939573760000 : Nat) := by decide +kernel
  have hInt83 : ((2503615318972 : Int)-1) * 1827532554694174620339939573760000 < (4161337073902546211707837689412273 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4161337073902546211707837689412273 : Int) * 1099511627776 ≤ (2503615318972 : Int) * 1827532554694174620339939573760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.hi))) = N3.frac (2503615318972) 1099511627776 := root129_rup_cert (2503615318972 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082F04.g.lo = N3.frac (1251807659483) (549755813888) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2503615318966 : Int) * 549755813888 = (1251807659483 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.lo))) = q11EdgeS005G037082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082F04.g.hi = N3.frac (625903829743) (274877906944) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2503615318972 : Int) * 274877906944 = (625903829743 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082F04AtanValue.hi))) = q11EdgeS005G037082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082F04.l.lo = N3.frac (3238840398827) (2199023255552) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3238840398827 : Int) * 2199023255552 = (3238840398827 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.lo) = q11EdgeS005G037082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082F04.l.hi = N3.frac (3238840398829) (2199023255552) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3238840398829 : Int) * 2199023255552 = (3238840398829 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082F04LogValue.hi) = q11EdgeS005G037082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082F04.a.lo = N3.frac (1691770418653) (1099511627776) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1691770418653 : Int) * 1099511627776 = (1691770418653 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082F04AtanValue.lo = q11EdgeS005G037082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082F04.a.hi = N3.frac (1691770418655) (1099511627776) := by simp only [q11EdgeS005G037082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1691770418655 : Int) * 1099511627776 = (1691770418655 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082F04AtanValue.hi = q11EdgeS005G037082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082F04_exact : edge (q11EdgeS005G037082X + frequencyEdge 4) q11EdgeS005G037082Y = q11EdgeS005G037082F04 := by
  rw [q11EdgeS005G037082F04U_exact]
  exact q11EdgeS005G037082F04AtU_exact

end Li2Lean.P0.Q11Data
end
