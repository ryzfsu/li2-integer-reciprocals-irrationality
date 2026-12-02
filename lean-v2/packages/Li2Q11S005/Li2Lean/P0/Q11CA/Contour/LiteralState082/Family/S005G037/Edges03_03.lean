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

def q11EdgeS005G037082P03U : Rat := ((-159063167186172723369 : Rat) / 207766396976487001250)
def q11EdgeS005G037082P03LogArgument : Rat := ((26149099600030237732129448578880198710161 : Rat) / 43166875712591186934646853610217501562500)
def q11EdgeS005G037082P03AtanArgument : Rat := ((-53021055728724241123 : Rat) / 9706861517812500000)
theorem q11EdgeS005G037082P03U_exact : q11EdgeS005G037082X - pinnedEdge 3 = q11EdgeS005G037082P03U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (20 : Int) * 831065587905948005000) * (207766396976487001250 : Int) = (-159063167186172723369 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 3) = N3.frac (-159063167186172723369) (207766396976487001250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P03U = N3.frac (-159063167186172723369) (207766396976487001250) := by simp only [q11EdgeS005G037082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-159063167186172723369 : Int) * 207766396976487001250 = (-159063167186172723369 : Int) * 207766396976487001250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 3) = q11EdgeS005G037082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P03LogArgument_exact : q11EdgeS005G037082P03U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P03LogArgument := by
  have hBridge1 : q11EdgeS005G037082P03U = N3.frac (-159063167186172723369) (207766396976487001250) := by simp only [q11EdgeS005G037082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-159063167186172723369 : Int) * (-159063167186172723369 : Int) * (43166875712591186934646853610217501562500 : Int) = (25301091155296335010836382172630198710161 : Int) * 207766396976487001250 * 207766396976487001250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03U * q11EdgeS005G037082P03U) = N3.frac (25301091155296335010836382172630198710161) (43166875712591186934646853610217501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03U ^ 2) = (q11EdgeS005G037082P03U * q11EdgeS005G037082P03U) := pow_two q11EdgeS005G037082P03U
  have hBridge8 : (q11EdgeS005G037082P03U ^ 2) = N3.frac (25301091155296335010836382172630198710161) (43166875712591186934646853610217501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((25301091155296335010836382172630198710161 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 43166875712591186934646853610217501562500) * (43166875712591186934646853610217501562500 : Int) = (26149099600030237732129448578880198710161 : Int) * 43166875712591186934646853610217501562500 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P03U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P03LogArgument = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := by simp only [q11EdgeS005G037082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26149099600030237732129448578880198710161 : Int) * 43166875712591186934646853610217501562500 = (26149099600030237732129448578880198710161 : Int) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P03U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P03AtanArgument_exact : q11EdgeS005G037082P03U / q11EdgeS005G037082Y = q11EdgeS005G037082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P03U = N3.frac (-159063167186172723369) (207766396976487001250) := by simp only [q11EdgeS005G037082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9706861517812500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-159063167186172723369 : Int) * 166213117581189601 * (9706861517812500000 : Int) = (-53021055728724241123 : Int) * 207766396976487001250 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03U / q11EdgeS005G037082Y) = N3.frac (-53021055728724241123) (9706861517812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P03AtanArgument = N3.frac (-53021055728724241123) (9706861517812500000) := by simp only [q11EdgeS005G037082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9706861517812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9706861517812500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-53021055728724241123 : Int) * 9706861517812500000 = (-53021055728724241123 : Int) * 9706861517812500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P03U / q11EdgeS005G037082Y) = q11EdgeS005G037082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P03LogK : Int := -1
def q11EdgeS005G037082P03LogDown : Rat := ((1332097289483 : Rat) / 1099511627776)
def q11EdgeS005G037082P03LogUp : Rat := ((333024322371 : Rat) / 274877906944)
def q11EdgeS005G037082P03LogY : Rat := ((232585661707 : Rat) / 2431608917259)
theorem q11EdgeS005G037082P03LogK_exact : logRed q11EdgeS005G037082P03LogArgument = q11EdgeS005G037082P03LogK := by
  have hBridge1 : q11EdgeS005G037082P03LogArgument = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := by simp only [q11EdgeS005G037082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (43166875712591186934646853610217501562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-18435152375413401954637408131816943570559 : Int) * 26149099600030237732129448578880198710161 + (11167420102766622092927468222598440437564 : Int) * 43166875712591186934646853610217501562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P03LogArgument.num = (26149099600030237732129448578880198710161 : Int) ∧ q11EdgeS005G037082P03LogArgument.den = (43166875712591186934646853610217501562500 : Nat) := N3.canonical hInt2 (-18435152375413401954637408131816943570559) (11167420102766622092927468222598440437564) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 26149099600030237732129448578880198710161 := by decide +kernel
  have hInt6 : (26149099600030237732129448578880198710161 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 26149099600030237732129448578880198710161 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 43166875712591186934646853610217501562500 := by decide +kernel
  have hInt9 : (43166875712591186934646853610217501562500 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 43166875712591186934646853610217501562500 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26149099600030237732129448578880198710161 : Int) * 1 * (43166875712591186934646853610217501562500 : Int) = (26149099600030237732129448578880198710161 : Int) * 43166875712591186934646853610217501562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P03LogArgument / pow2z (0 : Int)) = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (43166875712591186934646853610217501562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (26149099600030237732129448578880198710161 : Int) * 3 ≤ (4 : Int) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (43166875712591186934646853610217501562500 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (26149099600030237732129448578880198710161 : Int) * 3 < (2 : Int) * 43166875712591186934646853610217501562500 := by decide +kernel
  have hBridge46 : (q11EdgeS005G037082P03LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 134 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26149099600030237732129448578880198710161 : Int) - (Nat.log2 43166875712591186934646853610217501562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G037082P03LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G037082P03LogDown_exact : rdn (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK) = q11EdgeS005G037082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G037082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G037082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G037082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G037082P03LogArgument = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := by simp only [q11EdgeS005G037082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (26149099600030237732129448578880198710161 : Int) * 2 * (21583437856295593467323426805108750781250 : Int) = (26149099600030237732129448578880198710161 : Int) * 43166875712591186934646853610217501562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK) = N3.frac (26149099600030237732129448578880198710161) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (21583437856295593467323426805108750781250 : Nat) := by decide +kernel
  have hInt18 : (1332097289483 : Int) * 21583437856295593467323426805108750781250 ≤ (26149099600030237732129448578880198710161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (26149099600030237732129448578880198710161 : Int) * 1099511627776 < ((1332097289483 : Int)+1) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK)) = N3.frac (1332097289483) 1099511627776 := root129_rdn_cert (1332097289483 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P03LogDown = N3.frac (1332097289483) (1099511627776) := by simp only [q11EdgeS005G037082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1332097289483 : Int) * 1099511627776 = (1332097289483 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK)) = q11EdgeS005G037082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G037082P03LogUp_exact : rup (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK) = q11EdgeS005G037082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G037082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G037082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G037082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G037082P03LogArgument = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := by simp only [q11EdgeS005G037082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (43166875712591186934646853610217501562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (26149099600030237732129448578880198710161 : Int) * 2 * (21583437856295593467323426805108750781250 : Int) = (26149099600030237732129448578880198710161 : Int) * 43166875712591186934646853610217501562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK) = N3.frac (26149099600030237732129448578880198710161) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (21583437856295593467323426805108750781250 : Nat) := by decide +kernel
  have hInt25 : ((1332097289484 : Int)-1) * 21583437856295593467323426805108750781250 < (26149099600030237732129448578880198710161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (26149099600030237732129448578880198710161 : Int) * 1099511627776 ≤ (1332097289484 : Int) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK)) = N3.frac (1332097289484) 1099511627776 := root129_rup_cert (1332097289484 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G037082P03LogUp = N3.frac (333024322371) (274877906944) := by simp only [q11EdgeS005G037082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1332097289484 : Int) * 274877906944 = (333024322371 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G037082P03LogArgument / pow2z q11EdgeS005G037082P03LogK)) = q11EdgeS005G037082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G037082P03LogY_exact : logCoordinate q11EdgeS005G037082P03LogDown = q11EdgeS005G037082P03LogY := by
  have hBridge1 : q11EdgeS005G037082P03LogDown = N3.frac (1332097289483) (1099511627776) := by simp only [q11EdgeS005G037082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1332097289483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (232585661707 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P03LogDown - (1 : Rat)) = N3.frac (232585661707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1332097289483 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2431608917259 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P03LogDown + (1 : Rat)) = N3.frac (2431608917259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (232585661707 : Int) * 1099511627776 * (2431608917259 : Int) = (232585661707 : Int) * 1099511627776 * (2431608917259 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P03LogDown - (1 : Rat)) / (q11EdgeS005G037082P03LogDown + (1 : Rat))) = N3.frac (232585661707) (2431608917259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P03LogDown = ((q11EdgeS005G037082P03LogDown - (1 : Rat)) / (q11EdgeS005G037082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P03LogDown = N3.frac (232585661707) (2431608917259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (232585661707 : Int) * 2431608917259 = (232585661707 : Int) * 2431608917259 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P03LogDown = q11EdgeS005G037082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P03LogH0 : Rat := ((132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932 : Rat) / 132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685)
def q11EdgeS005G037082P03LogH1 : Rat := ((7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303 : Rat) / 22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885)
def q11EdgeS005G037082P03LogH2 : Rat := ((762926888966668971380393949179566263661332864989268421002561843500172148192 : Rat) / 3789690988269051539937140103934776803932904658556633526580882516525387158085)
def q11EdgeS005G037082P03LogH3 : Rat := ((129106703163049956384391280521356139826620776320045 : Rat) / 897313868220945665338374741969692703117051078702399)
def q11EdgeS005G037082P03LogH4 : Rat := ((2426918740804203585340316 : Rat) / 21679980397142783129601297)
def q11EdgeS005G037082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P03LogP1 : Rat := ((54096090031683046153849 : Rat) / 5912721926493486308073081)
def q11EdgeS005G037082P03LogP2 : Rat := ((2926386956715957833429354114406925911777514801 : Rat) / 34960280580036844104092522414403611809755236832561)
def q11EdgeS005G037082P03LogP3 : Rat := ((158306092278049412407052756689223321619165098180058177806822720619049 : Rat) / 206710417541948265814753096578260552941794799557634555995320864537748390441)
def q11EdgeS005G037082P03LogP4 : Rat := ((8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601 : Rat) / 1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721)
def q11EdgeS005G037082P03LogP5 : Rat := ((463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249 : Rat) / 7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401)
def q11EdgeS005G037082P03LogP6 : Rat := ((25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401 : Rat) / 42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481)
theorem q11EdgeS005G037082P03LogH6_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 6 0 = q11EdgeS005G037082P03LogH6 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P03LogH5_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 5 1 = q11EdgeS005G037082P03LogH5 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54096090031683046153849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5912721926493486308073081 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH6)) = q11EdgeS005G037082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 5 0 q11EdgeS005G037082P03LogH6 q11EdgeS005G037082P03LogH5 q11EdgeS005G037082P03LogH6_exact hBridge32
theorem q11EdgeS005G037082P03LogH4_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 4 2 = q11EdgeS005G037082P03LogH4 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH4 = N3.frac (2426918740804203585340316) (21679980397142783129601297) := by simp only [q11EdgeS005G037082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65039941191428349388803891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54096090031683046153849 : Int) * (1 : Int) * (65039941191428349388803891 : Int) = (54096090031683046153849 : Int) * 5912721926493486308073081 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH5) = N3.frac (54096090031683046153849) (65039941191428349388803891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65039941191428349388803891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21679980397142783129601297 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65039941191428349388803891 + (54096090031683046153849 : Int) * 9) * (21679980397142783129601297 : Int) = (2426918740804203585340316 : Int) * 9 * 65039941191428349388803891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH5)) = N3.frac (2426918740804203585340316) (21679980397142783129601297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21679980397142783129601297 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21679980397142783129601297 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2426918740804203585340316 : Int) * 21679980397142783129601297 = (2426918740804203585340316 : Int) * 21679980397142783129601297 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH5)) = q11EdgeS005G037082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 4 1 q11EdgeS005G037082P03LogH5 q11EdgeS005G037082P03LogH4 q11EdgeS005G037082P03LogH5_exact hBridge32
theorem q11EdgeS005G037082P03LogH3_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 3 3 = q11EdgeS005G037082P03LogH3 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH3 = N3.frac (129106703163049956384391280521356139826620776320045) (897313868220945665338374741969692703117051078702399) := by simp only [q11EdgeS005G037082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P03LogH4 = N3.frac (2426918740804203585340316) (21679980397142783129601297) := by simp only [q11EdgeS005G037082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21679980397142783129601297 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128187695460135095048339248852813243302435868386057 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54096090031683046153849 : Int) * (2426918740804203585340316 : Int) * (128187695460135095048339248852813243302435868386057 : Int) = (131286814702123048007433095506128074883558276284 : Int) * 5912721926493486308073081 * 21679980397142783129601297 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH4) = N3.frac (131286814702123048007433095506128074883558276284) (128187695460135095048339248852813243302435868386057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128187695460135095048339248852813243302435868386057 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (897313868220945665338374741969692703117051078702399 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128187695460135095048339248852813243302435868386057 + (131286814702123048007433095506128074883558276284 : Int) * 7) * (897313868220945665338374741969692703117051078702399 : Int) = (129106703163049956384391280521356139826620776320045 : Int) * 7 * 128187695460135095048339248852813243302435868386057 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH4)) = N3.frac (129106703163049956384391280521356139826620776320045) (897313868220945665338374741969692703117051078702399) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (897313868220945665338374741969692703117051078702399 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (897313868220945665338374741969692703117051078702399 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (129106703163049956384391280521356139826620776320045 : Int) * 897313868220945665338374741969692703117051078702399 = (129106703163049956384391280521356139826620776320045 : Int) * 897313868220945665338374741969692703117051078702399 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH4)) = q11EdgeS005G037082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 3 2 q11EdgeS005G037082P03LogH4 q11EdgeS005G037082P03LogH3 q11EdgeS005G037082P03LogH4_exact hBridge32
theorem q11EdgeS005G037082P03LogH2_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 2 4 = q11EdgeS005G037082P03LogH2 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH2 = N3.frac (762926888966668971380393949179566263661332864989268421002561843500172148192) (3789690988269051539937140103934776803932904658556633526580882516525387158085) := by simp only [q11EdgeS005G037082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P03LogH3 = N3.frac (129106703163049956384391280521356139826620776320045) (897313868220945665338374741969692703117051078702399) := by simp only [q11EdgeS005G037082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (897313868220945665338374741969692703117051078702399 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (757938197653810307987428020786955360786580931711326705316176503305077431617 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54096090031683046153849 : Int) * (129106703163049956384391280521356139826620776320045 : Int) * (757938197653810307987428020786955360786580931711326705316176503305077431617 : Int) = (997738262571732678593185678522180574950386655588343137277068039018943315 : Int) * 5912721926493486308073081 * 897313868220945665338374741969692703117051078702399 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH3) = N3.frac (997738262571732678593185678522180574950386655588343137277068039018943315) (757938197653810307987428020786955360786580931711326705316176503305077431617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (757938197653810307987428020786955360786580931711326705316176503305077431617 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3789690988269051539937140103934776803932904658556633526580882516525387158085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 757938197653810307987428020786955360786580931711326705316176503305077431617 + (997738262571732678593185678522180574950386655588343137277068039018943315 : Int) * 5) * (3789690988269051539937140103934776803932904658556633526580882516525387158085 : Int) = (762926888966668971380393949179566263661332864989268421002561843500172148192 : Int) * 5 * 757938197653810307987428020786955360786580931711326705316176503305077431617 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH3)) = N3.frac (762926888966668971380393949179566263661332864989268421002561843500172148192) (3789690988269051539937140103934776803932904658556633526580882516525387158085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3789690988269051539937140103934776803932904658556633526580882516525387158085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3789690988269051539937140103934776803932904658556633526580882516525387158085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (762926888966668971380393949179566263661332864989268421002561843500172148192 : Int) * 3789690988269051539937140103934776803932904658556633526580882516525387158085 = (762926888966668971380393949179566263661332864989268421002561843500172148192 : Int) * 3789690988269051539937140103934776803932904658556633526580882516525387158085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH3)) = q11EdgeS005G037082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 2 3 q11EdgeS005G037082P03LogH3 q11EdgeS005G037082P03LogH2 q11EdgeS005G037082P03LogH3_exact hBridge32
theorem q11EdgeS005G037082P03LogH1_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 1 5 = q11EdgeS005G037082P03LogH1 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH1 = N3.frac (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303) (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885) := by simp only [q11EdgeS005G037082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P03LogH2 = N3.frac (762926888966668971380393949179566263661332864989268421002561843500172148192) (3789690988269051539937140103934776803932904658556633526580882516525387158085) := by simp only [q11EdgeS005G037082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3789690988269051539937140103934776803932904658556633526580882516525387158085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54096090031683046153849 : Int) * (762926888966668971380393949179566263661332864989268421002561843500172148192 : Int) * (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) = (41271361673132779511144619737924002327867281063374541217511656551256717852371661519743937659191008 : Int) * 5912721926493486308073081 * 3789690988269051539937140103934776803932904658556633526580882516525387158085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH2) = N3.frac (41271361673132779511144619737924002327867281063374541217511656551256717852371661519743937659191008) (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 + (41271361673132779511144619737924002327867281063374541217511656551256717852371661519743937659191008 : Int) * 3) * (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) = (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303 : Int) * 3 * 22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH2)) = N3.frac (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303) (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303 : Int) * 22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 = (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303 : Int) * 22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH2)) = q11EdgeS005G037082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 1 4 q11EdgeS005G037082P03LogH2 q11EdgeS005G037082P03LogH1 q11EdgeS005G037082P03LogH2_exact hBridge32
theorem q11EdgeS005G037082P03LogH0_exact : hsum (q11EdgeS005G037082P03LogY ^ 2) 0 6 = q11EdgeS005G037082P03LogH0 := by
  have hBridge1 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge8 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P03LogH0 = N3.frac (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932) (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685) := by simp only [q11EdgeS005G037082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P03LogH1 = N3.frac (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303) (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885) := by simp only [q11EdgeS005G037082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (54096090031683046153849 : Int) * (7510401028664196260160848925233943355691181888139340204096452376945627016674347476124467544019194303 : Int) * (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) = (406283330220663323092407434458520745151096222025230709107438268868351204356059743768545936457708388519515635164695962322247 : Int) * 5912721926493486308073081 * 22407389000973190441949112916488058060089943821227896988636822161183110896465927443814170819080009885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH1) = N3.frac (406283330220663323092407434458520745151096222025230709107438268868351204356059743768545936457708388519515635164695962322247) (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 + (406283330220663323092407434458520745151096222025230709107438268868351204356059743768545936457708388519515635164695962322247 : Int) * 1) * (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) = (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932 : Int) * 1 * 132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH1)) = N3.frac (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932) (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932 : Int) * 132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 = (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932 : Int) * 132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P03LogY ^ 2) * q11EdgeS005G037082P03LogH1)) = q11EdgeS005G037082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 0 5 q11EdgeS005G037082P03LogH1 q11EdgeS005G037082P03LogH0 q11EdgeS005G037082P03LogH1_exact hBridge32
theorem q11EdgeS005G037082P03LogP0_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P03LogP0 := by
  have hBridge1 : q11EdgeS005G037082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P03LogP1_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P03LogP1 := by
  have hBridge1 : q11EdgeS005G037082P03LogP1 = N3.frac (54096090031683046153849) (5912721926493486308073081) := by simp only [q11EdgeS005G037082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge10 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (54096090031683046153849 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 1 * 5912721926493486308073081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P03LogP0 * (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54096090031683046153849 : Int) * 5912721926493486308073081 = (54096090031683046153849 : Int) * 5912721926493486308073081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P03LogP0 * (q11EdgeS005G037082P03LogY ^ 2)) = q11EdgeS005G037082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 0 q11EdgeS005G037082P03LogP0 q11EdgeS005G037082P03LogP1 q11EdgeS005G037082P03LogP0_exact hBridge19
theorem q11EdgeS005G037082P03LogP2_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P03LogP2 := by
  have hBridge1 : q11EdgeS005G037082P03LogP2 = N3.frac (2926386956715957833429354114406925911777514801) (34960280580036844104092522414403611809755236832561) := by simp only [q11EdgeS005G037082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P03LogP1 = N3.frac (54096090031683046153849) (5912721926493486308073081) := by simp only [q11EdgeS005G037082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge10 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge9.trans hBridge8
  have hInt11 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34960280580036844104092522414403611809755236832561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54096090031683046153849 : Int) * (54096090031683046153849 : Int) * (34960280580036844104092522414403611809755236832561 : Int) = (2926386956715957833429354114406925911777514801 : Int) * 5912721926493486308073081 * 5912721926493486308073081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P03LogP1 * (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (2926386956715957833429354114406925911777514801) (34960280580036844104092522414403611809755236832561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34960280580036844104092522414403611809755236832561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34960280580036844104092522414403611809755236832561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2926386956715957833429354114406925911777514801 : Int) * 34960280580036844104092522414403611809755236832561 = (2926386956715957833429354114406925911777514801 : Int) * 34960280580036844104092522414403611809755236832561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P03LogP1 * (q11EdgeS005G037082P03LogY ^ 2)) = q11EdgeS005G037082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 1 q11EdgeS005G037082P03LogP1 q11EdgeS005G037082P03LogP2 q11EdgeS005G037082P03LogP1_exact hBridge19
theorem q11EdgeS005G037082P03LogP3_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P03LogP3 := by
  have hBridge1 : q11EdgeS005G037082P03LogP3 = N3.frac (158306092278049412407052756689223321619165098180058177806822720619049) (206710417541948265814753096578260552941794799557634555995320864537748390441) := by simp only [q11EdgeS005G037082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P03LogP2 = N3.frac (2926386956715957833429354114406925911777514801) (34960280580036844104092522414403611809755236832561) := by simp only [q11EdgeS005G037082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge10 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge9.trans hBridge8
  have hInt11 : (34960280580036844104092522414403611809755236832561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (206710417541948265814753096578260552941794799557634555995320864537748390441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2926386956715957833429354114406925911777514801 : Int) * (54096090031683046153849 : Int) * (206710417541948265814753096578260552941794799557634555995320864537748390441 : Int) = (158306092278049412407052756689223321619165098180058177806822720619049 : Int) * 34960280580036844104092522414403611809755236832561 * 5912721926493486308073081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P03LogP2 * (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (158306092278049412407052756689223321619165098180058177806822720619049) (206710417541948265814753096578260552941794799557634555995320864537748390441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206710417541948265814753096578260552941794799557634555995320864537748390441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (206710417541948265814753096578260552941794799557634555995320864537748390441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (158306092278049412407052756689223321619165098180058177806822720619049 : Int) * 206710417541948265814753096578260552941794799557634555995320864537748390441 = (158306092278049412407052756689223321619165098180058177806822720619049 : Int) * 206710417541948265814753096578260552941794799557634555995320864537748390441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P03LogP2 * (q11EdgeS005G037082P03LogY ^ 2)) = q11EdgeS005G037082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 2 q11EdgeS005G037082P03LogP2 q11EdgeS005G037082P03LogP3 q11EdgeS005G037082P03LogP2_exact hBridge19
theorem q11EdgeS005G037082P03LogP4_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P03LogP4 := by
  have hBridge1 : q11EdgeS005G037082P03LogP4 = N3.frac (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601) (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721) := by simp only [q11EdgeS005G037082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P03LogP3 = N3.frac (158306092278049412407052756689223321619165098180058177806822720619049) (206710417541948265814753096578260552941794799557634555995320864537748390441) := by simp only [q11EdgeS005G037082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge10 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge9.trans hBridge8
  have hInt11 : (206710417541948265814753096578260552941794799557634555995320864537748390441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (158306092278049412407052756689223321619165098180058177806822720619049 : Int) * (54096090031683046153849 : Int) * (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 : Int) = (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601 : Int) * 206710417541948265814753096578260552941794799557634555995320864537748390441 * 5912721926493486308073081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P03LogP3 * (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601) (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601 : Int) * 1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 = (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601 : Int) * 1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P03LogP3 * (q11EdgeS005G037082P03LogY ^ 2)) = q11EdgeS005G037082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 3 q11EdgeS005G037082P03LogP3 q11EdgeS005G037082P03LogP4 q11EdgeS005G037082P03LogP3_exact hBridge19
theorem q11EdgeS005G037082P03LogP5_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P03LogP5 := by
  have hBridge1 : q11EdgeS005G037082P03LogP5 = N3.frac (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249) (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401) := by simp only [q11EdgeS005G037082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P03LogP4 = N3.frac (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601) (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721) := by simp only [q11EdgeS005G037082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge10 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge9.trans hBridge8
  have hInt11 : (1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8563740620437285266099960875059574100433430643020384486894115228686444387030346687774069601 : Int) * (54096090031683046153849 : Int) * (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 : Int) = (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249 : Int) * 1222221218234901296833587977262984985095815117521521653925644845155442412534505133298954771949818721 * 5912721926493486308073081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P03LogP4 * (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249) (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249 : Int) * 7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 = (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249 : Int) * 7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P03LogP4 * (q11EdgeS005G037082P03LogY ^ 2)) = q11EdgeS005G037082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 4 q11EdgeS005G037082P03LogP4 q11EdgeS005G037082P03LogP5 q11EdgeS005G037082P03LogP4_exact hBridge19
theorem q11EdgeS005G037082P03LogP6_exact : (q11EdgeS005G037082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P03LogP6 := by
  have hBridge1 : q11EdgeS005G037082P03LogP6 = N3.frac (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401) (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481) := by simp only [q11EdgeS005G037082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P03LogP5 = N3.frac (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249) (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401) := by simp only [q11EdgeS005G037082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge10 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge9.trans hBridge8
  have hInt11 : (7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (463264883611156612437523412408324677805641522705070009815835169515388260184734338061933028806885382343037480044249 : Int) * (54096090031683046153849 : Int) * (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 : Int) = (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401 : Int) * 7226654196083081352869114872981485032551403104532492894342013345780869735968636746413353340779206143697095561584436769949401 * 5912721926493486308073081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P03LogP5 * (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401) (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401 : Int) * 42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 = (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401 : Int) * 42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P03LogP5 * (q11EdgeS005G037082P03LogY ^ 2)) = q11EdgeS005G037082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03LogY ^ 2) 5 q11EdgeS005G037082P03LogP5 q11EdgeS005G037082P03LogP6 q11EdgeS005G037082P03LogP5_exact hBridge19
def q11EdgeS005G037082P03LogPositive : QI := ⟨((-275569872177 : Rat) / 549755813888), ((-17223117011 : Rat) / 34359738368)⟩
theorem q11EdgeS005G037082P03LogPositive_exact : logPos q11EdgeS005G037082P03LogArgument q11EdgeS005G037082P03LogK = q11EdgeS005G037082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P03LogArgument q11EdgeS005G037082P03LogK q11EdgeS005G037082P03LogDown q11EdgeS005G037082P03LogUp q11EdgeS005G037082P03LogY q11EdgeS005G037082P03LogH0 q11EdgeS005G037082P03LogP6 q11EdgeS005G037082P03LogPositive
    q11EdgeS005G037082P03LogDown_exact q11EdgeS005G037082P03LogUp_exact q11EdgeS005G037082P03LogY_exact q11EdgeS005G037082P03LogH0_exact q11EdgeS005G037082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P03LogDown = N3.frac (1332097289483) (1099511627776) := by simp only [q11EdgeS005G037082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P03LogUp = N3.frac (333024322371) (274877906944) := by simp only [q11EdgeS005G037082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P03LogY = N3.frac (232585661707) (2431608917259) := by simp only [q11EdgeS005G037082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P03LogH0 = N3.frac (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932) (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685) := by simp only [q11EdgeS005G037082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P03LogP6 = N3.frac (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401) (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481) := by simp only [q11EdgeS005G037082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1332097289483 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2431608917259 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2431608917259 ≤ (232585661707 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G037082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (232585661707 : Int) * (132894943591743821459026180105785746341926819805120933772044349608184296363781066761346690517409821022966267597546036744727932 : Int) * (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) = (30909458392800175976076470287740737072105904061744205168528658551769990752576213401166163464426305426327048993115278125667882307905699924 : Int) * 2431608917259 * 132488660261523158135933772671327225596775723583095703062936911339315945159425007017578144580952112634446751962381340782405685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0) = N3.frac (30909458392800175976076470287740737072105904061744205168528658551769990752576213401166163464426305426327048993115278125667882307905699924) (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (30909458392800175976076470287740737072105904061744205168528658551769990752576213401166163464426305426327048993115278125667882307905699924 : Int) * (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) = (61818916785600351952152940575481474144211808123488410337057317103539981505152426802332326928852610852654097986230556251335764615811399848 : Int) * 1 * 322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) = N3.frac (61818916785600351952152940575481474144211808123488410337057317103539981505152426802332326928852610852654097986230556251335764615811399848) (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (103900695772557425804841716505564592270647828839137156472854395039956996453447218631354074521283717672377761826205243943726974396661708393672268336037136112267579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (232585661707 : Int) * (25060818852346295799425146038502908588105447345450173486393222936137572852227074327954629672066832440011575628259451334469996369781664401 : Int) * (103900695772557425804841716505564592270647828839137156472854395039956996453447218631354074521283717672377761826205243943726974396661708393672268336037136112267579 : Int) = (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * 2431608917259 * 42729196720366593331696837511085303918252054643337152361754590727330581447719126799202645250165544014816954188019064913237458975864253469886180174481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) = N3.frac (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507) (103900695772557425804841716505564592270647828839137156472854395039956996453447218631354074521283717672377761826205243943726974396661708393672268336037136112267579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2431608917259 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (232585661707 : Int) * (232585661707 : Int) * (5912721926493486308073081 : Int) = (54096090031683046153849 : Int) * 2431608917259 * 2431608917259 := by decide +kernel
  have hBridge36 : (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) = N3.frac (54096090031683046153849) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G037082P03LogY ^ 2) = (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogY) := pow_two q11EdgeS005G037082P03LogY
  have hBridge38 : (q11EdgeS005G037082P03LogY ^ 2) = N3.frac (54096090031683046153849) (5912721926493486308073081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5912721926493486308073081 - (54096090031683046153849 : Int) * 1) * (5912721926493486308073081 : Int) = (5858625836461803261919232 : Int) * 1 * 5912721926493486308073081 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2)) = N3.frac (5858625836461803261919232) (5912721926493486308073081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (103900695772557425804841716505564592270647828839137156472854395039956996453447218631354074521283717672377761826205243943726974396661708393672268336037136112267579 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5912721926493486308073081 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (102950097813995883687250567424463380317475685638361000405286112873220760387492608819815557038905336565420461262765911715950799074908163181349090817066457039372288 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5858625836461803261919232 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * 5912721926493486308073081 * (102950097813995883687250567424463380317475685638361000405286112873220760387492608819815557038905336565420461262765911715950799074908163181349090817066457039372288 : Int) = (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * 103900695772557425804841716505564592270647828839137156472854395039956996453447218631354074521283717672377761826205243943726974396661708393672268336037136112267579 * (5858625836461803261919232 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))) = N3.frac (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507) (102950097813995883687250567424463380317475685638361000405286112873220760387492608819815557038905336565420461262765911715950799074908163181349090817066457039372288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (102950097813995883687250567424463380317475685638361000405286112873220760387492608819815557038905336565420461262765911715950799074908163181349090817066457039372288 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * (51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 : Int) = (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * 1 * 102950097813995883687250567424463380317475685638361000405286112873220760387492608819815557038905336565420461262765911715950799074908163181349090817066457039372288 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2)))) = N3.frac (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507) (51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G037082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G037082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G037082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G037082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((333024322371 : Int) * 1099511627776 - (1332097289483 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G037082P03LogUp - q11EdgeS005G037082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1332097289483 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1332097289483 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1332097289483 : Int) = (1 : Int) * 1099511627776 * (1332097289483 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G037082P03LogUp - q11EdgeS005G037082P03LogDown) / q11EdgeS005G037082P03LogDown) = N3.frac (1) (1332097289483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((61818916785600351952152940575481474144211808123488410337057317103539981505152426802332326928852610852654097986230556251335764615811399848 : Int) * 51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 - (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * 322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415) * (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) = (543260854592980124913757018257111017954448036328615119308959917748073359627034720928230959884934039536997282756426590648120021865143393707926705082094042056027219 : Int) * 322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 * 51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) = N3.frac (543260854592980124913757018257111017954448036328615119308959917748073359627034720928230959884934039536997282756426590648120021865143393707926705082094042056027219) (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G037082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((543260854592980124913757018257111017954448036328615119308959917748073359627034720928230959884934039536997282756426590648120021865143393707926705082094042056027219 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920) * (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 : Int) = (-135338527818290744439116584926148231888261730922361642027008405420754793682443904862723913906796657714708468804445931172065729724849277000661509831993835064871197631981315645981 : Int) * 2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogK : Rat) * L2.hi)) = N3.frac (-135338527818290744439116584926148231888261730922361642027008405420754793682443904862723913906796657714708468804445931172065729724849277000661509831993835064871197631981315645981) (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((61818916785600351952152940575481474144211808123488410337057317103539981505152426802332326928852610852654097986230556251335764615811399848 : Int) * 51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 + (5828787135692223538019652141580308693608638580332775216130714917401926784620153411187999870151800637387585700238398737304468283803556273822390792507 : Int) * 322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415) * (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) = (543260854593621291498683162846293179690021870284912069552796523021847738267948932874539176760164719522713980826539225075146245726246885219145096272214505043202989 : Int) * 322160607727617826333072157706257039107864247343347614440243392914419724966823663453021668924911124878375680605735425559170187620136217415 * 51475048906997941843625283712231690158737842819180500202643056436610380193746304409907778519452668282710230631382955857975399537454081590674545408533228519686144 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) = N3.frac (543260854593621291498683162846293179690021870284912069552796523021847738267948932874539176760164719522713980826539225075146245726246885219145096272214505043202989) (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1332097289483 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((543260854593621291498683162846293179690021870284912069552796523021847738267948932874539176760164719522713980826539225075146245726246885219145096272214505043202989 : Int) * 1332097289483 + (1 : Int) * 2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920) * (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) = (543260854595746607503930553730267045961596697842090545009432426336556929004098709533303703842962244259346555947526149402780229914875792947109260048003413576717229 : Int) * 2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 * 1332097289483 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogUp - q11EdgeS005G037082P03LogDown) / q11EdgeS005G037082P03LogDown)) = N3.frac (543260854595746607503930553730267045961596697842090545009432426336556929004098709533303703842962244259346555947526149402780229914875792947109260048003413576717229) (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G037082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((543260854595746607503930553730267045961596697842090545009432426336556929004098709533303703842962244259346555947526149402780229914875792947109260048003413576717229 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920) * (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 : Int) = (-135338527818026912099543233718125073356257560302621330532257134178275612689534534754206618558754717839592673572658301519068782366292676257236979617639382358708066872029788282339 : Int) * 2831127689884886801399390604172742958730581355054927511145368104013570910656046742544927818569896755549062684726062572188646974559974487487099997469327568582737920 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogUp - q11EdgeS005G037082P03LogDown) / q11EdgeS005G037082P03LogDown)) + ((q11EdgeS005G037082P03LogK : Rat) * L2.lo)) = N3.frac (-135338527818026912099543233718125073356257560302621330532257134178275612689534534754206618558754717839592673572658301519068782366292676257236979617639382358708066872029788282339) (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-551139744354 : Int) * 269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 ≤ (-135338527818290744439116584926148231888261730922361642027008405420754793682443904862723913906796657714708468804445931172065729724849277000661509831993835064871197631981315645981 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-135338527818290744439116584926148231888261730922361642027008405420754793682443904862723913906796657714708468804445931172065729724849277000661509831993835064871197631981315645981 : Int) * 1099511627776 < ((-551139744354 : Int)+1) * 269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogK : Rat) * L2.hi))) = N3.frac (-551139744354) 1099511627776 := root129_rdn_cert (-551139744354 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-551139744352 : Int)-1) * 269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 < (-135338527818026912099543233718125073356257560302621330532257134178275612689534534754206618558754717839592673572658301519068782366292676257236979617639382358708066872029788282339 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-135338527818026912099543233718125073356257560302621330532257134178275612689534534754206618558754717839592673572658301519068782366292676257236979617639382358708066872029788282339 : Int) * 1099511627776 ≤ (-551139744352 : Int) * 269997376430977516307772694031976981995638022904865981211220560456616488519291567091458112580289531283289211723905808657517144638059090374670028445179707392000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogUp - q11EdgeS005G037082P03LogDown) / q11EdgeS005G037082P03LogDown)) + ((q11EdgeS005G037082P03LogK : Rat) * L2.lo))) = N3.frac (-551139744352) 1099511627776 := root129_rup_cert (-551139744352 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G037082P03LogPositive.lo = N3.frac (-275569872177) (549755813888) := by simp only [q11EdgeS005G037082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G037082P03LogPositive.hi = N3.frac (-17223117011) (34359738368) := by simp only [q11EdgeS005G037082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-551139744354 : Int) * 549755813888 = (-275569872177 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogK : Rat) * L2.hi))) = q11EdgeS005G037082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-551139744352 : Int) * 34359738368 = (-17223117011 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G037082P03LogY * q11EdgeS005G037082P03LogP6) / ((1 : Rat) - (q11EdgeS005G037082P03LogY ^ 2))))) + ((q11EdgeS005G037082P03LogUp - q11EdgeS005G037082P03LogDown) / q11EdgeS005G037082P03LogDown)) + ((q11EdgeS005G037082P03LogK : Rat) * L2.lo))) = q11EdgeS005G037082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G037082P03LogValue : QI := ⟨((-275569872177 : Rat) / 549755813888), ((-17223117011 : Rat) / 34359738368)⟩
theorem q11EdgeS005G037082P03LogValue_exact : logI q11EdgeS005G037082P03LogArgument = q11EdgeS005G037082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P03LogArgument q11EdgeS005G037082P03LogK q11EdgeS005G037082P03LogPositive q11EdgeS005G037082P03LogValue q11EdgeS005G037082P03LogK_exact q11EdgeS005G037082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P03LogArgument = N3.frac (26149099600030237732129448578880198710161) (43166875712591186934646853610217501562500) := by simp only [q11EdgeS005G037082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (43166875712591186934646853610217501562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 43166875712591186934646853610217501562500 < (26149099600030237732129448578880198710161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P03LogPositive.lo = N3.frac (-275569872177) (549755813888) := by simp only [q11EdgeS005G037082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P03LogPositive.hi = N3.frac (-17223117011) (34359738368) := by simp only [q11EdgeS005G037082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P03LogValue.lo = N3.frac (-275569872177) (549755813888) := by simp only [q11EdgeS005G037082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P03LogValue.hi = N3.frac (-17223117011) (34359738368) := by simp only [q11EdgeS005G037082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-275569872177 : Int) * 549755813888 = (-275569872177 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P03LogPositive.lo = q11EdgeS005G037082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-17223117011 : Int) * 34359738368 = (-17223117011 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P03LogPositive.hi = q11EdgeS005G037082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P03AtanMagnitude : Rat := ((53021055728724241123 : Rat) / 9706861517812500000)
def q11EdgeS005G037082P03AtanReduced : Rat := ((9706861517812500000 : Rat) / 53021055728724241123)
def q11EdgeS005G037082P03AtanRatio : Rat := ((-14193609657474241123 : Rat) / 221791084432709464492)
def q11EdgeS005G037082P03AtanDown : Rat := ((-17590922217 : Rat) / 274877906944)
def q11EdgeS005G037082P03AtanUp : Rat := ((-70363688867 : Rat) / 1099511627776)
def q11EdgeS005G037082P03AtanIndex : Nat := 1
theorem q11EdgeS005G037082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P03AtanArgument = q11EdgeS005G037082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P03AtanArgument = N3.frac (-53021055728724241123) (9706861517812500000) := by simp only [q11EdgeS005G037082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9706861517812500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-53021055728724241123 : Int) * 1 < (0 : Int) * 9706861517812500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P03AtanArgument) = N3.frac (53021055728724241123) (9706861517812500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-53021055728724241123) (9706861517812500000))
  have hBridge8 : q11EdgeS005G037082P03AtanMagnitude = N3.frac (53021055728724241123) (9706861517812500000) := by simp only [q11EdgeS005G037082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9706861517812500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9706861517812500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (53021055728724241123 : Int) * 9706861517812500000 = (53021055728724241123 : Int) * 9706861517812500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P03AtanArgument) = q11EdgeS005G037082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P03AtanMagnitude = q11EdgeS005G037082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P03AtanMagnitude = N3.frac (53021055728724241123) (9706861517812500000) := by simp only [q11EdgeS005G037082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9706861517812500000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9706861517812500000 < (53021055728724241123 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9706861517812500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9706861517812500000 * (53021055728724241123 : Int) = (9706861517812500000 : Int) * 1 * (53021055728724241123 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P03AtanMagnitude) = N3.frac (9706861517812500000) (53021055728724241123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P03AtanReduced = N3.frac (9706861517812500000) (53021055728724241123) := by simp only [q11EdgeS005G037082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9706861517812500000 : Int) * 53021055728724241123 = (9706861517812500000 : Int) * 53021055728724241123 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P03AtanMagnitude) = q11EdgeS005G037082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P03AtanIndex_exact : atIdx q11EdgeS005G037082P03AtanReduced = q11EdgeS005G037082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P03AtanReduced = N3.frac (9706861517812500000) (53021055728724241123) := by simp only [q11EdgeS005G037082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (53021055728724241123 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 53021055728724241123 ≤ (9706861517812500000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G037082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (53021055728724241123 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9706861517812500000 : Int) * 8 < (3 : Int) * 53021055728724241123 := by decide +kernel
  have hBridge25 : q11EdgeS005G037082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G037082P03AtanIndex]
theorem q11EdgeS005G037082P03AtanRatio_exact : (q11EdgeS005G037082P03AtanReduced - (q11EdgeS005G037082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P03AtanReduced * ((q11EdgeS005G037082P03AtanIndex : Rat) / 4)) = q11EdgeS005G037082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P03AtanReduced = N3.frac (9706861517812500000) (53021055728724241123) := by simp only [q11EdgeS005G037082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G037082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G037082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (212084222914896964492 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9706861517812500000 : Int) * 4 - (1 : Int) * 53021055728724241123) * (212084222914896964492 : Int) = (-14193609657474241123 : Int) * 53021055728724241123 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P03AtanReduced - ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14193609657474241123) (212084222914896964492) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9706861517812500000 : Int) * (1 : Int) * (53021055728724241123 : Int) = (2426715379453125000 : Int) * 53021055728724241123 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P03AtanReduced * ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2426715379453125000) (53021055728724241123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 53021055728724241123 + (2426715379453125000 : Int) * 1) * (53021055728724241123 : Int) = (55447771108177366123 : Int) * 1 * 53021055728724241123 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P03AtanReduced * ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55447771108177366123) (53021055728724241123) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (212084222914896964492 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (53021055728724241123 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (221791084432709464492 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55447771108177366123 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-14193609657474241123 : Int) * 53021055728724241123 * (221791084432709464492 : Int) = (-14193609657474241123 : Int) * 212084222914896964492 * (55447771108177366123 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P03AtanReduced - ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P03AtanReduced * ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14193609657474241123) (221791084432709464492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P03AtanRatio = N3.frac (-14193609657474241123) (221791084432709464492) := by simp only [q11EdgeS005G037082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (221791084432709464492 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (221791084432709464492 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-14193609657474241123 : Int) * 221791084432709464492 = (-14193609657474241123 : Int) * 221791084432709464492 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P03AtanReduced - ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P03AtanReduced * ((q11EdgeS005G037082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P03AtanDown_exact : rdn q11EdgeS005G037082P03AtanRatio = q11EdgeS005G037082P03AtanDown := by
  have hBridge1 : q11EdgeS005G037082P03AtanRatio = N3.frac (-14193609657474241123) (221791084432709464492) := by simp only [q11EdgeS005G037082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (221791084432709464492 : Nat) := by decide +kernel
  have hInt3 : (-70363688868 : Int) * 221791084432709464492 ≤ (-14193609657474241123 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-14193609657474241123 : Int) * 1099511627776 < ((-70363688868 : Int)+1) * 221791084432709464492 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P03AtanRatio) = N3.frac (-70363688868) 1099511627776 := root129_rdn_cert (-70363688868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-70363688868 : Int) * 274877906944 = (-17590922217 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P03AtanRatio) = q11EdgeS005G037082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P03AtanUp_exact : rup q11EdgeS005G037082P03AtanRatio = q11EdgeS005G037082P03AtanUp := by
  have hBridge1 : q11EdgeS005G037082P03AtanRatio = N3.frac (-14193609657474241123) (221791084432709464492) := by simp only [q11EdgeS005G037082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (221791084432709464492 : Nat) := by decide +kernel
  have hInt3 : ((-70363688867 : Int)-1) * 221791084432709464492 < (-14193609657474241123 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-14193609657474241123 : Int) * 1099511627776 ≤ (-70363688867 : Int) * 221791084432709464492 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P03AtanRatio) = N3.frac (-70363688867) 1099511627776 := root129_rup_cert (-70363688867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P03AtanUp = N3.frac (-70363688867) (1099511627776) := by simp only [q11EdgeS005G037082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-70363688867 : Int) * 1099511627776 = (-70363688867 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P03AtanRatio) = q11EdgeS005G037082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P03AtanH0 : Rat := ((86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767 : Rat) / (35 * 2 ^ 380))
def q11EdgeS005G037082P03AtanH1 : Rat := ((1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811 : Rat) / (105 * 2 ^ 304))
def q11EdgeS005G037082P03AtanH2 : Rat := ((3010709102205821619963709209228492046848363152673475049562066323120647 : Rat) / (35 * 2 ^ 228))
def q11EdgeS005G037082P03AtanH3 : Rat := ((5690866742013501736256462097697465295638984981 : Rat) / (7 * 2 ^ 152))
def q11EdgeS005G037082P03AtanH4 : Rat := ((75304685098641514532245 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G037082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P03AtanP1 : Rat := ((309440544444544195089 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G037082P03AtanP2 : Rat := ((95753450546135931318384118219326891717921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G037082P03AtanP3 : Rat := ((29629999869440040285133783789861279108954261831139451381489969 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G037082P03AtanP4 : Rat := ((9168723291491299483661110966415587859555480292604271433589850188000643342632562241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G037082P03AtanP5 : Rat := ((2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G037082P03AtanP6 : Rat := ((877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G037082P03AtanH6_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 6 0 = q11EdgeS005G037082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P03AtanH5_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 5 1 = q11EdgeS005G037082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-309440544444544195089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH6)) = q11EdgeS005G037082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P03AtanDown ^ 2) 5 0 q11EdgeS005G037082P03AtanH6 q11EdgeS005G037082P03AtanH5 q11EdgeS005G037082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b7d9a7fb9e509a8 : q11EdgeS005G037082P03AtanH4 = N3.frac (75304685098641514532245) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanH4_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 4 2 = q11EdgeS005G037082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH4 = N3.frac (75304685098641514532245) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b7d9a7fb9e509a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-309440544444544195089 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-28130958585867654099 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH5) = N3.frac (-28130958585867654099) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-28130958585867654099 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75304685098641514532245 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH5)) = N3.frac (75304685098641514532245) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75304685098641514532245 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75304685098641514532245 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH5)) = q11EdgeS005G037082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P03AtanDown ^ 2) 4 1 q11EdgeS005G037082P03AtanH5 q11EdgeS005G037082P03AtanH4 q11EdgeS005G037082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fadfdd3307a83787 : q11EdgeS005G037082P03AtanH3 = N3.frac (5690866742013501736256462097697465295638984981) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanH3_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 3 3 = q11EdgeS005G037082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH3 = N3.frac (5690866742013501736256462097697465295638984981) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fadfdd3307a83787
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P03AtanH4 = N3.frac (75304685098641514532245) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b7d9a7fb9e509a8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-309440544444544195089 : Int) * (75304685098641514532245 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-2589146972905398282383111442930749984571645 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH4) = N3.frac (-2589146972905398282383111442930749984571645) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-2589146972905398282383111442930749984571645 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5690866742013501736256462097697465295638984981 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH4)) = N3.frac (5690866742013501736256462097697465295638984981) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5690866742013501736256462097697465295638984981 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5690866742013501736256462097697465295638984981 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH4)) = q11EdgeS005G037082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P03AtanDown ^ 2) 3 2 q11EdgeS005G037082P03AtanH4 q11EdgeS005G037082P03AtanH3 q11EdgeS005G037082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_575a1a5ffd2a59ef : q11EdgeS005G037082P03AtanH2 = N3.frac (3010709102205821619963709209228492046848363152673475049562066323120647) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanH2_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 2 4 = q11EdgeS005G037082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH2 = N3.frac (3010709102205821619963709209228492046848363152673475049562066323120647) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_575a1a5ffd2a59ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P03AtanH3 = N3.frac (5690866742013501736256462097697465295638984981) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fadfdd3307a83787
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-309440544444544195089 : Int) * (5690866742013501736256462097697465295638984981 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-1760984903010007407799296103541317719799404530213813664307604958309 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH3) = N3.frac (-1760984903010007407799296103541317719799404530213813664307604958309) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-1760984903010007407799296103541317719799404530213813664307604958309 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (3010709102205821619963709209228492046848363152673475049562066323120647 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH3)) = N3.frac (3010709102205821619963709209228492046848363152673475049562066323120647) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (3010709102205821619963709209228492046848363152673475049562066323120647 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (3010709102205821619963709209228492046848363152673475049562066323120647 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH3)) = q11EdgeS005G037082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P03AtanDown ^ 2) 2 3 q11EdgeS005G037082P03AtanH3 q11EdgeS005G037082P03AtanH2 q11EdgeS005G037082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_05c4e87f418d9a97 : q11EdgeS005G037082P03AtanH1 = N3.frac (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanH1_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 1 5 = q11EdgeS005G037082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH1 = N3.frac (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_05c4e87f418d9a97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P03AtanH2 = N3.frac (3010709102205821619963709209228492046848363152673475049562066323120647) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_575a1a5ffd2a59ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-309440544444544195089 : Int) * (3010709102205821619963709209228492046848363152673475049562066323120647 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-931635463750714296535744244418155563083767667124278850649309149138625940871269811251902583 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH2) = N3.frac (-931635463750714296535744244418155563083767667124278850649309149138625940871269811251902583) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-931635463750714296535744244418155563083767667124278850649309149138625940871269811251902583 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH2)) = N3.frac (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH2)) = q11EdgeS005G037082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P03AtanDown ^ 2) 1 4 q11EdgeS005G037082P03AtanH2 q11EdgeS005G037082P03AtanH1 q11EdgeS005G037082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e30bab307ffe24a3 : q11EdgeS005G037082P03AtanH0 = N3.frac (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanH0_exact : hsum (-q11EdgeS005G037082P03AtanDown ^ 2) 0 6 = q11EdgeS005G037082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge8 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (-309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P03AtanH0 = N3.frac (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e30bab307ffe24a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P03AtanH1 = N3.frac (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_05c4e87f418d9a97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-309440544444544195089 : Int) * (1137945240356060065420722352775997303499570997451551463804290724191037650044854746028946822811 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-117375464907952310423302425087252072064398793073827310174168282326322262721471736606354387472355711208299966458393 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH1) = N3.frac (-117375464907952310423302425087252072064398793073827310174168282326322262721471736606354387472355711208299966458393) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-117375464907952310423302425087252072064398793073827310174168282326322262721471736606354387472355711208299966458393 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH1)) = N3.frac (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P03AtanDown ^ 2)) * q11EdgeS005G037082P03AtanH1)) = q11EdgeS005G037082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P03AtanDown ^ 2) 0 5 q11EdgeS005G037082P03AtanH1 q11EdgeS005G037082P03AtanH0 q11EdgeS005G037082P03AtanH1_exact hBridge33
theorem q11EdgeS005G037082P03AtanP0_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_824cd670c7b8af52 : q11EdgeS005G037082P03AtanP1 = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanP1_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP1 = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_824cd670c7b8af52
  have hBridge2 : q11EdgeS005G037082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge10 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (309440544444544195089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P03AtanP0 * (q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309440544444544195089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (309440544444544195089 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P03AtanP0 * (q11EdgeS005G037082P03AtanDown ^ 2)) = q11EdgeS005G037082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03AtanDown ^ 2) 0 q11EdgeS005G037082P03AtanP0 q11EdgeS005G037082P03AtanP1 q11EdgeS005G037082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38d372dd12fe3256 : q11EdgeS005G037082P03AtanP2 = N3.frac (95753450546135931318384118219326891717921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanP2_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP2 = N3.frac (95753450546135931318384118219326891717921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_38d372dd12fe3256
  have hBridge2 : q11EdgeS005G037082P03AtanP1 = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_824cd670c7b8af52
  have hBridge3 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge10 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309440544444544195089 : Int) * (309440544444544195089 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (95753450546135931318384118219326891717921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P03AtanP1 * (q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (95753450546135931318384118219326891717921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95753450546135931318384118219326891717921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (95753450546135931318384118219326891717921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P03AtanP1 * (q11EdgeS005G037082P03AtanDown ^ 2)) = q11EdgeS005G037082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03AtanDown ^ 2) 1 q11EdgeS005G037082P03AtanP1 q11EdgeS005G037082P03AtanP2 q11EdgeS005G037082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f062c516467e5d9e : q11EdgeS005G037082P03AtanP3 = N3.frac (29629999869440040285133783789861279108954261831139451381489969) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanP3_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP3 = N3.frac (29629999869440040285133783789861279108954261831139451381489969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f062c516467e5d9e
  have hBridge2 : q11EdgeS005G037082P03AtanP2 = N3.frac (95753450546135931318384118219326891717921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_38d372dd12fe3256
  have hBridge3 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge10 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95753450546135931318384118219326891717921 : Int) * (309440544444544195089 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (29629999869440040285133783789861279108954261831139451381489969 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P03AtanP2 * (q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (29629999869440040285133783789861279108954261831139451381489969) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29629999869440040285133783789861279108954261831139451381489969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (29629999869440040285133783789861279108954261831139451381489969 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P03AtanP2 * (q11EdgeS005G037082P03AtanDown ^ 2)) = q11EdgeS005G037082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03AtanDown ^ 2) 2 q11EdgeS005G037082P03AtanP2 q11EdgeS005G037082P03AtanP3 q11EdgeS005G037082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf527885c2136b1d : q11EdgeS005G037082P03AtanP4 = N3.frac (9168723291491299483661110966415587859555480292604271433589850188000643342632562241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanP4_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP4 = N3.frac (9168723291491299483661110966415587859555480292604271433589850188000643342632562241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf527885c2136b1d
  have hBridge2 : q11EdgeS005G037082P03AtanP3 = N3.frac (29629999869440040285133783789861279108954261831139451381489969) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f062c516467e5d9e
  have hBridge3 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge10 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29629999869440040285133783789861279108954261831139451381489969 : Int) * (309440544444544195089 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (9168723291491299483661110966415587859555480292604271433589850188000643342632562241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P03AtanP3 * (q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (9168723291491299483661110966415587859555480292604271433589850188000643342632562241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9168723291491299483661110966415587859555480292604271433589850188000643342632562241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (9168723291491299483661110966415587859555480292604271433589850188000643342632562241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P03AtanP3 * (q11EdgeS005G037082P03AtanDown ^ 2)) = q11EdgeS005G037082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03AtanDown ^ 2) 3 q11EdgeS005G037082P03AtanP3 q11EdgeS005G037082P03AtanP4 q11EdgeS005G037082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4b3b700c681fd674 : q11EdgeS005G037082P03AtanP5 = N3.frac (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanP5_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP5 = N3.frac (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b3b700c681fd674
  have hBridge2 : q11EdgeS005G037082P03AtanP4 = N3.frac (9168723291491299483661110966415587859555480292604271433589850188000643342632562241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf527885c2136b1d
  have hBridge3 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge10 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9168723291491299483661110966415587859555480292604271433589850188000643342632562241 : Int) * (309440544444544195089 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P03AtanP4 * (q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P03AtanP4 * (q11EdgeS005G037082P03AtanDown ^ 2)) = q11EdgeS005G037082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03AtanDown ^ 2) 4 q11EdgeS005G037082P03AtanP4 q11EdgeS005G037082P03AtanP5 q11EdgeS005G037082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_448cb3e03976ee42 : q11EdgeS005G037082P03AtanP6 = N3.frac (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanP6_exact : (q11EdgeS005G037082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P03AtanP6 = N3.frac (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_448cb3e03976ee42
  have hBridge2 : q11EdgeS005G037082P03AtanP5 = N3.frac (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b3b700c681fd674
  have hBridge3 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17590922217 : Int) * (-17590922217 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (309440544444544195089 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P03AtanDown ^ 2) = (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanDown) := pow_two q11EdgeS005G037082P03AtanDown
  have hBridge10 : (q11EdgeS005G037082P03AtanDown ^ 2) = N3.frac (309440544444544195089) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2837174727180440999100779740502775118757371836413596293148271159101897417879039772933657923707039034449 : Int) * (309440544444544195089 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P03AtanP5 * (q11EdgeS005G037082P03AtanDown ^ 2)) = N3.frac (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P03AtanP5 * (q11EdgeS005G037082P03AtanDown ^ 2)) = q11EdgeS005G037082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P03AtanDown ^ 2) 5 q11EdgeS005G037082P03AtanP5 q11EdgeS005G037082P03AtanP6 q11EdgeS005G037082P03AtanP5_exact hBridge19
def q11EdgeS005G037082P03AtanSeries : QI := ⟨((-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947 : Rat) / (455 * 2 ^ 494)), ((-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS005G037082P03AtanShifted : QI := ⟨((401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709 : Rat) / (43392181396484375 * 2 ^ 494)), ((401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS005G037082P03AtanPositive : QI := ⟨((3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757 : Rat) / (43392181396484375 * 2 ^ 494)), ((3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS005G037082P03AtanValue : QI := ⟨((-1528019805641 : Rat) / 1099511627776), ((-1528019805639 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_efe0fb82d6ad7ccb : q11EdgeS005G037082P03AtanSeries.lo = N3.frac (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d36b8b88557673a4 : q11EdgeS005G037082P03AtanSeries.hi = N3.frac (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanSeries_exact : atser q11EdgeS005G037082P03AtanRatio = q11EdgeS005G037082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P03AtanRatio q11EdgeS005G037082P03AtanDown q11EdgeS005G037082P03AtanUp q11EdgeS005G037082P03AtanH0 q11EdgeS005G037082P03AtanP6 q11EdgeS005G037082P03AtanSeries
    q11EdgeS005G037082P03AtanDown_exact q11EdgeS005G037082P03AtanUp_exact q11EdgeS005G037082P03AtanH0_exact q11EdgeS005G037082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P03AtanDown = N3.frac (-17590922217) (274877906944) := by simp only [q11EdgeS005G037082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P03AtanUp = N3.frac (-70363688867) (1099511627776) := by simp only [q11EdgeS005G037082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P03AtanH0 = N3.frac (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e30bab307ffe24a3
  have hBridge7 : q11EdgeS005G037082P03AtanP6 = N3.frac (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_448cb3e03976ee42
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-17590922217 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G037082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-17590922217 : Int) * (86074513089704970966437097793976903126547530861069337275962723539461194112428676475862353045088397253056198762337767 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (-1514130064627148487748838304917069993993641723130477745465198933574136795721671200847152330414743089967708057957975328378469439 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanH0) = N3.frac (-1514130064627148487748838304917069993993641723130477745465198933574136795721671200847152330414743089967708057957975328378469439) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G037082P03AtanDown) = N3.frac (17590922217) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17590922217) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17590922217 : Int) * (877936892263016804342931108134668668792030202408874494851744444765393976575551437297912797244826945339945938868634447620961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) = N3.frac (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) / (13 : Rat)) = N3.frac (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-1514130064627148487748838304917069993993641723130477745465198933574136795721671200847152330414743089967708057957975328378469439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanH0) - (((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) / (13 : Rat))) = N3.frac (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-1514130064627148487748838304917069993993641723130477745465198933574136795721671200847152330414743089967708057957975328378469439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (15443719583233437710960408916986572513787538640089277269452203474629898255300845357390136672782642701100699633623185549107085649790537 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-1487257630123302587824664415245742118212973018747841517242788173570302653018249965150874521492342962820027851817065741164396299370773533952470786532357 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanH0) + (((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) / (13 : Rat))) = N3.frac (-1487257630123302587824664415245742118212973018747841517242788173570302653018249965150874521492342962820027851817065741164396299370773533952470786532357) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-70363688867 : Int) * 274877906944 - (-17590922217 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G037082P03AtanUp - q11EdgeS005G037082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-1487257630123302587824664415245742118212973018747841517242788173570302653018249965150874521492342962820027851817065741164396299370773533952470786532357 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanH0) + (((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P03AtanUp - q11EdgeS005G037082P03AtanDown)) = N3.frac (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G037082P03AtanSeries.lo = N3.frac (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efe0fb82d6ad7ccb
  have hBridge53 : q11EdgeS005G037082P03AtanSeries.hi = N3.frac (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d36b8b88557673a4
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanH0) - (((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) / (13 : Rat))) = q11EdgeS005G037082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G037082P03AtanDown * q11EdgeS005G037082P03AtanH0) + (((-q11EdgeS005G037082P03AtanDown) * q11EdgeS005G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P03AtanUp - q11EdgeS005G037082P03AtanDown)) = q11EdgeS005G037082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5201c32fa0c711d0 : q11EdgeS005G037082P03AtanShifted.lo = N3.frac (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07240ed0a398036d : q11EdgeS005G037082P03AtanShifted.hi = N3.frac (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanShifted_exact : atanS q11EdgeS005G037082P03AtanReduced = q11EdgeS005G037082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P03AtanReduced q11EdgeS005G037082P03AtanRatio q11EdgeS005G037082P03AtanIndex q11EdgeS005G037082P03AtanSeries q11EdgeS005G037082P03AtanShifted
    q11EdgeS005G037082P03AtanIndex_exact q11EdgeS005G037082P03AtanRatio_exact q11EdgeS005G037082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P03AtanSeries.lo = N3.frac (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efe0fb82d6ad7ccb
  have hBridge9 : q11EdgeS005G037082P03AtanSeries.hi = N3.frac (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d36b8b88557673a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-1487257630123303668885035241586381885441597207807917482370492979819711514672493189243752392551517980129594946602054818213370652993761971448466271869947 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G037082P03AtanSeries.lo) = N3.frac (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-1487257630102137044173176342592945808927274326707463480819573471654905658418109749081012373965084279423243056787936336535221828269349006353045527749637 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G037082P03AtanSeries.hi) = N3.frac (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G037082P03AtanShifted.lo = N3.frac (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5201c32fa0c711d0
  have hBridge21 : q11EdgeS005G037082P03AtanShifted.hi = N3.frac (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07240ed0a398036d
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G037082P03AtanSeries.lo) = q11EdgeS005G037082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G037082P03AtanSeries.hi) = q11EdgeS005G037082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G037082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_503e2fbcbe3d1665 : q11EdgeS005G037082P03AtanPositive.lo = N3.frac (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_974ba0c0cc43cc46 : q11EdgeS005G037082P03AtanPositive.hi = N3.frac (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P03AtanPositive_exact : atanP q11EdgeS005G037082P03AtanMagnitude = q11EdgeS005G037082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P03AtanMagnitude q11EdgeS005G037082P03AtanReduced q11EdgeS005G037082P03AtanShifted q11EdgeS005G037082P03AtanPositive
    q11EdgeS005G037082P03AtanReduced_exact q11EdgeS005G037082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P03AtanMagnitude = N3.frac (53021055728724241123) (9706861517812500000) := by simp only [q11EdgeS005G037082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9706861517812500000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9706861517812500000 < (53021055728724241123 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P03AtanShifted.lo = N3.frac (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5201c32fa0c711d0
  have hBridge24 : q11EdgeS005G037082P03AtanShifted.hi = N3.frac (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07240ed0a398036d
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (401861892201049451879041784163574676331994816963118357449298003073031412585895354244815682717696908028654949787975695282458091201762236102043598698421886574592961803 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P03AtanShifted.hi) = N3.frac (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (401861892199030845239332080556067033230438714009949352341752161163910787687952907602621228428826795892424634919108066096529937709373347756794131612886664718239486709 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P03AtanShifted.lo) = N3.frac (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P03AtanPositive.lo = N3.frac (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_503e2fbcbe3d1665
  have hBridge46 : q11EdgeS005G037082P03AtanPositive.hi = N3.frac (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_974ba0c0cc43cc46
  have hInt47 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P03AtanShifted.hi) = q11EdgeS005G037082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P03AtanShifted.lo) = q11EdgeS005G037082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P03AtanValue_exact : atanI q11EdgeS005G037082P03AtanArgument = q11EdgeS005G037082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P03AtanArgument q11EdgeS005G037082P03AtanMagnitude q11EdgeS005G037082P03AtanPositive q11EdgeS005G037082P03AtanValue
    q11EdgeS005G037082P03AtanMagnitude_exact q11EdgeS005G037082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P03AtanArgument = N3.frac (-53021055728724241123) (9706861517812500000) := by simp only [q11EdgeS005G037082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9706861517812500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-53021055728724241123 : Int) * 1 < (0 : Int) * 9706861517812500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P03AtanPositive.lo = N3.frac (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_503e2fbcbe3d1665
  have hBridge10 : q11EdgeS005G037082P03AtanPositive.hi = N3.frac (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_974ba0c0cc43cc46
  have hBridge11 : (-q11EdgeS005G037082P03AtanPositive.hi) = N3.frac (-3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : (-1528019805641 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) ≤ (-3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2066571607355789831414397477789390164367096572272756849675749595382035927831069742856678699283672393052037246478760402544930198856166217299615538864832970528091275264 rfl
  have hInt14 : (-3084313382779426369925118237340871548458520005344546228377460777749675087217813817101652662708489520496203353700567364105842819884868150203321923007393993623859539211 : Int) * 1099511627776 < ((-1528019805641 : Int)+1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152796502634485895583456802766689006126047419778121077888182305601626792736107377697601420863028930194402212365364618419802346353327798035325133135167029471908724735 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P03AtanPositive.hi)) = N3.frac (-1528019805641) 1099511627776 := root129_rdn_cert (-1528019805641 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P03AtanPositive.lo) = N3.frac (-3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((-1528019805639 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (-3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2066684981833277094257534638798881778867166059656288396888473410397827501773947769544927842768922847043142858926394172332385811223944867336912652976589439361842413567 rfl
  have hInt19 : (-3084313382777407763274311693183412526721974630988596827417449215880300072682051710954539894816783522757201638230966228303682469098258636753248793195811301690831360757 : Int) * 1099511627776 ≤ (-1528019805639 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152683128156998632740319641757197391625977932394589530675458490585835218793229351009352277377778476203296599917730848632346733985549147998028019023410560638157586432 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P03AtanPositive.lo)) = N3.frac (-1528019805639) 1099511627776 := root129_rup_cert (-1528019805639 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P03AtanValue.lo = N3.frac (-1528019805641) (1099511627776) := by simp only [q11EdgeS005G037082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P03AtanValue.hi = N3.frac (-1528019805639) (1099511627776) := by simp only [q11EdgeS005G037082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1528019805641 : Int) * 1099511627776 = (-1528019805641 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P03AtanPositive.hi)) = q11EdgeS005G037082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1528019805639 : Int) * 1099511627776 = (-1528019805639 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P03AtanPositive.lo)) = q11EdgeS005G037082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P03 : EV := ⟨⟨((209644089597 : Rat) / 274877906944), ((419288179195 : Rat) / 549755813888)⟩, ⟨((-275569872177 : Rat) / 1099511627776), ((-17223117011 : Rat) / 68719476736)⟩, ⟨((-1528019805641 : Rat) / 1099511627776), ((-1528019805639 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G037082P03AtU_exact : edge q11EdgeS005G037082P03U q11EdgeS005G037082Y = q11EdgeS005G037082P03 := by
  refine q11Edge082_exact q11EdgeS005G037082P03U q11EdgeS005G037082Y q11EdgeS005G037082P03LogArgument q11EdgeS005G037082P03AtanArgument q11EdgeS005G037082P03LogValue q11EdgeS005G037082P03AtanValue q11EdgeS005G037082P03
    q11EdgeS005G037082P03LogArgument_exact q11EdgeS005G037082P03AtanArgument_exact q11EdgeS005G037082P03LogValue_exact q11EdgeS005G037082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P03U = N3.frac (-159063167186172723369) (207766396976487001250) := by simp only [q11EdgeS005G037082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (207766396976487001250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-159063167186172723369 : Int) * 1 < (0 : Int) * 207766396976487001250 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P03LogValue.lo = N3.frac (-275569872177) (549755813888) := by simp only [q11EdgeS005G037082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P03LogValue.hi = N3.frac (-17223117011) (34359738368) := by simp only [q11EdgeS005G037082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-275569872177 : Int) * (1099511627776 : Int) = (-275569872177 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) = N3.frac (-275569872177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-17223117011 : Int) * (68719476736 : Int) = (-17223117011 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) = N3.frac (-17223117011) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P03AtanValue.lo = N3.frac (-1528019805641) (1099511627776) := by simp only [q11EdgeS005G037082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P03AtanValue.hi = N3.frac (-1528019805639) (1099511627776) := by simp only [q11EdgeS005G037082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-17223117011 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-85942593747 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) - (1 : Rat)) = N3.frac (-85942593747) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (14277598083548239221405777920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-159063167186172723369 : Int) * (-85942593747 : Int) * (14277598083548239221405777920000 : Int) = (13670301157592383480274580173643 : Int) * 207766396976487001250 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) - (1 : Rat))) = N3.frac (13670301157592383480274580173643) (14277598083548239221405777920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-1528019805641 : Int) * (11422078466838591377124622336 : Int) = (-2224841497474793776422046875 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.lo) = N3.frac (-2224841497474793776422046875) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14277598083548239221405777920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (14277598083548239221405777920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((13670301157592383480274580173643 : Int) * 11422078466838591377124622336 + (-2224841497474793776422046875 : Int) * 14277598083548239221405777920000) * (14277598083548239221405777920000 : Int) = (10889249285748891259747021579893 : Int) * 14277598083548239221405777920000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.lo)) = N3.frac (10889249285748891259747021579893) (14277598083548239221405777920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-275569872177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1375081499953 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1375081499953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (207766396976487001250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (228441569336771827542492446720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-159063167186172723369 : Int) * (-1375081499953 : Int) * (228441569336771827542492446720000 : Int) = (218724818521637198851579455501657 : Int) * 207766396976487001250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) - (1 : Rat))) = N3.frac (218724818521637198851579455501657) (228441569336771827542492446720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-1528019805639 : Int) * (11422078466838591377124622336 : Int) = (-2224841497471881717966703125 : Int) * 166213117581189601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.hi) = N3.frac (-2224841497471881717966703125) (11422078466838591377124622336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (228441569336771827542492446720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11422078466838591377124622336 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (228441569336771827542492446720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((218724818521637198851579455501657 : Int) * 11422078466838591377124622336 + (-2224841497471881717966703125 : Int) * 228441569336771827542492446720000) * (228441569336771827542492446720000 : Int) = (174227988572199564492245393001657 : Int) * 228441569336771827542492446720000 * 11422078466838591377124622336 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.hi)) = N3.frac (174227988572199564492245393001657) (228441569336771827542492446720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14277598083548239221405777920000 : Nat) := by decide +kernel
  have hInt79 : (838576358388 : Int) * 14277598083548239221405777920000 ≤ (10889249285748891259747021579893 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10889249285748891259747021579893 : Int) * 1099511627776 < ((838576358388 : Int)+1) * 14277598083548239221405777920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.lo))) = N3.frac (838576358388) 1099511627776 := root129_rdn_cert (838576358388 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (228441569336771827542492446720000 : Nat) := by decide +kernel
  have hInt83 : ((838576358390 : Int)-1) * 228441569336771827542492446720000 < (174227988572199564492245393001657 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (174227988572199564492245393001657 : Int) * 1099511627776 ≤ (838576358390 : Int) * 228441569336771827542492446720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.hi))) = N3.frac (838576358390) 1099511627776 := root129_rup_cert (838576358390 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P03.g.lo = N3.frac (209644089597) (274877906944) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (838576358388 : Int) * 274877906944 = (209644089597 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.lo))) = q11EdgeS005G037082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P03.g.hi = N3.frac (419288179195) (549755813888) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (838576358390 : Int) * 549755813888 = (419288179195 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P03AtanValue.hi))) = q11EdgeS005G037082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P03.l.lo = N3.frac (-275569872177) (1099511627776) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-275569872177 : Int) * 1099511627776 = (-275569872177 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.lo) = q11EdgeS005G037082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P03.l.hi = N3.frac (-17223117011) (68719476736) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-17223117011 : Int) * 68719476736 = (-17223117011 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P03LogValue.hi) = q11EdgeS005G037082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P03.a.lo = N3.frac (-1528019805641) (1099511627776) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1528019805641 : Int) * 1099511627776 = (-1528019805641 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P03AtanValue.lo = q11EdgeS005G037082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P03.a.hi = N3.frac (-1528019805639) (1099511627776) := by simp only [q11EdgeS005G037082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1528019805639 : Int) * 1099511627776 = (-1528019805639 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P03AtanValue.hi = q11EdgeS005G037082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P03_exact : edge (q11EdgeS005G037082X - pinnedEdge 3) q11EdgeS005G037082Y = q11EdgeS005G037082P03 := by
  rw [q11EdgeS005G037082P03U_exact]
  exact q11EdgeS005G037082P03AtU_exact

end Li2Lean.P0.Q11Data
end
