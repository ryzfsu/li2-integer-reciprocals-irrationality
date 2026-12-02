/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G028.Coordinates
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

def q11EdgeS005G028082F00U : Rat := ((8832360350679672227589 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082F00LogArgument : Rat := ((175444714632266022416494098729255793412752921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082F00AtanArgument : Rat := ((1261765764382810318227 : Rat) / 1410124652675000000000)
theorem q11EdgeS005G028082F00U_exact : q11EdgeS005G028082X + frequencyEdge 0 = q11EdgeS005G028082F00U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 2 + (1 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (8832360350679672227589 : Int) * 16113808892737770805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X + frequencyEdge 0) = N3.frac (8832360350679672227589) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082F00U = N3.frac (8832360350679672227589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8832360350679672227589 : Int) * 16113808892737770805000 = (8832360350679672227589 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X + frequencyEdge 0) = q11EdgeS005G028082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082F00LogArgument_exact : q11EdgeS005G028082F00U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082F00LogArgument := by
  have hBridge1 : q11EdgeS005G028082F00U = N3.frac (8832360350679672227589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8832360350679672227589 : Int) * (8832360350679672227589 : Int) * (259654837031674863180278301880710348025000000 : Int) = (78010589364258342568368473729255793412752921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00U * q11EdgeS005G028082F00U) = N3.frac (78010589364258342568368473729255793412752921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00U ^ 2) = (q11EdgeS005G028082F00U * q11EdgeS005G028082F00U) := pow_two q11EdgeS005G028082F00U
  have hBridge8 : (q11EdgeS005G028082F00U ^ 2) = N3.frac (78010589364258342568368473729255793412752921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((78010589364258342568368473729255793412752921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (175444714632266022416494098729255793412752921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082F00U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082F00LogArgument = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (175444714632266022416494098729255793412752921 : Int) * 259654837031674863180278301880710348025000000 = (175444714632266022416494098729255793412752921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082F00U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082F00AtanArgument_exact : q11EdgeS005G028082F00U / q11EdgeS005G028082Y = q11EdgeS005G028082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G028082F00U = N3.frac (8832360350679672227589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8832360350679672227589 : Int) * 3222761778547554161 * (1410124652675000000000 : Int) = (1261765764382810318227 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00U / q11EdgeS005G028082Y) = N3.frac (1261765764382810318227) (1410124652675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082F00AtanArgument = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1261765764382810318227 : Int) * 1410124652675000000000 = (1261765764382810318227 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F00U / q11EdgeS005G028082Y) = q11EdgeS005G028082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082F00LogK : Int := 0
def q11EdgeS005G028082F00LogDown : Rat := ((185730705015 : Rat) / 274877906944)
def q11EdgeS005G028082F00LogUp : Rat := ((742922820061 : Rat) / 1099511627776)
def q11EdgeS005G028082F00LogY : Rat := ((-89147201929 : Rat) / 460608611959)
theorem q11EdgeS005G028082F00LogK_exact : logRed q11EdgeS005G028082F00LogArgument = q11EdgeS005G028082F00LogK := by
  have hBridge1 : q11EdgeS005G028082F00LogArgument = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-117388039072139401118623938827530162453554519 : Int) * 175444714632266022416494098729255793412752921 + (79317263070051830712569394938771144926050622 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082F00LogArgument.num = (175444714632266022416494098729255793412752921 : Int) ∧ q11EdgeS005G028082F00LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (-117388039072139401118623938827530162453554519) (79317263070051830712569394938771144926050622) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 175444714632266022416494098729255793412752921 := by decide +kernel
  have hInt6 : (175444714632266022416494098729255793412752921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 175444714632266022416494098729255793412752921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (175444714632266022416494098729255793412752921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (175444714632266022416494098729255793412752921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082F00LogArgument / pow2z (-1 : Int)) = N3.frac (175444714632266022416494098729255793412752921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 129827418515837431590139150940355174012500000 < (175444714632266022416494098729255793412752921 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G028082F00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175444714632266022416494098729255793412752921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G028082F00LogArgument (-1) he hBridge43
theorem q11EdgeS005G028082F00LogDown_exact : rdn (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK) = q11EdgeS005G028082F00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogArgument = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175444714632266022416494098729255793412752921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (175444714632266022416494098729255793412752921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK) = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259654837031674863180278301880710348025000000 : Nat) := by decide +kernel
  have hInt17 : (742922820060 : Int) * 259654837031674863180278301880710348025000000 ≤ (175444714632266022416494098729255793412752921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (175444714632266022416494098729255793412752921 : Int) * 1099511627776 < ((742922820060 : Int)+1) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK)) = N3.frac (742922820060) 1099511627776 := root129_rdn_cert (742922820060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F00LogDown = N3.frac (185730705015) (274877906944) := by simp only [q11EdgeS005G028082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742922820060 : Int) * 274877906944 = (185730705015 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK)) = q11EdgeS005G028082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F00LogUp_exact : rup (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK) = q11EdgeS005G028082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogArgument = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (175444714632266022416494098729255793412752921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (175444714632266022416494098729255793412752921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK) = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259654837031674863180278301880710348025000000 : Nat) := by decide +kernel
  have hInt17 : ((742922820061 : Int)-1) * 259654837031674863180278301880710348025000000 < (175444714632266022416494098729255793412752921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (175444714632266022416494098729255793412752921 : Int) * 1099511627776 ≤ (742922820061 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK)) = N3.frac (742922820061) 1099511627776 := root129_rup_cert (742922820061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F00LogUp = N3.frac (742922820061) (1099511627776) := by simp only [q11EdgeS005G028082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (742922820061 : Int) * 1099511627776 = (742922820061 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082F00LogArgument / pow2z q11EdgeS005G028082F00LogK)) = q11EdgeS005G028082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F00LogY_exact : logCoordinate q11EdgeS005G028082F00LogDown = q11EdgeS005G028082F00LogY := by
  have hBridge1 : q11EdgeS005G028082F00LogDown = N3.frac (185730705015) (274877906944) := by simp only [q11EdgeS005G028082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((185730705015 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89147201929 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082F00LogDown - (1 : Rat)) = N3.frac (-89147201929) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((185730705015 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (460608611959 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F00LogDown + (1 : Rat)) = N3.frac (460608611959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-89147201929 : Int) * 274877906944 * (460608611959 : Int) = (-89147201929 : Int) * 274877906944 * (460608611959 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082F00LogDown - (1 : Rat)) / (q11EdgeS005G028082F00LogDown + (1 : Rat))) = N3.frac (-89147201929) (460608611959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082F00LogDown = ((q11EdgeS005G028082F00LogDown - (1 : Rat)) / (q11EdgeS005G028082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082F00LogDown = N3.frac (-89147201929) (460608611959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-89147201929 : Int) * 460608611959 = (-89147201929 : Int) * 460608611959 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082F00LogDown = q11EdgeS005G028082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082F00LogH0 : Rat := ((1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468 : Rat) / 1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465)
def q11EdgeS005G028082F00LogH1 : Rat := ((2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683 : Rat) / 7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265)
def q11EdgeS005G028082F00LogH2 : Rat := ((6800370185369892312639991768045096123809029760610148296815024779996000608 : Rat) / 33089908097352042343446672049457675396380086412071556449353276646891715065)
def q11EdgeS005G028082F00LogH3 : Rat := ((4589994564375033527850248883737069874954181646159 : Rat) / 31193309139407636243286754221300246825513978908373)
def q11EdgeS005G028082F00LogH4 : Rat := ((2405288240024692127883860 : Rat) / 21003869047668867143950419)
def q11EdgeS005G028082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F00LogP1 : Rat := ((7947223611769901321041 : Rat) / 212160293410796637817681)
def q11EdgeS005G028082F00LogP2 : Rat := ((63158363135473035235027000642242676949323681 : Rat) / 45011990100155319254382040723376979546196217761)
def q11EdgeS005G028082F00LogP3 : Rat := ((501933634790969004486429398402424393953277200536824592813404871921 : Rat) / 9549757026652826073144782698256183375578668517192368383651739292032241)
def q11EdgeS005G028082F00LogP4 : Rat := ((3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761 : Rat) / 2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121)
def q11EdgeS005G028082F00LogP5 : Rat := ((31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201 : Rat) / 429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401)
def q11EdgeS005G028082F00LogP6 : Rat := ((251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241 : Rat) / 91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081)
theorem q11EdgeS005G028082F00LogH6_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 6 0 = q11EdgeS005G028082F00LogH6 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082F00LogH5_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 5 1 = q11EdgeS005G028082F00LogH5 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7947223611769901321041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 212160293410796637817681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH6)) = q11EdgeS005G028082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 5 0 q11EdgeS005G028082F00LogH6 q11EdgeS005G028082F00LogH5 q11EdgeS005G028082F00LogH6_exact hBridge32
theorem q11EdgeS005G028082F00LogH4_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 4 2 = q11EdgeS005G028082F00LogH4 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH4 = N3.frac (2405288240024692127883860) (21003869047668867143950419) := by simp only [q11EdgeS005G028082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2333763227518763015994491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7947223611769901321041 : Int) * (1 : Int) * (2333763227518763015994491 : Int) = (7947223611769901321041 : Int) * 212160293410796637817681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH5) = N3.frac (7947223611769901321041) (2333763227518763015994491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2333763227518763015994491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21003869047668867143950419 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2333763227518763015994491 + (7947223611769901321041 : Int) * 9) * (21003869047668867143950419 : Int) = (2405288240024692127883860 : Int) * 9 * 2333763227518763015994491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH5)) = N3.frac (2405288240024692127883860) (21003869047668867143950419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21003869047668867143950419 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21003869047668867143950419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2405288240024692127883860 : Int) * 21003869047668867143950419 = (2405288240024692127883860 : Int) * 21003869047668867143950419 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH5)) = q11EdgeS005G028082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 4 1 q11EdgeS005G028082F00LogH5 q11EdgeS005G028082F00LogH4 q11EdgeS005G028082F00LogH5_exact hBridge32
theorem q11EdgeS005G028082F00LogH3_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 3 3 = q11EdgeS005G028082F00LogH3 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH3 = N3.frac (4589994564375033527850248883737069874954181646159) (31193309139407636243286754221300246825513978908373) := by simp only [q11EdgeS005G028082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F00LogH4 = N3.frac (2405288240024692127883860) (21003869047668867143950419) := by simp only [q11EdgeS005G028082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21003869047668867143950419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4456187019915376606183822031614320975073425558339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7947223611769901321041 : Int) * (2405288240024692127883860 : Int) * (4456187019915376606183822031614320975073425558339 : Int) = (19115363494236703095203836017535557125822298260 : Int) * 212160293410796637817681 * 21003869047668867143950419 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH4) = N3.frac (19115363494236703095203836017535557125822298260) (4456187019915376606183822031614320975073425558339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4456187019915376606183822031614320975073425558339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31193309139407636243286754221300246825513978908373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4456187019915376606183822031614320975073425558339 + (19115363494236703095203836017535557125822298260 : Int) * 7) * (31193309139407636243286754221300246825513978908373 : Int) = (4589994564375033527850248883737069874954181646159 : Int) * 7 * 4456187019915376606183822031614320975073425558339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH4)) = N3.frac (4589994564375033527850248883737069874954181646159) (31193309139407636243286754221300246825513978908373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31193309139407636243286754221300246825513978908373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31193309139407636243286754221300246825513978908373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4589994564375033527850248883737069874954181646159 : Int) * 31193309139407636243286754221300246825513978908373 = (4589994564375033527850248883737069874954181646159 : Int) * 31193309139407636243286754221300246825513978908373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH4)) = q11EdgeS005G028082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 3 2 q11EdgeS005G028082F00LogH4 q11EdgeS005G028082F00LogH3 q11EdgeS005G028082F00LogH4_exact hBridge32
theorem q11EdgeS005G028082F00LogH2_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 2 4 = q11EdgeS005G028082F00LogH2 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH2 = N3.frac (6800370185369892312639991768045096123809029760610148296815024779996000608) (33089908097352042343446672049457675396380086412071556449353276646891715065) := by simp only [q11EdgeS005G028082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F00LogH3 = N3.frac (4589994564375033527850248883737069874954181646159) (31193309139407636243286754221300246825513978908373) := by simp only [q11EdgeS005G028082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31193309139407636243286754221300246825513978908373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6617981619470408468689334409891535079276017282414311289870655329378343013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7947223611769901321041 : Int) * (4589994564375033527850248883737069874954181646159 : Int) * (6617981619470408468689334409891535079276017282414311289870655329378343013 : Int) = (36477713179896768790131471630712208906602495639167401388873890123531519 : Int) * 212160293410796637817681 * 31193309139407636243286754221300246825513978908373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH3) = N3.frac (36477713179896768790131471630712208906602495639167401388873890123531519) (6617981619470408468689334409891535079276017282414311289870655329378343013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6617981619470408468689334409891535079276017282414311289870655329378343013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33089908097352042343446672049457675396380086412071556449353276646891715065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6617981619470408468689334409891535079276017282414311289870655329378343013 + (36477713179896768790131471630712208906602495639167401388873890123531519 : Int) * 5) * (33089908097352042343446672049457675396380086412071556449353276646891715065 : Int) = (6800370185369892312639991768045096123809029760610148296815024779996000608 : Int) * 5 * 6617981619470408468689334409891535079276017282414311289870655329378343013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH3)) = N3.frac (6800370185369892312639991768045096123809029760610148296815024779996000608) (33089908097352042343446672049457675396380086412071556449353276646891715065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33089908097352042343446672049457675396380086412071556449353276646891715065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33089908097352042343446672049457675396380086412071556449353276646891715065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6800370185369892312639991768045096123809029760610148296815024779996000608 : Int) * 33089908097352042343446672049457675396380086412071556449353276646891715065 = (6800370185369892312639991768045096123809029760610148296815024779996000608 : Int) * 33089908097352042343446672049457675396380086412071556449353276646891715065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH3)) = q11EdgeS005G028082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 2 3 q11EdgeS005G028082F00LogH3 q11EdgeS005G028082F00LogH2 q11EdgeS005G028082F00LogH3_exact hBridge32
theorem q11EdgeS005G028082F00LogH1_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 1 5 = q11EdgeS005G028082F00LogH1 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH1 = N3.frac (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683) (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265) := by simp only [q11EdgeS005G028082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F00LogH2 = N3.frac (6800370185369892312639991768045096123809029760610148296815024779996000608) (33089908097352042343446672049457675396380086412071556449353276646891715065) := by simp only [q11EdgeS005G028082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33089908097352042343446672049457675396380086412071556449353276646891715065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7947223611769901321041 : Int) * (6800370185369892312639991768045096123809029760610148296815024779996000608 : Int) * (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) = (54044062505947668944824046464583063472364985324305048816158038191043100268404026746795839192928 : Int) * 212160293410796637817681 * 33089908097352042343446672049457675396380086412071556449353276646891715065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH2) = N3.frac (54044062505947668944824046464583063472364985324305048816158038191043100268404026746795839192928) (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 + (54044062505947668944824046464583063472364985324305048816158038191043100268404026746795839192928 : Int) * 3) * (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) = (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683 : Int) * 3 * 7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH2)) = N3.frac (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683) (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683 : Int) * 7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 = (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683 : Int) * 7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH2)) = q11EdgeS005G028082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 1 4 q11EdgeS005G028082F00LogH2 q11EdgeS005G028082F00LogH1 q11EdgeS005G028082F00LogH2_exact hBridge32
theorem q11EdgeS005G028082F00LogH0_exact : hsum (q11EdgeS005G028082F00LogY ^ 2) 0 6 = q11EdgeS005G028082F00LogH0 := by
  have hBridge1 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge8 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F00LogH0 = N3.frac (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468) (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465) := by simp only [q11EdgeS005G028082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F00LogH1 = N3.frac (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683) (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265) := by simp only [q11EdgeS005G028082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7947223611769901321041 : Int) * (2394165599462782608885600484667335765267638067755506082448387326248934109601838593003896129547683 : Int) * (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) = (19026969382537866122913136580156118512187658657370436946978761246717213285590089701532203351009017458542021015500698003 : Int) * 212160293410796637817681 * 7020364610870504819822329314608258105385819247293603100896687864173673028000303698771300871064265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH1) = N3.frac (19026969382537866122913136580156118512187658657370436946978761246717213285590089701532203351009017458542021015500698003) (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 + (19026969382537866122913136580156118512187658657370436946978761246717213285590089701532203351009017458542021015500698003 : Int) * 1) * (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) = (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468 : Int) * 1 * 1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH1)) = N3.frac (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468) (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468 : Int) * 1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 = (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468 : Int) * 1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F00LogY ^ 2) * q11EdgeS005G028082F00LogH1)) = q11EdgeS005G028082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 0 5 q11EdgeS005G028082F00LogH1 q11EdgeS005G028082F00LogH0 q11EdgeS005G028082F00LogH1_exact hBridge32
theorem q11EdgeS005G028082F00LogP0_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F00LogP0 := by
  have hBridge1 : q11EdgeS005G028082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082F00LogP1_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F00LogP1 := by
  have hBridge1 : q11EdgeS005G028082F00LogP1 = N3.frac (7947223611769901321041) (212160293410796637817681) := by simp only [q11EdgeS005G028082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge10 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7947223611769901321041 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 1 * 212160293410796637817681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogP0 * (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7947223611769901321041 : Int) * 212160293410796637817681 = (7947223611769901321041 : Int) * 212160293410796637817681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F00LogP0 * (q11EdgeS005G028082F00LogY ^ 2)) = q11EdgeS005G028082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 0 q11EdgeS005G028082F00LogP0 q11EdgeS005G028082F00LogP1 q11EdgeS005G028082F00LogP0_exact hBridge19
theorem q11EdgeS005G028082F00LogP2_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F00LogP2 := by
  have hBridge1 : q11EdgeS005G028082F00LogP2 = N3.frac (63158363135473035235027000642242676949323681) (45011990100155319254382040723376979546196217761) := by simp only [q11EdgeS005G028082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F00LogP1 = N3.frac (7947223611769901321041) (212160293410796637817681) := by simp only [q11EdgeS005G028082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge10 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge9.trans hBridge8
  have hInt11 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (45011990100155319254382040723376979546196217761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7947223611769901321041 : Int) * (7947223611769901321041 : Int) * (45011990100155319254382040723376979546196217761 : Int) = (63158363135473035235027000642242676949323681 : Int) * 212160293410796637817681 * 212160293410796637817681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogP1 * (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (63158363135473035235027000642242676949323681) (45011990100155319254382040723376979546196217761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45011990100155319254382040723376979546196217761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (45011990100155319254382040723376979546196217761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63158363135473035235027000642242676949323681 : Int) * 45011990100155319254382040723376979546196217761 = (63158363135473035235027000642242676949323681 : Int) * 45011990100155319254382040723376979546196217761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F00LogP1 * (q11EdgeS005G028082F00LogY ^ 2)) = q11EdgeS005G028082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 1 q11EdgeS005G028082F00LogP1 q11EdgeS005G028082F00LogP2 q11EdgeS005G028082F00LogP1_exact hBridge19
theorem q11EdgeS005G028082F00LogP3_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F00LogP3 := by
  have hBridge1 : q11EdgeS005G028082F00LogP3 = N3.frac (501933634790969004486429398402424393953277200536824592813404871921) (9549757026652826073144782698256183375578668517192368383651739292032241) := by simp only [q11EdgeS005G028082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F00LogP2 = N3.frac (63158363135473035235027000642242676949323681) (45011990100155319254382040723376979546196217761) := by simp only [q11EdgeS005G028082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge10 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge9.trans hBridge8
  have hInt11 : (45011990100155319254382040723376979546196217761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9549757026652826073144782698256183375578668517192368383651739292032241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63158363135473035235027000642242676949323681 : Int) * (7947223611769901321041 : Int) * (9549757026652826073144782698256183375578668517192368383651739292032241 : Int) = (501933634790969004486429398402424393953277200536824592813404871921 : Int) * 45011990100155319254382040723376979546196217761 * 212160293410796637817681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogP2 * (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (501933634790969004486429398402424393953277200536824592813404871921) (9549757026652826073144782698256183375578668517192368383651739292032241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9549757026652826073144782698256183375578668517192368383651739292032241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9549757026652826073144782698256183375578668517192368383651739292032241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (501933634790969004486429398402424393953277200536824592813404871921 : Int) * 9549757026652826073144782698256183375578668517192368383651739292032241 = (501933634790969004486429398402424393953277200536824592813404871921 : Int) * 9549757026652826073144782698256183375578668517192368383651739292032241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F00LogP2 * (q11EdgeS005G028082F00LogY ^ 2)) = q11EdgeS005G028082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 2 q11EdgeS005G028082F00LogP2 q11EdgeS005G028082F00LogP3 q11EdgeS005G028082F00LogP2_exact hBridge19
theorem q11EdgeS005G028082F00LogP4_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F00LogP4 := by
  have hBridge1 : q11EdgeS005G028082F00LogP4 = N3.frac (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761) (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121) := by simp only [q11EdgeS005G028082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F00LogP3 = N3.frac (501933634790969004486429398402424393953277200536824592813404871921) (9549757026652826073144782698256183375578668517192368383651739292032241) := by simp only [q11EdgeS005G028082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge10 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge9.trans hBridge8
  have hInt11 : (9549757026652826073144782698256183375578668517192368383651739292032241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (501933634790969004486429398402424393953277200536824592813404871921 : Int) * (7947223611769901321041 : Int) * (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 : Int) = (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761 : Int) * 9549757026652826073144782698256183375578668517192368383651739292032241 * 212160293410796637817681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogP3 * (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761) (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761 : Int) * 2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 = (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761 : Int) * 2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F00LogP3 * (q11EdgeS005G028082F00LogY ^ 2)) = q11EdgeS005G028082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 3 q11EdgeS005G028082F00LogP3 q11EdgeS005G028082F00LogP4 q11EdgeS005G028082F00LogP3_exact hBridge19
theorem q11EdgeS005G028082F00LogP5_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F00LogP5 := by
  have hBridge1 : q11EdgeS005G028082F00LogP5 = N3.frac (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201) (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401) := by simp only [q11EdgeS005G028082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F00LogP4 = N3.frac (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761) (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121) := by simp only [q11EdgeS005G028082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge10 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge9.trans hBridge8
  have hInt11 : (2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3988978833952279290524194518518859472855055634775986208096719643807339452436163307389761 : Int) * (7947223611769901321041 : Int) * (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 : Int) = (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201 : Int) * 2026079252776480467481191721387664676879024313793247648166432284032806068686956334421731853121 * 212160293410796637817681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogP4 * (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201) (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201 : Int) * 429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 = (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201 : Int) * 429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F00LogP4 * (q11EdgeS005G028082F00LogY ^ 2)) = q11EdgeS005G028082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 4 q11EdgeS005G028082F00LogP4 q11EdgeS005G028082F00LogP5 q11EdgeS005G028082F00LogP4_exact hBridge19
theorem q11EdgeS005G028082F00LogP6_exact : (q11EdgeS005G028082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F00LogP6 := by
  have hBridge1 : q11EdgeS005G028082F00LogP6 = N3.frac (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241) (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081) := by simp only [q11EdgeS005G028082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F00LogP5 = N3.frac (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201) (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401) := by simp only [q11EdgeS005G028082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge10 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge9.trans hBridge8
  have hInt11 : (429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31701306776035922498784654853257420344644832568234054501926192326630458815558374126061879114927959751377261201 : Int) * (7947223611769901321041 : Int) * (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 : Int) = (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241 : Int) * 429853568742585704482324205825768049461186074450081247059167513246765485914084828319142182521898251917180877468832401 * 212160293410796637817681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F00LogP5 * (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241) (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241 : Int) * 91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 = (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241 : Int) * 91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F00LogP5 * (q11EdgeS005G028082F00LogY ^ 2)) = q11EdgeS005G028082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00LogY ^ 2) 5 q11EdgeS005G028082F00LogP5 q11EdgeS005G028082F00LogP6 q11EdgeS005G028082F00LogP5_exact hBridge19
def q11EdgeS005G028082F00LogPositive : QI := ⟨((-215520344697 : Rat) / 549755813888), ((-431040686949 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082F00LogPositive_exact : logPos q11EdgeS005G028082F00LogArgument q11EdgeS005G028082F00LogK = q11EdgeS005G028082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082F00LogArgument q11EdgeS005G028082F00LogK q11EdgeS005G028082F00LogDown q11EdgeS005G028082F00LogUp q11EdgeS005G028082F00LogY q11EdgeS005G028082F00LogH0 q11EdgeS005G028082F00LogP6 q11EdgeS005G028082F00LogPositive
    q11EdgeS005G028082F00LogDown_exact q11EdgeS005G028082F00LogUp_exact q11EdgeS005G028082F00LogY_exact q11EdgeS005G028082F00LogH0_exact q11EdgeS005G028082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F00LogDown = N3.frac (185730705015) (274877906944) := by simp only [q11EdgeS005G028082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F00LogUp = N3.frac (742922820061) (1099511627776) := by simp only [q11EdgeS005G028082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F00LogY = N3.frac (-89147201929) (460608611959) := by simp only [q11EdgeS005G028082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082F00LogH0 = N3.frac (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468) (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465) := by simp only [q11EdgeS005G028082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F00LogP6 = N3.frac (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241) (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081) := by simp only [q11EdgeS005G028082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (185730705015 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (460608611959 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-89147201929 : Int) * 1 < (0 : Int) * 460608611959 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082F00LogY) = N3.frac (89147201929) (460608611959) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89147201929) (460608611959))
  have hInt18 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-89147201929 : Int) * (1508469585075597332154166509766442409895197406626901958006994194646759621977894019827359865789386460351573761445004967468 : Int) * (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) = (-134475842704489120099841166404838192142876550935885551614134989864505410845987024559711179674476773765980298444475932663277871845772 : Int) * 460608611959 * 1489442615693059466031253373186286291383009747969531521060015433400042408692303930125827662438377442893031740429504269465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0) = N3.frac (-134475842704489120099841166404838192142876550935885551614134989864505410845987024559711179674476773765980298444475932663277871845772) (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-134475842704489120099841166404838192142876550935885551614134989864505410845987024559711179674476773765980298444475932663277871845772 : Int) * (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) = (-268951685408978240199682332809676384285753101871771103228269979729010821691974049119422359348953547531960596888951865326555743691544 : Int) * 1 * 686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) = N3.frac (-268951685408978240199682332809676384285753101871771103228269979729010821691974049119422359348953547531960596888951865326555743691544) (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42006519371114079405371903318299082305985579736060425772299159615263059271684514016070926643794597538102953365153623488833801589726973113719717158806679 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (89147201929 : Int) * (251937373734473850232103589307378510712415290720789332616206339971041175122120432609736792552888418897696944061233648128818414230241 : Int) * (42006519371114079405371903318299082305985579736060425772299159615263059271684514016070926643794597538102953365153623488833801589726973113719717158806679 : Int) = (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * 460608611959 * 91197859268105025433966938857608087447456391287373797116675459157604185431830974143349270646446179852597386388229572074851292717027783482081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) = N3.frac (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889) (42006519371114079405371903318299082305985579736060425772299159615263059271684514016070926643794597538102953365153623488833801589726973113719717158806679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (460608611959 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-89147201929 : Int) * (-89147201929 : Int) * (212160293410796637817681 : Int) = (7947223611769901321041 : Int) * 460608611959 * 460608611959 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) = N3.frac (7947223611769901321041) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082F00LogY ^ 2) = (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogY) := pow_two q11EdgeS005G028082F00LogY
  have hBridge39 : (q11EdgeS005G028082F00LogY ^ 2) = N3.frac (7947223611769901321041) (212160293410796637817681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 212160293410796637817681 - (7947223611769901321041 : Int) * 1) * (212160293410796637817681 : Int) = (204213069799026736496640 : Int) * 1 * 212160293410796637817681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2)) = N3.frac (204213069799026736496640) (212160293410796637817681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42006519371114079405371903318299082305985579736060425772299159615263059271684514016070926643794597538102953365153623488833801589726973113719717158806679 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (212160293410796637817681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (40433014747664124285460573909032016939290874564795419628693620881234564829277209820472402558089937899532912360615865616206065344087729915419583850741760 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (204213069799026736496640 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * 212160293410796637817681 * (40433014747664124285460573909032016939290874564795419628693620881234564829277209820472402558089937899532912360615865616206065344087729915419583850741760 : Int) = (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * 42006519371114079405371903318299082305985579736060425772299159615263059271684514016070926643794597538102953365153623488833801589726973113719717158806679 * (204213069799026736496640 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))) = N3.frac (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889) (40433014747664124285460573909032016939290874564795419628693620881234564829277209820472402558089937899532912360615865616206065344087729915419583850741760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40433014747664124285460573909032016939290874564795419628693620881234564829277209820472402558089937899532912360615865616206065344087729915419583850741760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * (20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 : Int) = (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * 1 * 40433014747664124285460573909032016939290874564795419628693620881234564829277209820472402558089937899532912360615865616206065344087729915419583850741760 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2)))) = N3.frac (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889) (20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G028082F00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G028082F00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G028082F00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((742922820061 : Int) * 274877906944 - (185730705015 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082F00LogUp - q11EdgeS005G028082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (742922820060 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185730705015 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (742922820060 : Int) = (1 : Int) * 1099511627776 * (185730705015 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F00LogUp - q11EdgeS005G028082F00LogDown) / q11EdgeS005G028082F00LogDown) = N3.frac (1) (742922820060) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-268951685408978240199682332809676384285753101871771103228269979729010821691974049119422359348953547531960596888951865326555743691544 : Int) * 20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 - (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * 686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935) * (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) = (-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431 : Int) * 686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 * 20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) = N3.frac (-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431) (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082F00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431 : Int) * 1 + (0 : Int) * 4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280) * (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) = (-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431 : Int) * 4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogK : Rat) * L2.lo)) = N3.frac (-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431) (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-268951685408978240199682332809676384285753101871771103228269979729010821691974049119422359348953547531960596888951865326555743691544 : Int) * 20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 + (22459511929769081155211442194430557344114975569193446593006092447328431650985121440517042297253127291678529065273013370589108177556861525334889 : Int) * 686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935) * (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) = (-1830781638311504545990114766860640958632163861117063751446780363223229770296314866517968409226175217021941186452670914944417573752117810591819576559387713 : Int) * 686050095806962391438701326736371957807917942448012332538951685113511341839497109581018003811786635343095139272563944048737957531935 * 20216507373832062142730286954516008469645437282397709814346810440617282414638604910236201279044968949766456180307932808103032672043864957709791925370880 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) = N3.frac (-1830781638311504545990114766860640958632163861117063751446780363223229770296314866517968409226175217021941186452670914944417573752117810591819576559387713) (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (742922820060 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1830781638311504545990114766860640958632163861117063751446780363223229770296314866517968409226175217021941186452670914944417573752117810591819576559387713 : Int) * 742922820060 + (1 : Int) * 4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280) * (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 : Int) = (-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165 : Int) * 4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 * 742922820060 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogUp - q11EdgeS005G028082F00LogDown) / q11EdgeS005G028082F00LogDown)) = N3.frac (-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165) (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082F00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165 : Int) * 1 + (0 : Int) * 934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656) * (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 : Int) = (-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165 : Int) * 934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogUp - q11EdgeS005G028082F00LogDown) / q11EdgeS005G028082F00LogDown)) + ((q11EdgeS005G028082F00LogK : Rat) * L2.hi)) = N3.frac (-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165) (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 : Nat) := by decide +kernel
  have hInt114 : (-431040689394 : Int) * 4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 ≤ (-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-1830781648687799057543430260568327252459081354098182464414152689192044480962050289273094514745048758352885995208151343100549750964285788623089601264106431 : Int) * 1099511627776 < ((-431040689394 : Int)+1) * 4670013203355206354970696286493197956488096012233870967114113211782592237781517734264562495459387827396051377651132478671800547242132805230961934760673280 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogK : Rat) * L2.lo))) = N3.frac (-431040689394) 1099511627776 := root129_rdn_cert (-431040689394 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 : Nat) := by decide +kernel
  have hInt118 : ((-431040686949 : Int)-1) * 934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 < (-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-366156327661043709102061963419986891422627106955156110539951988101303245095556681565598709443427256486517804463599368540844164405993438019089889626289165 : Int) * 1099511627776 ≤ (-431040686949 : Int) * 934002640671041270994139257298639591297619202446774193422822642356518447556303546852912499091877565479210275530226495734360109448426561046192386952134656 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogUp - q11EdgeS005G028082F00LogDown) / q11EdgeS005G028082F00LogDown)) + ((q11EdgeS005G028082F00LogK : Rat) * L2.hi))) = N3.frac (-431040686949) 1099511627776 := root129_rup_cert (-431040686949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082F00LogPositive.lo = N3.frac (-215520344697) (549755813888) := by simp only [q11EdgeS005G028082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082F00LogPositive.hi = N3.frac (-431040686949) (1099511627776) := by simp only [q11EdgeS005G028082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-431040689394 : Int) * 549755813888 = (-215520344697 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogK : Rat) * L2.lo))) = q11EdgeS005G028082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-431040686949 : Int) * 1099511627776 = (-431040686949 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082F00LogY * q11EdgeS005G028082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F00LogY) * q11EdgeS005G028082F00LogP6) / ((1 : Rat) - (q11EdgeS005G028082F00LogY ^ 2))))) + ((q11EdgeS005G028082F00LogUp - q11EdgeS005G028082F00LogDown) / q11EdgeS005G028082F00LogDown)) + ((q11EdgeS005G028082F00LogK : Rat) * L2.hi))) = q11EdgeS005G028082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082F00LogValue : QI := ⟨((-215520344697 : Rat) / 549755813888), ((-431040686949 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082F00LogValue_exact : logI q11EdgeS005G028082F00LogArgument = q11EdgeS005G028082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082F00LogArgument q11EdgeS005G028082F00LogK q11EdgeS005G028082F00LogPositive q11EdgeS005G028082F00LogValue q11EdgeS005G028082F00LogK_exact q11EdgeS005G028082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F00LogArgument = N3.frac (175444714632266022416494098729255793412752921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (175444714632266022416494098729255793412752921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F00LogPositive.lo = N3.frac (-215520344697) (549755813888) := by simp only [q11EdgeS005G028082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082F00LogPositive.hi = N3.frac (-431040686949) (1099511627776) := by simp only [q11EdgeS005G028082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082F00LogValue.lo = N3.frac (-215520344697) (549755813888) := by simp only [q11EdgeS005G028082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082F00LogValue.hi = N3.frac (-431040686949) (1099511627776) := by simp only [q11EdgeS005G028082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-215520344697 : Int) * 549755813888 = (-215520344697 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F00LogPositive.lo = q11EdgeS005G028082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-431040686949 : Int) * 1099511627776 = (-431040686949 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082F00LogPositive.hi = q11EdgeS005G028082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082F00AtanMagnitude : Rat := ((1261765764382810318227 : Rat) / 1410124652675000000000)
def q11EdgeS005G028082F00AtanReduced : Rat := ((1261765764382810318227 : Rat) / 1410124652675000000000)
def q11EdgeS005G028082F00AtanRatio : Rat := ((816689099506241272908 : Rat) / 9425795903848430954681)
def q11EdgeS005G028082F00AtanDown : Rat := ((47633068355 : Rat) / 549755813888)
def q11EdgeS005G028082F00AtanUp : Rat := ((95266136711 : Rat) / 1099511627776)
def q11EdgeS005G028082F00AtanIndex : Nat := 3
theorem q11EdgeS005G028082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082F00AtanArgument = q11EdgeS005G028082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082F00AtanArgument = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1410124652675000000000 ≤ (1261765764382810318227 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G028082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082F00AtanMagnitude = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1261765764382810318227 : Int) * 1410124652675000000000 = (1261765764382810318227 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F00AtanArgument = q11EdgeS005G028082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082F00AtanMagnitude = q11EdgeS005G028082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G028082F00AtanMagnitude = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1261765764382810318227 : Int) * 1 ≤ (1 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082F00AtanReduced = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1261765764382810318227 : Int) * 1410124652675000000000 = (1261765764382810318227 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F00AtanMagnitude = q11EdgeS005G028082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082F00AtanIndex_exact : atIdx q11EdgeS005G028082F00AtanReduced = q11EdgeS005G028082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G028082F00AtanReduced = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1410124652675000000000 ≤ (1261765764382810318227 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1410124652675000000000 ≤ (1261765764382810318227 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1410124652675000000000 ≤ (1261765764382810318227 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G028082F00AtanIndex]
theorem q11EdgeS005G028082F00AtanRatio_exact : (q11EdgeS005G028082F00AtanReduced - (q11EdgeS005G028082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082F00AtanReduced * ((q11EdgeS005G028082F00AtanIndex : Rat) / 4)) = q11EdgeS005G028082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G028082F00AtanReduced = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G028082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1261765764382810318227 : Int) * 4 - (3 : Int) * 1410124652675000000000) * (1410124652675000000000 : Int) = (204172274876560318227 : Int) * 1410124652675000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082F00AtanReduced - ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (204172274876560318227) (1410124652675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5640498610700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1261765764382810318227 : Int) * (3 : Int) * (5640498610700000000000 : Int) = (3785297293148430954681 : Int) * 1410124652675000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F00AtanReduced * ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3785297293148430954681) (5640498610700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5640498610700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5640498610700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5640498610700000000000 + (3785297293148430954681 : Int) * 1) * (5640498610700000000000 : Int) = (9425795903848430954681 : Int) * 1 * 5640498610700000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082F00AtanReduced * ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9425795903848430954681) (5640498610700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5640498610700000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9425795903848430954681 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9425795903848430954681 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (204172274876560318227 : Int) * 5640498610700000000000 * (9425795903848430954681 : Int) = (816689099506241272908 : Int) * 1410124652675000000000 * (9425795903848430954681 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082F00AtanReduced - ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F00AtanReduced * ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (816689099506241272908) (9425795903848430954681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082F00AtanRatio = N3.frac (816689099506241272908) (9425795903848430954681) := by simp only [q11EdgeS005G028082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9425795903848430954681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9425795903848430954681 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (816689099506241272908 : Int) * 9425795903848430954681 = (816689099506241272908 : Int) * 9425795903848430954681 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082F00AtanReduced - ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F00AtanReduced * ((q11EdgeS005G028082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082F00AtanDown_exact : rdn q11EdgeS005G028082F00AtanRatio = q11EdgeS005G028082F00AtanDown := by
  have hBridge1 : q11EdgeS005G028082F00AtanRatio = N3.frac (816689099506241272908) (9425795903848430954681) := by simp only [q11EdgeS005G028082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9425795903848430954681 : Nat) := by decide +kernel
  have hInt3 : (95266136710 : Int) * 9425795903848430954681 ≤ (816689099506241272908 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (816689099506241272908 : Int) * 1099511627776 < ((95266136710 : Int)+1) * 9425795903848430954681 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082F00AtanRatio) = N3.frac (95266136710) 1099511627776 := root129_rdn_cert (95266136710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95266136710 : Int) * 549755813888 = (47633068355 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082F00AtanRatio) = q11EdgeS005G028082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082F00AtanUp_exact : rup q11EdgeS005G028082F00AtanRatio = q11EdgeS005G028082F00AtanUp := by
  have hBridge1 : q11EdgeS005G028082F00AtanRatio = N3.frac (816689099506241272908) (9425795903848430954681) := by simp only [q11EdgeS005G028082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9425795903848430954681 : Nat) := by decide +kernel
  have hInt3 : ((95266136711 : Int)-1) * 9425795903848430954681 < (816689099506241272908 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (816689099506241272908 : Int) * 1099511627776 ≤ (95266136711 : Int) * 9425795903848430954681 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082F00AtanRatio) = N3.frac (95266136711) 1099511627776 := root129_rup_cert (95266136711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F00AtanUp = N3.frac (95266136711) (1099511627776) := by simp only [q11EdgeS005G028082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95266136711 : Int) * 1099511627776 = (95266136711 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082F00AtanRatio) = q11EdgeS005G028082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082F00AtanH0 : Rat := ((1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G028082F00AtanH1 : Rat := ((1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G028082F00AtanH2 : Rat := ((19029647005823905087641106274969778775519304628472498743143130409129248637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G028082F00AtanH3 : Rat := ((8990564050649197915671720873760203392901307673839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G028082F00AtanH4 : Rat := ((3304125821132021308787759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G028082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F00AtanP1 : Rat := ((2268909200912102406025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G028082F00AtanP2 : Rat := ((5147948961983595081576446659076593956300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G028082F00AtanP3 : Rat := ((11680228765670485763982688658573380679828720280553773770711265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G028082F00AtanP4 : Rat := ((26501378515187974078459816925831922911498898130865064355875291195865532052135375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G028082F00AtanP5 : Rat := ((60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G028082F00AtanP6 : Rat := ((136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G028082F00AtanH6_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 6 0 = q11EdgeS005G028082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082F00AtanH5_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 5 1 = q11EdgeS005G028082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2268909200912102406025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH6)) = q11EdgeS005G028082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F00AtanDown ^ 2) 5 0 q11EdgeS005G028082F00AtanH6 q11EdgeS005G028082F00AtanH5 q11EdgeS005G028082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0b7846cc8b56c23 : q11EdgeS005G028082F00AtanH4 = N3.frac (3304125821132021308787759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanH4_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 4 2 = q11EdgeS005G028082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH4 = N3.frac (3304125821132021308787759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0b7846cc8b56c23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2268909200912102406025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2268909200912102406025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH5) = N3.frac (-2268909200912102406025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2268909200912102406025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304125821132021308787759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH5)) = N3.frac (3304125821132021308787759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304125821132021308787759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304125821132021308787759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH5)) = q11EdgeS005G028082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F00AtanDown ^ 2) 4 1 q11EdgeS005G028082F00AtanH5 q11EdgeS005G028082F00AtanH4 q11EdgeS005G028082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c6ac229e88aab42 : q11EdgeS005G028082F00AtanH3 = N3.frac (8990564050649197915671720873760203392901307673839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanH3_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 3 3 = q11EdgeS005G028082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH3 = N3.frac (8990564050649197915671720873760203392901307673839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c6ac229e88aab42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F00AtanH4 = N3.frac (3304125821132021308787759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0b7846cc8b56c23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2268909200912102406025 : Int) * (3304125821132021308787759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7496761476537698673368432667399684459967847975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH4) = N3.frac (-7496761476537698673368432667399684459967847975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7496761476537698673368432667399684459967847975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8990564050649197915671720873760203392901307673839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH4)) = N3.frac (8990564050649197915671720873760203392901307673839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8990564050649197915671720873760203392901307673839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8990564050649197915671720873760203392901307673839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH4)) = q11EdgeS005G028082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F00AtanDown ^ 2) 3 2 q11EdgeS005G028082F00AtanH4 q11EdgeS005G028082F00AtanH3 q11EdgeS005G028082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f4f2ec5931c2e2a : q11EdgeS005G028082F00AtanH2 = N3.frac (19029647005823905087641106274969778775519304628472498743143130409129248637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanH2_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 2 4 = q11EdgeS005G028082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH2 = N3.frac (19029647005823905087641106274969778775519304628472498743143130409129248637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f4f2ec5931c2e2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F00AtanH3 = N3.frac (8990564050649197915671720873760203392901307673839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c6ac229e88aab42
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2268909200912102406025 : Int) * (8990564050649197915671720873760203392901307673839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20398773495907546225607395052427155735033888476762557553477347848479975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH3) = N3.frac (-20398773495907546225607395052427155735033888476762557553477347848479975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20398773495907546225607395052427155735033888476762557553477347848479975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19029647005823905087641106274969778775519304628472498743143130409129248637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH3)) = N3.frac (19029647005823905087641106274969778775519304628472498743143130409129248637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19029647005823905087641106274969778775519304628472498743143130409129248637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19029647005823905087641106274969778775519304628472498743143130409129248637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH3)) = q11EdgeS005G028082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F00AtanDown ^ 2) 2 3 q11EdgeS005G028082F00AtanH3 q11EdgeS005G028082F00AtanH2 q11EdgeS005G028082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8092c131d7c5b031 : q11EdgeS005G028082F00AtanH1 = N3.frac (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanH1_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 1 5 = q11EdgeS005G028082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH1 = N3.frac (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8092c131d7c5b031
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F00AtanH2 = N3.frac (19029647005823905087641106274969778775519304628472498743143130409129248637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f4f2ec5931c2e2a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2268909200912102406025 : Int) * (19029647005823905087641106274969778775519304628472498743143130409129248637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-8635308236324659730618826668671070462166629100891394093154114065247550787738778141401630367585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH2) = N3.frac (-8635308236324659730618826668671070462166629100891394093154114065247550787738778141401630367585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-8635308236324659730618826668671070462166629100891394093154114065247550787738778141401630367585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH2)) = N3.frac (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH2)) = q11EdgeS005G028082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F00AtanDown ^ 2) 1 4 q11EdgeS005G028082F00AtanH2 q11EdgeS005G028082F00AtanH1 q11EdgeS005G028082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3849d7bee0aa71ad : q11EdgeS005G028082F00AtanH0 = N3.frac (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanH0_exact : hsum (-q11EdgeS005G028082F00AtanDown ^ 2) 0 6 = q11EdgeS005G028082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge8 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (-2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F00AtanH0 = N3.frac (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3849d7bee0aa71ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F00AtanH1 = N3.frac (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8092c131d7c5b031
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2268909200912102406025 : Int) * (1918759243707934047430514041007760720448867529744369503788746711743083529897136093168380565266591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4353490502384078595977045655415073895830787736637173107212059948345981486452260744713523664970317251569707196649610775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH1) = N3.frac (-4353490502384078595977045655415073895830787736637173107212059948345981486452260744713523664970317251569707196649610775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4353490502384078595977045655415073895830787736637173107212059948345981486452260744713523664970317251569707196649610775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH1)) = N3.frac (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F00AtanDown ^ 2)) * q11EdgeS005G028082F00AtanH1)) = q11EdgeS005G028082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F00AtanDown ^ 2) 0 5 q11EdgeS005G028082F00AtanH1 q11EdgeS005G028082F00AtanH0 q11EdgeS005G028082F00AtanH1_exact hBridge33
theorem q11EdgeS005G028082F00AtanP0_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b5a7dd5a41e98f19 : q11EdgeS005G028082F00AtanP1 = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanP1_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP1 = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5a7dd5a41e98f19
  have hBridge2 : q11EdgeS005G028082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge10 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2268909200912102406025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F00AtanP0 * (q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2268909200912102406025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2268909200912102406025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F00AtanP0 * (q11EdgeS005G028082F00AtanDown ^ 2)) = q11EdgeS005G028082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00AtanDown ^ 2) 0 q11EdgeS005G028082F00AtanP0 q11EdgeS005G028082F00AtanP1 q11EdgeS005G028082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4a84384553821fc : q11EdgeS005G028082F00AtanP2 = N3.frac (5147948961983595081576446659076593956300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanP2_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP2 = N3.frac (5147948961983595081576446659076593956300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a4a84384553821fc
  have hBridge2 : q11EdgeS005G028082F00AtanP1 = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5a7dd5a41e98f19
  have hBridge3 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge10 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2268909200912102406025 : Int) * (2268909200912102406025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5147948961983595081576446659076593956300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F00AtanP1 * (q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (5147948961983595081576446659076593956300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5147948961983595081576446659076593956300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5147948961983595081576446659076593956300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F00AtanP1 * (q11EdgeS005G028082F00AtanDown ^ 2)) = q11EdgeS005G028082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00AtanDown ^ 2) 1 q11EdgeS005G028082F00AtanP1 q11EdgeS005G028082F00AtanP2 q11EdgeS005G028082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3fb9aa67dc363689 : q11EdgeS005G028082F00AtanP3 = N3.frac (11680228765670485763982688658573380679828720280553773770711265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanP3_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP3 = N3.frac (11680228765670485763982688658573380679828720280553773770711265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fb9aa67dc363689
  have hBridge2 : q11EdgeS005G028082F00AtanP2 = N3.frac (5147948961983595081576446659076593956300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a4a84384553821fc
  have hBridge3 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge10 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5147948961983595081576446659076593956300625 : Int) * (2268909200912102406025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11680228765670485763982688658573380679828720280553773770711265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F00AtanP2 * (q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (11680228765670485763982688658573380679828720280553773770711265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11680228765670485763982688658573380679828720280553773770711265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11680228765670485763982688658573380679828720280553773770711265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F00AtanP2 * (q11EdgeS005G028082F00AtanDown ^ 2)) = q11EdgeS005G028082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00AtanDown ^ 2) 2 q11EdgeS005G028082F00AtanP2 q11EdgeS005G028082F00AtanP3 q11EdgeS005G028082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_65142fe3634f0dbe : q11EdgeS005G028082F00AtanP4 = N3.frac (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanP4_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP4 = N3.frac (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_65142fe3634f0dbe
  have hBridge2 : q11EdgeS005G028082F00AtanP3 = N3.frac (11680228765670485763982688658573380679828720280553773770711265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fb9aa67dc363689
  have hBridge3 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge10 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11680228765670485763982688658573380679828720280553773770711265625 : Int) * (2268909200912102406025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F00AtanP3 * (q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F00AtanP3 * (q11EdgeS005G028082F00AtanDown ^ 2)) = q11EdgeS005G028082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00AtanDown ^ 2) 3 q11EdgeS005G028082F00AtanP3 q11EdgeS005G028082F00AtanP4 q11EdgeS005G028082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d08a9cc41cc525db : q11EdgeS005G028082F00AtanP5 = N3.frac (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanP5_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP5 = N3.frac (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d08a9cc41cc525db
  have hBridge2 : q11EdgeS005G028082F00AtanP4 = N3.frac (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_65142fe3634f0dbe
  have hBridge3 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge10 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26501378515187974078459816925831922911498898130865064355875291195865532052135375390625 : Int) * (2268909200912102406025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F00AtanP4 * (q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F00AtanP4 * (q11EdgeS005G028082F00AtanDown ^ 2)) = q11EdgeS005G028082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00AtanDown ^ 2) 4 q11EdgeS005G028082F00AtanP4 q11EdgeS005G028082F00AtanP5 q11EdgeS005G028082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a993c0693be6508 : q11EdgeS005G028082F00AtanP6 = N3.frac (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanP6_exact : (q11EdgeS005G028082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G028082F00AtanP6 = N3.frac (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a993c0693be6508
  have hBridge2 : q11EdgeS005G028082F00AtanP5 = N3.frac (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d08a9cc41cc525db
  have hBridge3 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47633068355 : Int) * (47633068355 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2268909200912102406025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F00AtanDown ^ 2) = (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanDown) := pow_two q11EdgeS005G028082F00AtanDown
  have hBridge10 : (q11EdgeS005G028082F00AtanDown ^ 2) = N3.frac (2268909200912102406025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60129221549964305222661193615444298691922951621313016599935922760588627580581284186362087882805636728515625 : Int) * (2268909200912102406025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F00AtanP5 * (q11EdgeS005G028082F00AtanDown ^ 2)) = N3.frac (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F00AtanP5 * (q11EdgeS005G028082F00AtanDown ^ 2)) = q11EdgeS005G028082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F00AtanDown ^ 2) 5 q11EdgeS005G028082F00AtanP5 q11EdgeS005G028082F00AtanP6 q11EdgeS005G028082F00AtanP5_exact hBridge19
def q11EdgeS005G028082F00AtanSeries : QI := ⟨((326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545 : Rat) / (9009 * 2 ^ 507)), ((326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G028082F00AtanShifted : QI := ⟨((1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G028082F00AtanPositive : QI := ⟨((1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G028082F00AtanValue : QI := ⟨((802565762701 : Rat) / 1099511627776), ((802565762703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a0355e244bc19feb : q11EdgeS005G028082F00AtanSeries.lo = N3.frac (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4ec52ab959a7855 : q11EdgeS005G028082F00AtanSeries.hi = N3.frac (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanSeries_exact : atser q11EdgeS005G028082F00AtanRatio = q11EdgeS005G028082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082F00AtanRatio q11EdgeS005G028082F00AtanDown q11EdgeS005G028082F00AtanUp q11EdgeS005G028082F00AtanH0 q11EdgeS005G028082F00AtanP6 q11EdgeS005G028082F00AtanSeries
    q11EdgeS005G028082F00AtanDown_exact q11EdgeS005G028082F00AtanUp_exact q11EdgeS005G028082F00AtanH0_exact q11EdgeS005G028082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F00AtanDown = N3.frac (47633068355) (549755813888) := by simp only [q11EdgeS005G028082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F00AtanUp = N3.frac (95266136711) (1099511627776) := by simp only [q11EdgeS005G028082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F00AtanH0 = N3.frac (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3849d7bee0aa71ad
  have hBridge7 : q11EdgeS005G028082F00AtanP6 = N3.frac (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a993c0693be6508
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (47633068355 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (47633068355 : Int) * (1743204288320103863427022940866154485587065808387046317509630649116760270522992024292732013271685461249485857429438292457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (83034169022280635447318968296430659517958567954783509538487270080181662341969970692255524517866960761756463555542218773858761898235 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanH0) = N3.frac (83034169022280635447318968296430659517958567954783509538487270080181662341969970692255524517866960761756463555542218773858761898235) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47633068355 : Int) * (136427744018396279439436753223519579439697064061023703851066611672441254543716064299752319602971375834936523393761211289306640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) = N3.frac (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) / (13 : Rat)) = N3.frac (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((83034169022280635447318968296430659517958567954783509538487270080181662341969970692255524517866960761756463555542218773858761898235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanH0) - ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) / (13 : Rat))) = N3.frac (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((83034169022280635447318968296430659517958567954783509538487270080181662341969970692255524517866960761756463555542218773858761898235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6498472056346712356016371948995174721131942852911555976813132653451635147402781626501677449218142006253926615901084357891140893446044921875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (326241990234165378453481006043295687360442996599063697618137125843875762766388437710751813834048750174815577819958318455398038613880408041226247347079357295 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanH0) + ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) / (13 : Rat))) = N3.frac (326241990234165378453481006043295687360442996599063697618137125843875762766388437710751813834048750174815577819958318455398038613880408041226247347079357295) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((95266136711 : Int) * 549755813888 - (47633068355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082F00AtanUp - q11EdgeS005G028082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((326241990234165378453481006043295687360442996599063697618137125843875762766388437710751813834048750174815577819958318455398038613880408041226247347079357295 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanH0) + ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F00AtanUp - q11EdgeS005G028082F00AtanDown)) = N3.frac (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082F00AtanSeries.lo = N3.frac (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0355e244bc19feb
  have hBridge52 : q11EdgeS005G028082F00AtanSeries.hi = N3.frac (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4ec52ab959a7855
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanH0) - ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) / (13 : Rat))) = q11EdgeS005G028082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanH0) + ((q11EdgeS005G028082F00AtanDown * q11EdgeS005G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F00AtanUp - q11EdgeS005G028082F00AtanDown)) = q11EdgeS005G028082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce8bb2e62cbd7f47 : q11EdgeS005G028082F00AtanShifted.lo = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32735440b8597dc1 : q11EdgeS005G028082F00AtanShifted.hi = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanShifted_exact : atanS q11EdgeS005G028082F00AtanReduced = q11EdgeS005G028082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082F00AtanReduced q11EdgeS005G028082F00AtanRatio q11EdgeS005G028082F00AtanIndex q11EdgeS005G028082F00AtanSeries q11EdgeS005G028082F00AtanShifted
    q11EdgeS005G028082F00AtanIndex_exact q11EdgeS005G028082F00AtanRatio_exact q11EdgeS005G028082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F00AtanSeries.lo = N3.frac (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0355e244bc19feb
  have hBridge9 : q11EdgeS005G028082F00AtanSeries.hi = N3.frac (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4ec52ab959a7855
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (326241990234156371571210909499970248668921689286900208745342990427291899764530753744437513578714418849870961475137650513108399710960370919947931128817638545 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G028082F00AtanSeries.lo) = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (326241990237598463498622213808495493200678181565920279730840827638076219925722540981629165942406152235667506429355154493297544505685228697097183402050593647 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G028082F00AtanSeries.hi) = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082F00AtanShifted.lo = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce8bb2e62cbd7f47
  have hBridge21 : q11EdgeS005G028082F00AtanShifted.hi = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32735440b8597dc1
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G028082F00AtanSeries.lo) = q11EdgeS005G028082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G028082F00AtanSeries.hi) = q11EdgeS005G028082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a7eed428769f956e : q11EdgeS005G028082F00AtanPositive.lo = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4038f22ec1f60b91 : q11EdgeS005G028082F00AtanPositive.hi = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F00AtanPositive_exact : atanP q11EdgeS005G028082F00AtanMagnitude = q11EdgeS005G028082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082F00AtanMagnitude q11EdgeS005G028082F00AtanReduced q11EdgeS005G028082F00AtanShifted q11EdgeS005G028082F00AtanPositive
    q11EdgeS005G028082F00AtanReduced_exact q11EdgeS005G028082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F00AtanMagnitude = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1261765764382810318227 : Int) * 1 ≤ (1 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F00AtanShifted.lo = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce8bb2e62cbd7f47
  have hBridge10 : q11EdgeS005G028082F00AtanShifted.hi = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32735440b8597dc1
  have hBridge11 : q11EdgeS005G028082F00AtanPositive.lo = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7eed428769f956e
  have hBridge12 : q11EdgeS005G028082F00AtanPositive.hi = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4038f22ec1f60b91
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G028082F00AtanShifted.lo = q11EdgeS005G028082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G028082F00AtanShifted.hi = q11EdgeS005G028082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G028082F00AtanValue_exact : atanI q11EdgeS005G028082F00AtanArgument = q11EdgeS005G028082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082F00AtanArgument q11EdgeS005G028082F00AtanMagnitude q11EdgeS005G028082F00AtanPositive q11EdgeS005G028082F00AtanValue
    q11EdgeS005G028082F00AtanMagnitude_exact q11EdgeS005G028082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F00AtanArgument = N3.frac (1261765764382810318227) (1410124652675000000000) := by simp only [q11EdgeS005G028082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1410124652675000000000 ≤ (1261765764382810318227 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G028082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F00AtanPositive.lo = N3.frac (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7eed428769f956e
  have hBridge10 : q11EdgeS005G028082F00AtanPositive.hi = N3.frac (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4038f22ec1f60b91
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (802565762701 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1473087095267833829637390978670596294922034165266009018899074504496098677578454103895854140703792465897437613822053980580614113064635364911289130705609089764621507574628352 rfl
  have hInt13 : (1313818224751453454484490747270075173314504200437542935175873554011071165610148003562978808855919997907892382573806335311388770160721710267203254708063264422797315173524677 : Int) * 1099511627776 < ((802565762701 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326838196879159707163684825694628360981269557439189387378694778656859658103291078290631470976143480866010758816202164421951698960625957477470433811766910235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS005G028082F00AtanPositive.lo) = N3.frac (802565762701) 1099511627776 := root129_rdn_cert (802565762701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((802565762703 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1477809297538496993988131792883621680567182107225671651996708099877571170631127829419923510350663953777785378694498980733181768907207042027751442517048431232610485170864127 rfl
  have hInt17 : (1313818224753094771819231396128527920812752273063798070999635857563442654376491131597996988388583046012230693591664509163744729135702981023044354051865409395965798859135803 : Int) * 1099511627776 ≤ (802565762703 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 322115994608496542812944011481602975336121615479526754281061183275387165050617352766562101329271992985662993943757164269384043118054280361008122000327568767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS005G028082F00AtanPositive.hi) = N3.frac (802565762703) 1099511627776 := root129_rup_cert (802565762703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G028082F00AtanValue.lo = N3.frac (802565762701) (1099511627776) := by simp only [q11EdgeS005G028082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G028082F00AtanValue.hi = N3.frac (802565762703) (1099511627776) := by simp only [q11EdgeS005G028082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (802565762701 : Int) * 1099511627776 = (802565762701 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G028082F00AtanPositive.lo) = q11EdgeS005G028082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (802565762703 : Int) * 1099511627776 = (802565762703 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G028082F00AtanPositive.hi) = q11EdgeS005G028082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G028082F00 : EV := ⟨⟨((-229170639077 : Rat) / 1099511627776), ((-229170638405 : Rat) / 1099511627776)⟩, ⟨((-215520344697 : Rat) / 1099511627776), ((-431040686949 : Rat) / 2199023255552)⟩, ⟨((802565762701 : Rat) / 1099511627776), ((802565762703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082F00AtU_exact : edge q11EdgeS005G028082F00U q11EdgeS005G028082Y = q11EdgeS005G028082F00 := by
  refine q11Edge082_exact q11EdgeS005G028082F00U q11EdgeS005G028082Y q11EdgeS005G028082F00LogArgument q11EdgeS005G028082F00AtanArgument q11EdgeS005G028082F00LogValue q11EdgeS005G028082F00AtanValue q11EdgeS005G028082F00
    q11EdgeS005G028082F00LogArgument_exact q11EdgeS005G028082F00AtanArgument_exact q11EdgeS005G028082F00LogValue_exact q11EdgeS005G028082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F00U = N3.frac (8832360350679672227589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (16113808892737770805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 16113808892737770805000 ≤ (8832360350679672227589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G028082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082F00LogValue.lo = N3.frac (-215520344697) (549755813888) := by simp only [q11EdgeS005G028082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082F00LogValue.hi = N3.frac (-431040686949) (1099511627776) := by simp only [q11EdgeS005G028082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-215520344697 : Int) * (1099511627776 : Int) = (-215520344697 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) = N3.frac (-215520344697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-431040686949 : Int) * (2199023255552 : Int) = (-431040686949 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) = N3.frac (-431040686949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082F00AtanValue.lo = N3.frac (802565762701) (1099511627776) := by simp only [q11EdgeS005G028082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082F00AtanValue.hi = N3.frac (802565762703) (1099511627776) := by simp only [q11EdgeS005G028082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-215520344697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1315031972473 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1315031972473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8832360350679672227589 : Int) * (-1315031972473 : Int) * (17717320245325490562923159879680000 : Int) = (-11614836253546607355631480439157597 : Int) * 16113808892737770805000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) - (1 : Rat))) = N3.frac (-11614836253546607355631480439157597) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (802565762701 : Int) * (55366625766642158009134874624 : Int) = (24756326161384870825394453125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.lo) = N3.frac (24756326161384870825394453125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-11614836253546607355631480439157597 : Int) * 55366625766642158009134874624 + (24756326161384870825394453125 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (-3692811881903448691505255439157597 : Int) * 17717320245325490562923159879680000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.lo)) = N3.frac (-3692811881903448691505255439157597) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-431040686949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2630063942501 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) - (1 : Rat)) = N3.frac (-2630063942501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8832360350679672227589 : Int) * (-2630063942501 : Int) * (35434640490650981125846319759360000 : Int) = (-23229672485498093653851162281860089 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) - (1 : Rat))) = N3.frac (-23229672485498093653851162281860089) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (802565762703 : Int) * (55366625766642158009134874624 : Int) = (24756326161446563778948984375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.hi) = N3.frac (24756326161446563778948984375) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-23229672485498093653851162281860089 : Int) * 55366625766642158009134874624 + (24756326161446563778948984375 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (-7385623742172292835323812281860089 : Int) * 35434640490650981125846319759360000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.hi)) = N3.frac (-7385623742172292835323812281860089) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt79 : (-229170639077 : Int) * 17717320245325490562923159879680000 ≤ (-3692811881903448691505255439157597 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3692811881903448691505255439157597 : Int) * 1099511627776 < ((-229170639077 : Int)+1) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.lo))) = N3.frac (-229170639077) 1099511627776 := root129_rdn_cert (-229170639077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt83 : ((-229170638405 : Int)-1) * 35434640490650981125846319759360000 < (-7385623742172292835323812281860089 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-7385623742172292835323812281860089 : Int) * 1099511627776 ≤ (-229170638405 : Int) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.hi))) = N3.frac (-229170638405) 1099511627776 := root129_rup_cert (-229170638405 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082F00.g.lo = N3.frac (-229170639077) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-229170639077 : Int) * 1099511627776 = (-229170639077 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.lo))) = q11EdgeS005G028082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082F00.g.hi = N3.frac (-229170638405) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-229170638405 : Int) * 1099511627776 = (-229170638405 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F00AtanValue.hi))) = q11EdgeS005G028082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082F00.l.lo = N3.frac (-215520344697) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-215520344697 : Int) * 1099511627776 = (-215520344697 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.lo) = q11EdgeS005G028082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082F00.l.hi = N3.frac (-431040686949) (2199023255552) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-431040686949 : Int) * 2199023255552 = (-431040686949 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F00LogValue.hi) = q11EdgeS005G028082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082F00.a.lo = N3.frac (802565762701) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (802565762701 : Int) * 1099511627776 = (802565762701 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082F00AtanValue.lo = q11EdgeS005G028082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082F00.a.hi = N3.frac (802565762703) (1099511627776) := by simp only [q11EdgeS005G028082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (802565762703 : Int) * 1099511627776 = (802565762703 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082F00AtanValue.hi = q11EdgeS005G028082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082F00_exact : edge (q11EdgeS005G028082X + frequencyEdge 0) q11EdgeS005G028082Y = q11EdgeS005G028082F00 := by
  rw [q11EdgeS005G028082F00U_exact]
  exact q11EdgeS005G028082F00AtU_exact

end Li2Lean.P0.Q11Data
end
